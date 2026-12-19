-- Prove2me | solution 1 for ContractionLemma.lemma_A_7_shift_curve
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-18T15:56:52.651374+00:00
-- url     : https://prove2.me/submissions/b94392ff-34db-422a-89d9-4e22354559e7

import Mathlib
import Definitions.hex_cc.hex_ac.Def_ContractionLemma_kernel
import Definitions.hex_25.hex_31.Def_ContractionLemma_Placement

set_option autoImplicit false

open ContractionLemma
open Polynomial

/-!
Outline for Lemma A.7 (the shift curve). The five polynomial facts about the kernel
(`kern_off`, `kern_diag`, `cder0_ne`, `shiftc_ne`, `kern_deg`) are the `sorry` holes,
stated exactly as results already proved on prove2me; the wiring/shift-matrix shapes,
the grid arithmetic and the `W(0) = I` assembly are proved here as glue. See PLAN.md.
-/

namespace P2MHole01_609d768b
theorem solution (a : ℕ) (δ t : ℤ) (ht : t ∈ gridS a) (hne : t ≠ δ) :
  eval (↑t) (kernel a δ) = (0 : ℚ) := by
  have hmem : t ∈ (gridS a).erase δ := Finset.mem_erase.mpr ⟨hne, ht⟩
  have hprod : eval (↑t : ℚ) (∏ s ∈ (gridS a).erase δ, ((X : ℚ[X]) - C (s : ℚ))) = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero hmem (by simp)
  unfold kernel
  rw [eval_mul, eval_C, hprod]
  exact mul_zero _
end P2MHole01_609d768b

/-- (1) Kernel off the diagonal: `t ∈ S`, `t ≠ δ` ⊢ `K_δ(t) = 0`. -/
theorem kern_off (a : ℕ) (δ t : ℤ) (ht : t ∈ gridS a) (hne : t ≠ δ) :
    eval (↑t) (kernel a δ) = (0 : ℚ) := by
  (first | exact P2MHole01_609d768b.solution a δ t ht hne | (apply P2MHole01_609d768b.solution <;> assumption))

namespace P2MHole02_0a7b40f8
theorem solution (a : ℕ) (t : ℤ) (ht : t ∈ gridS a) : eval (↑t) (kernel a t) = shiftConst a t := by
  let S' : Finset ℤ := (gridS a).erase t
  let P : ℚ[X] := Finset.prod S' (fun s : ℤ => X - C (s : ℚ))
  have hC : Cpoly a = Finset.prod (gridS a) (fun s : ℤ => X - C (s : ℚ)) := rfl
  have hker : kernel a t = C (Cder0 a)⁻¹ * P := rfl
  have hsc : shiftConst a t = (derivative (Cpoly a)).eval (t : ℚ) / Cder0 a := rfl
  have hptw : P.eval (t : ℚ) = Finset.prod S' (fun s : ℤ => (t : ℚ) - (s : ℚ)) := by
    rw [eval_prod]
    apply Finset.prod_congr rfl
    intro s hs
    simp
  have hCder : (derivative (Cpoly a)).eval (t : ℚ) = (∏ s ∈ S', (X - C (s : ℚ))).eval (t : ℚ) := by
    rw [hC, (Finset.mul_prod_erase (gridS a) (fun s : ℤ => X - C (s : ℚ)) ht).symm]
    simp [derivative_mul]
    rfl
  calc
    eval (↑t) (kernel a t) = (Cder0 a)⁻¹ * P.eval (t : ℚ) := by
      rw [hker, eval_mul, eval_C]
    _ = (Cder0 a)⁻¹ * Finset.prod S' (fun s : ℤ => (t : ℚ) - (s : ℚ)) := by
      rw [hptw]
    _ = (Finset.prod S' (fun s : ℤ => (t : ℚ) - (s : ℚ))) / Cder0 a := by
      field_simp
    _ = (derivative (Cpoly a)).eval (t : ℚ) / Cder0 a := by
      rw [←hptw, ←hCder]
    _ = shiftConst a t := by
      rw [hsc]
end P2MHole02_0a7b40f8

/-- (2) Kernel on the diagonal: `t ∈ S` ⊢ `K_t(t) = c_t`. -/
theorem kern_diag (a : ℕ) (t : ℤ) (ht : t ∈ gridS a) : eval (↑t) (kernel a t) = shiftConst a t := by
  (first | exact P2MHole02_0a7b40f8.solution a t ht | (apply P2MHole02_0a7b40f8.solution <;> assumption))

namespace P2MHole03_41f81b0d
theorem solution (a : ℕ) : Cder0 a ≠ (0 : ℚ) := by
  -- 0 lies in the grid S = {−2^a, …, 2^a − 1}
  have h0 : (0 : ℤ) ∈ gridS a := by
    simp [gridS]
  -- factor out the s = 0 term: Cpoly = (X − C 0) · Q and X − C 0 = X
  have hsplit : Cpoly a = (X : ℚ[X]) * ∏ s ∈ (gridS a).erase 0, (X - C (s : ℚ)) := by
    have hinj : (0 : ℤ) ∉ (gridS a).erase 0 := by simp
    have hgrid : gridS a = insert (0 : ℤ) ((gridS a).erase 0) := (Finset.insert_erase h0).symm
    rw [Cpoly]
    have h1 : (∏ s ∈ gridS a, (X - C (s : ℚ)) : ℚ[X]) =
          (∏ s ∈ insert 0 ((gridS a).erase 0), (X - C (s : ℚ)) : ℚ[X]) := by
      congr
    rw [h1]
    rw [Finset.prod_insert hinj]
    have hC0 : (C (0 : ℚ) : ℚ[X]) = 0 := by simp
    simp [hC0]
  -- product rule at the factored form, then evaluate at 0
  have heval : (derivative (Cpoly a)).eval 0 = (∏ s ∈ (gridS a).erase 0, -(s : ℚ) : ℚ) := by
    have hder : derivative ((X : ℚ[X]) * ∏ s ∈ (gridS a).erase 0, (X - C (s : ℚ))) =
        (∏ s ∈ (gridS a).erase 0, (X - C (s : ℚ))) +
          (X : ℚ[X]) * derivative (∏ s ∈ (gridS a).erase 0, (X - C (s : ℚ))) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X]
      ring
    rw [hsplit, hder, eval_add, eval_mul]
    have hX : (X : ℚ[X]).eval 0 = (0 : ℚ) := by simp
    simp [hX]
    rw [eval_prod]
    simp
  -- the product of nonzero rationals is nonzero
  have hnonzero : (∏ s ∈ (gridS a).erase 0, -(s : ℚ) : ℚ) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro s hs
    rw [neg_ne_zero, Int.cast_ne_zero]
    intro h
    subst h
    have h0ne : (0 : ℤ) ∉ (gridS a).erase 0 := by simp
    exact h0ne hs
  unfold Cder0 at *
  rw [heval]
  exact hnonzero
end P2MHole03_41f81b0d

/-- (3) The normalizer is nonzero: `C′(0) ≠ 0`. -/
theorem cder0_ne (a : ℕ) : Cder0 a ≠ (0 : ℚ) := by
  (first | exact P2MHole03_41f81b0d.solution a | (apply P2MHole03_41f81b0d.solution <;> assumption))

namespace P2MHole04_4eba11bc
theorem solution (a : ℕ) (t : ℤ) (ht : t ∈ gridS a) : shiftConst a t ≠ (0 : ℚ) := by
  -- 0 is a grid point too
  have h0 : 0 ∈ gridS a := by
    simp [gridS]
  -- the quotients Cpoly a / (X - t) and Cpoly a / (X - 0)
  let Qt : ℚ[X] := ∏ s ∈ (gridS a).erase t, (X - C (s : ℚ))
  let Q0 : ℚ[X] := ∏ s ∈ (gridS a).erase 0, (X - C (s : ℚ))
  -- t and 0 are simple roots of Cpoly: Cpoly a = (X - t) * Qt, Cpoly a = (X - 0) * Q0
  have hfct_t : Cpoly a = (X - C (t : ℚ)) * Qt := by
    have hA : (gridS a).erase t ∪ {t} = gridS a := by
      apply Finset.ext
      intro x
      simp [ht]
    have hd : Disjoint ((gridS a).erase t) ({t} : Finset ℤ) := by
      simp
    calc
      Cpoly a = ∏ s ∈ gridS a, (X - C (s : ℚ)) := rfl
      _ = ∏ s ∈ (gridS a).erase t ∪ {t}, (X - C (s : ℚ)) := by
        rw [hA]
      _ = (∏ x ∈ (gridS a).erase t, (X - C (x : ℚ))) * (X - C (t : ℚ)) := by
        rw [Finset.prod_union hd, Finset.prod_singleton]
      _ = (X - C (t : ℚ)) * Qt := by
        rw [mul_comm]
  have hfct_0 : Cpoly a = (X - C (0 : ℚ)) * Q0 := by
    have hA : (gridS a).erase 0 ∪ {0} = gridS a := by
      apply Finset.ext
      intro x
      simp [h0]
    have hd : Disjoint ((gridS a).erase 0) ({0} : Finset ℤ) := by
      simp
    calc
      Cpoly a = ∏ s ∈ gridS a, (X - C (s : ℚ)) := rfl
      _ = ∏ s ∈ (gridS a).erase 0 ∪ {0}, (X - C (s : ℚ)) := by
        rw [hA]
      _ = (∏ x ∈ (gridS a).erase 0, (X - C (x : ℚ))) * (X - C (0 : ℚ)) := by
        rw [Finset.prod_union hd, Finset.prod_singleton, Int.cast_zero]
      _ = (X - C (0 : ℚ)) * Q0 := by
        rw [mul_comm]
  -- Qt(t) ≠ 0: a product of nonzero rationals
  have hQt : Qt.eval (t : ℚ) ≠ 0 := by
    dsimp only [Qt]
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro s hs
    have hne : s ≠ t := (Finset.mem_erase.mp hs).1
    intro hz
    have h1 : (t : ℚ) - (s : ℚ) = 0 := by
      simpa [eval_sub, eval_X, eval_C] using hz
    exact hne (Int.cast_inj.mp (sub_eq_zero.mp h1)).symm
  -- Q0(0) ≠ 0
  have hQ0 : Q0.eval 0 ≠ 0 := by
    dsimp only [Q0]
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro s hs
    have hne : s ≠ 0 := (Finset.mem_erase.mp hs).1
    intro hz
    have h1 : (0 : ℚ) - (s : ℚ) = 0 := by
      simpa [eval_sub, eval_X, eval_C] using hz
    exact hne (Int.cast_inj.mp (sub_eq_zero.mp h1)).symm
  -- C'(t) = Qt(t) and C'(0) = Q0(0) (product rule; (X - c)' = 1)
  have hdt : (derivative (Cpoly a)).eval (t : ℚ) = Qt.eval (t : ℚ) := by
    rw [hfct_t, derivative_mul, derivative_X_sub_C]
    have h2 : eval (t : ℚ) ((X - C (t : ℚ)) * derivative Qt) = 0 := by
      rw [eval_mul, eval_sub, eval_X, eval_C]
      ring
    rw [eval_add, eval_mul, eval_one, h2]
    ring
  have hd0 : (derivative (Cpoly a)).eval 0 = Q0.eval 0 := by
    rw [hfct_0, derivative_mul, derivative_X_sub_C]
    have h2 : eval (0 : ℚ) ((X - C (0 : ℚ)) * derivative Q0) = 0 := by
      rw [eval_mul, eval_sub, eval_X, eval_C]
      ring
    rw [eval_add, eval_mul, eval_one, h2]
    ring
  have hCder0 : Cder0 a = Q0.eval 0 := hd0
  -- shiftConst a t = Qt(t) / Q0(0), a ratio of two nonzero rationals
  have hnumnz : Qt.eval (t : ℚ) / Q0.eval 0 ≠ 0 :=
    div_ne_zero hQt hQ0
  simpa [shiftConst, Cder0, hdt, hd0] using hnumnz
end P2MHole04_4eba11bc

/-- (4) The shift constants are nonzero: `t ∈ S` ⊢ `c_t ≠ 0`. -/
theorem shiftc_ne (a : ℕ) (t : ℤ) (ht : t ∈ gridS a) : shiftConst a t ≠ (0 : ℚ) := by
  (first | exact P2MHole04_4eba11bc.solution a t ht | (apply P2MHole04_4eba11bc.solution <;> assumption))

namespace P2MHole05_cd977880
theorem solution (a : ℕ) (δ : ℤ) (hd : δ ∈ gridS a) :
  (kernel a δ).natDegree ≤ (2 : ℕ) * (2 : ℕ) ^ a - (1 : ℕ) := by
  -- |gridS a| = 2 * 2^a
  have hgrid : (gridS a).card = 2 * 2 ^ a := by
    simp [gridS, Int.card_Ico]
    norm_cast
    <;> ring
  -- erasing δ (which lies in gridS a) drops the size by 1
  have herase : ((gridS a).erase δ).card = (gridS a).card - 1 := Finset.card_erase_of_mem hd
  have hS : ((gridS a).erase δ).card = 2 * 2 ^ a - 1 := by
    rw [herase, hgrid]
  -- the product over the erased grid has degree at most its size (each factor is degree 1)
  have hprod :
      (∏ s ∈ (gridS a).erase δ, (X - C ((s : ℚ)) : ℚ[X])).natDegree ≤ ((gridS a).erase δ).card := by
    calc
      (∏ s ∈ (gridS a).erase δ, (X - C ((s : ℚ)) : ℚ[X])).natDegree
        ≤ ∑ s ∈ (gridS a).erase δ, ((X - C ((s : ℚ)) : ℚ[X])).natDegree := by
          exact natDegree_prod_le _ _
      _ ≤ ∑ s ∈ (gridS a).erase δ, (1 : ℕ) := by
          exact Finset.sum_le_sum (fun s _ => (natDegree_X_sub_C ((s : ℚ))).le)
      _ = ((gridS a).erase δ).card := by
          simp
  dsimp only [kernel]
  calc
    (C (Cder0 a)⁻¹ * ∏ s ∈ (gridS a).erase δ, (X - C ((s : ℚ)) : ℚ[X])).natDegree
      ≤ (C (Cder0 a)⁻¹).natDegree + (∏ s ∈ (gridS a).erase δ, (X - C ((s : ℚ)) : ℚ[X])).natDegree := by
        exact natDegree_mul_le
      _ = 0 + (∏ s ∈ (gridS a).erase δ, (X - C ((s : ℚ)) : ℚ[X])).natDegree := by
        rw [natDegree_C]
      _ ≤ 0 + ((gridS a).erase δ).card := by
        exact add_le_add (le_refl 0) hprod
      _ = ((gridS a).erase δ).card := by
        rw [zero_add]
      _ = (2 : ℕ) * (2 : ℕ) ^ a - (1 : ℕ) := by
        rw [hS]
end P2MHole05_cd977880

/-- (5) Kernel degree: `δ ∈ S` ⊢ `natDegree K_δ ≤ 2·2^a − 1`. -/
theorem kern_deg (a : ℕ) (δ : ℤ) (hd : δ ∈ gridS a) :
    (kernel a δ).natDegree ≤ (2 : ℕ) * (2 : ℕ) ^ a - (1 : ℕ) := by
  (first | exact P2MHole05_cd977880.solution a δ hd | (apply P2MHole05_cd977880.solution <;> assumption))

/-- (6a) Grid arithmetic: `0 ∈ S`. -/
theorem grid_zero (a : ℕ) : (0 : ℤ) ∈ gridS a := by
  rw [gridS, Finset.mem_Ico]
  exact ⟨neg_nonpos.mpr (pow_nonneg (by norm_num : 0 ≤ (2 : ℤ)) a),
    Int.pow_pos (by norm_num : 0 < (2 : ℤ))⟩

/-- (6b) Grid arithmetic: the slot difference `(slot f − slot e)` lies in `S`. -/
theorem slot_diff_grid {E : Type*} (a : ℕ) (pl : Placement E a) (e f : E) :
    ((pl.slot f : ℤ) - (pl.slot e : ℤ)) ∈ gridS a := by
  rw [gridS, Finset.mem_Ico]
  have hf : (pl.slot f : ℤ) < (2 : ℤ) ^ a := by
    calc
      (pl.slot f : ℤ) < (2 ^ a : ℕ) := Nat.cast_lt.mpr (Fin.isLt (pl.slot f))
      _ = (2 : ℤ) ^ a := by simp
  have he : (pl.slot e : ℤ) < (2 : ℤ) ^ a := by
    calc
      (pl.slot e : ℤ) < (2 ^ a : ℕ) := Nat.cast_lt.mpr (Fin.isLt (pl.slot e))
      _ = (2 : ℤ) ^ a := by simp
  have hf0 : 0 ≤ (pl.slot f : ℤ) := Nat.cast_nonneg _
  have he0 : 0 ≤ (pl.slot e : ℤ) := Nat.cast_nonneg _
  constructor <;> linarith

/-- (7) The zero-shift constant is 1: `c_0 = C′(0)/C′(0)`. -/
theorem shiftc_zero (a : ℕ) : shiftConst a 0 = 1 := by
  rw [shiftConst, Cder0, Int.cast_zero]
  exact div_self (cder0_ne a)

-- riskiest
/-- (8) The zero-shift diagonal entry is 1: `K_0(0) = 1`. -/
theorem kern_zero (a : ℕ) : eval (0 : ℚ) (kernel a 0) = 1 := by
  rw [← Int.cast_zero, kern_diag a 0 (grid_zero a), shiftConst, Cder0, Int.cast_zero]
  exact div_self (cder0_ne a)

/-- Inside one packet, `wiring e f = K_{slot f − slot e}`; between packets it is `0`. -/
theorem wiring_shape {E : Type*} (a : ℕ) (pl : Placement E a) (e f : E) :
    pl.wiring e f = if pl.packet e = pl.packet f then kernel a ((pl.slot f : ℤ) - (pl.slot e : ℤ)) else 0 := by
  rfl

/-- `σ_t e f = 1` iff same packet and `slot f = slot e + t`; otherwise `0`. -/
theorem shiftmat_shape {E : Type*} (a : ℕ) (pl : Placement E a) (t : ℤ) (e f : E) :
    (pl.shiftMat t) e f = if pl.packet e = pl.packet f ∧ (pl.slot f : ℤ) = (pl.slot e : ℤ) + t then 1 else 0 := by
  rfl

/-- Same packet, `e ≠ f` ⇒ the slot difference is nonzero. -/
theorem same_packet_diff {E : Type*} (a : ℕ) (pl : Placement E a) (e f : E)
    (hpp : pl.packet e = pl.packet f) (heq : e ≠ f) :
    (0 : ℤ) ≠ (pl.slot f : ℤ) - (pl.slot e : ℤ) := by
  intro h
  have hzz : (pl.slot f : ℤ) = (pl.slot e : ℤ) := by linarith [h]
  have hs : (pl.slot f : ℕ) = (pl.slot e : ℕ) := Nat.cast_inj.mp hzz
  exact heq (pl.inj e f hpp (Fin.val_inj.mp hs.symm))

/-- **Lemma A.7 (The shift curve).** -/
theorem solution {E : Type*} [DecidableEq E] (a : ℕ) (pl : Placement E a) :
    (∀ t ∈ gridS a, (pl.wiring.map fun p => p.eval (t : ℚ)) = shiftConst a t • pl.shiftMat t ∧
      shiftConst a t ≠ 0) ∧
    (pl.wiring.map fun p => p.eval 0) = 1 ∧
    (∀ e f, (pl.wiring e f).natDegree ≤ 2 * 2 ^ a - 1) := by
  constructor
  · -- (a)  W(t) = c_t σ_t  and  c_t ≠ 0,  for t ∈ S
    intro t ht
    constructor
    · ext e f
      rw [Matrix.map_apply, Matrix.smul_apply]
      by_cases hpp : pl.packet e = pl.packet f
      · by_cases hslot : (pl.slot f : ℤ) = (pl.slot e : ℤ) + t
        · -- same packet, slot f = slot e + t, so the slot difference is t
          simp [wiring_shape a pl e f, shiftmat_shape a pl t e f, hpp, hslot]
          exact kern_diag a t ht
        · -- same packet, slot difference ≠ t
          have hdne : t ≠ (pl.slot f : ℤ) - (pl.slot e : ℤ) := by
            intro h; apply hslot; linarith [h]
          simp [wiring_shape a pl e f, shiftmat_shape a pl t e f, hpp, hslot]
          rw [kern_off a ((pl.slot f : ℤ) - (pl.slot e : ℤ)) t ht hdne]
      · -- different packets
        simp [wiring_shape a pl e f, shiftmat_shape a pl t e f, hpp]
    · exact shiftc_ne a t ht
  · -- (b)  W(0) = I  and  (c)  the degree bound
    constructor
    · ext e f
      rw [Matrix.map_apply, Matrix.one_apply]
      by_cases hpp : pl.packet e = pl.packet f
      · by_cases heq : e = f
        · -- diagonal: the slot difference is 0
          have h0 : (pl.slot f : ℤ) - (pl.slot e : ℤ) = 0 := by rw [heq]; ring
          rw [wiring_shape a pl e f]
          simp [hpp, h0, heq]
          exact kern_zero a
        · -- same packet, off-diagonal: the slot difference is ≠ 0
          have hdne : (0 : ℤ) ≠ (pl.slot f : ℤ) - (pl.slot e : ℤ) :=
            same_packet_diff a pl e f hpp heq
          simp [wiring_shape a pl e f, hpp, heq]
          rw [← Int.cast_zero, kern_off a ((pl.slot f : ℤ) - (pl.slot e : ℤ)) 0 (grid_zero a) hdne]
          simp
      · -- different packets
        have hne : e ≠ f := by
          intro h; subst h; exact hpp rfl
        simp [wiring_shape a pl e f, hpp, hne]
    · -- (c)  degree bound on every entry
      intro e f
      by_cases hpp : pl.packet e = pl.packet f
      · -- same packet
        simp [wiring_shape a pl e f, hpp]
        exact kern_deg a ((pl.slot f : ℤ) - (pl.slot e : ℤ)) (slot_diff_grid a pl e f)
      · -- different packets
        simp [wiring_shape a pl e f, hpp]
