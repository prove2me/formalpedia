-- Prove2me | solution 1 for CompPermOracle.remark_3_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:40:48.591483+00:00
-- url     : https://prove2.me/submissions/e024628d-bf51-47c4-ae68-54c622d8d7c7

import Mathlib
import Definitions.hex_91.hex_e1.Def_CompPermOracle_opTensor
import Definitions.hex_da.hex_fa.Def_CompPermOracle_PartialPerm
import Definitions.hex_40.hex_32.Def_CompPermOracle_swapOp
import Definitions.hex_79.hex_42.Def_CompPermOracle_cpO
import Definitions.hex_0d.hex_ed.Def_CompPermOracle_Levels
import Definitions.hex_01.hex_51.Def_CompPermOracle_Alg

open CompPermOracle

namespace Remark33Aux

open CompPermOracle

lemma sum_apply' {X ι : Type*} (s : Finset ι) (f : ι → Hil X) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

lemma ket_apply {X : Type*} [DecidableEq X] (x y : X) :
    (ket x : Hil X) y = if y = x then 1 else 0 := by
  simp [ket, EuclideanSpace.single, PiLp.single_apply]

lemma inner_ket_left {X : Type*} [Fintype X] [DecidableEq X] (x : X) (w : Hil X) :
    inner ℂ (ket x) w = w x := by
  simp [ket, EuclideanSpace.inner_single_left]

lemma ketBra_apply {X Y : Type*} [Fintype X] [Fintype Y] (u : Hil Y) (v w : Hil X) :
    ketBra u v w = inner ℂ v w • u := by
  simp [ketBra]

lemma eq_sum_ket {X : Type*} [Fintype X] [DecidableEq X] (v : Hil X) :
    v = ∑ a, v a • ket a := by
  ext x
  rw [sum_apply']
  simp [ket_apply]

lemma apply_toLp {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (S : Hil X →L[ℂ] Hil Y) (f : X → ℂ) (b : Y) :
    S (WithLp.toLp 2 f) b = ∑ a, f a * S (ket a) b := by
  conv_lhs => rw [eq_sum_ket (WithLp.toLp 2 f)]
  rw [map_sum, sum_apply']
  simp [PiLp.toLp_apply]

lemma opTensor_apply {A B X Y : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (T : Hil X →L[ℂ] Hil Y)
    (v : Hil (A × X)) (b : B) (y : Y) :
    opTensor S T v (b, y) = ∑ p : A × X, v p * (S (ket p.1) b * T (ket p.2) y) := by
  rw [opTensor, ContinuousLinearMap.sum_apply, sum_apply']
  apply Finset.sum_congr rfl
  intro p _
  rw [ketBra_apply, inner_ket_left, PiLp.smul_apply, ketTensor, PiLp.toLp_apply, smul_eq_mul]

lemma opTensor_one_apply {A B X : Type*} [Fintype A] [Fintype B] [Fintype X]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B)
    (v : Hil (A × X)) (b : B) (y : X) :
    opTensor S (1 : Hil X →L[ℂ] Hil X) v (b, y) = S (WithLp.toLp 2 fun a => v (a, y)) b := by
  rw [opTensor_apply, apply_toLp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ContinuousLinearMap.one_apply, ket_apply]
  simp

lemma controlled_apply {C A B : Type*} [Fintype C] [Fintype A] [Fintype B]
    [DecidableEq C] [DecidableEq A] (op : C → Hil A →L[ℂ] Hil B)
    (v : Hil (C × A)) (c : C) (b : B) :
    controlled op v (c, b) = op c (WithLp.toLp 2 fun a => v (c, a)) b := by
  rw [controlled, ContinuousLinearMap.sum_apply, sum_apply', apply_toLp]
  simp only [opTensor_apply, Fintype.sum_prod_type, ketBra_apply, inner_ket_left, PiLp.smul_apply,
    ket_apply, smul_eq_mul]
  simp

lemma assertP_ket {N : ℕ} (x y : Fin N) (ψ : Equiv.Perm (Fin N)) :
    assertP x y (ket ψ) = if ψ x = y then ket ψ else 0 := by
  rw [assertP, ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply, inner_ket_left, ket_apply, ite_smul, one_smul, zero_smul]
  simp [Finset.sum_ite_eq', Finset.mem_filter]

lemma purP_apply {N : ℕ} (x : Fin N) (w : Hil (Ans N × Equiv.Perm (Fin N))) (a : Ans N)
    (φ : Equiv.Perm (Fin N)) :
    purP x w (a, φ) = swapOp (φ x) (WithLp.toLp 2 fun a' => w (a', φ)) a := by
  rw [purP, ContinuousLinearMap.sum_apply, sum_apply', apply_toLp]
  simp only [opTensor_apply, Fintype.sum_prod_type, assertP_ket]
  rw [Finset.sum_eq_single (φ x)]
  · apply Finset.sum_congr rfl
    intro a' _
    rw [Finset.sum_eq_single φ]
    · simp [ket_apply]
    · intro b _ hb
      split_ifs <;> simp [ket_apply, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro a' _
    apply Finset.sum_eq_zero
    intro b _
    split_ifs with hb
    · have hne : φ ≠ b := fun he => hy (he ▸ hb).symm
      simp [ket_apply, hne]
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma purPInv_apply {N : ℕ} (y : Fin N) (w : Hil (Ans N × Equiv.Perm (Fin N))) (a : Ans N)
    (φ : Equiv.Perm (Fin N)) :
    purPInv y w (a, φ) = swapOp (φ⁻¹ y) (WithLp.toLp 2 fun a' => w (a', φ)) a := by
  rw [purPInv, ContinuousLinearMap.sum_apply, sum_apply', apply_toLp]
  simp only [opTensor_apply, Fintype.sum_prod_type, assertP_ket]
  have hφ : φ (φ⁻¹ y) = y := by simp
  rw [Finset.sum_eq_single (φ⁻¹ y)]
  · apply Finset.sum_congr rfl
    intro a' _
    rw [Finset.sum_eq_single φ]
    · simp [ket_apply, hφ]
    · intro b _ hb
      split_ifs <;> simp [ket_apply, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro a' _
    apply Finset.sum_eq_zero
    intro b _
    split_ifs with hb
    · have hne : φ ≠ b := by
        intro he
        apply hx
        rw [← he] at hb
        rw [← hb]
        simp
      simp [ket_apply, hne]
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma toLp_smul_fun {X : Type*} (s : ℂ) (f : X → ℂ) :
    (WithLp.toLp 2 fun x => s * f x : Hil X) = s • (WithLp.toLp 2 f : Hil X) := by
  ext x
  simp [PiLp.toLp_apply]

/-- The purified state is the uniform superposition of the real runs. -/
lemma purified_eq {N : ℕ} {W : Type} [Fintype W] [DecidableEq W] (A : Alg N W) (j : ℕ)
    (c : Acc N W) (φ : Equiv.Perm (Fin N)) :
    purifiedState A j (c, φ) = ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ) * realState A φ j c := by
  induction j generalizing c with
  | zero =>
    show ketTensor A.init (uniformPerm N) (c, φ) = _
    rw [ketTensor, PiLp.toLp_apply, uniformPerm, PiLp.smul_apply, sum_apply']
    simp only [ket_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_eq_mul, mul_one]
    show A.init c * ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ) = _
    rw [mul_comm]
    rfl
  | succ j ih =>
    set s : ℂ := ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ) with hs
    -- the oracle step on the purified state
    have hstep : ∀ c' : Acc N W,
        oracleStep (fun d => if d then purPInvCtl else purPCtl) (purifiedState A j) (c', φ) =
          s * realStep φ (realState A φ j) c' := by
      rintro ⟨d, x, a, w⟩
      rw [oracleStep, PiLp.toLp_apply, realStep, PiLp.toLp_apply]
      cases d
      · simp only [Bool.false_eq_true, if_false]
        rw [purPCtl, controlled_apply, purP_apply, swapOracle, controlled_apply]
        simp only [PiLp.toLp_apply]
        simp_rw [ih]
        rw [toLp_smul_fun, map_smul, PiLp.smul_apply, smul_eq_mul]
      · simp only [if_true]
        rw [purPInvCtl, controlled_apply, purPInv_apply, swapOracleInv, controlled_apply]
        simp only [PiLp.toLp_apply]
        simp_rw [ih]
        rw [toLp_smul_fun, map_smul, PiLp.smul_apply, smul_eq_mul]
    show opTensor (A.Uop j) (1 : Hil (Equiv.Perm (Fin N)) →L[ℂ] Hil (Equiv.Perm (Fin N)))
        (oracleStep (fun d => if d then purPInvCtl else purPCtl) (purifiedState A j)) (c, φ) =
      s * A.Uop j (realStep φ (realState A φ j)) c
    rw [opTensor_one_apply]
    simp_rw [hstep]
    rw [toLp_smul_fun, map_smul, PiLp.smul_apply, smul_eq_mul]

end Remark33Aux

open Remark33Aux in
/-- Remark 3.3 (Carolan, Majenz, Compressed Permutation Oracles Revisited, arXiv:2609.28469 (version of 2026-11-03, sha256 52ebc507…), p.6):
tracing out the permutation memory of the purified experiment after any interaction recovers the
experiment with a uniformly random, classically sampled permutation.

**Formalization Note.** "After any interaction" is every number `j` of queries of every algorithm of
the goal's model. The traced-out state is the reduced density matrix on the accessible registers,
written entry by entry: `ρ(c, c') = ∑_φ ψ(c, φ) conj(ψ(c', φ))`. -/
theorem solution {N : ℕ} {W : Type} [Fintype W] [DecidableEq W] (A : Alg N W) (j : ℕ)
    (c c' : Acc N W) :
    ∑ φ : Equiv.Perm (Fin N), purifiedState A j (c, φ) * star (purifiedState A j (c', φ)) =
      ((N.factorial : ℂ))⁻¹ *
        ∑ φ : Equiv.Perm (Fin N), realState A φ j c * star (realState A φ j c') := by
  simp_rw [purified_eq]
  set s : ℂ := ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ) with hs
  have hstar : star s = s := by
    rw [hs]
    simp [Complex.conj_ofReal]
  have hss : s * star s = ((N.factorial : ℂ))⁻¹ := by
    rw [hstar, hs, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (N.factorial : ℝ))]
    push_cast
    rfl
  rw [← hss, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro φ _
  rw [star_mul']
  ring
