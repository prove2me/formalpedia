-- Prove2me | solution 1 for RenyiGapFreeGirth.proposition_6_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:28:06.512617+00:00
-- url     : https://prove2.me/submissions/493c60fd-b8ad-4db6-bf7e-9c20668a7bd3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter
import Definitions.hex_aa.hex_b2.Def_RenyiGapFreeGirth_Realization
import Theorems.hex_ff.hex_72.Thm_RenyiGapFreeGirth_lemma_6_1
import Theorems.hex_be.hex_f1.Thm_RenyiGapFreeGirth_lemma_6_2
import Theorems.hex_ec.hex_d4.Thm_RenyiGapFreeGirth_proposition_5_1

set_option autoImplicit false

section s_Glue

open Matrix
open scoped ComplexOrder

namespace G21

open RenyiGapFreeGirth

section perm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- being a permutation matrix -/
def IsPermMat (P : Matrix V V ℝ) : Prop := ∃ σ : Equiv.Perm V, P = σ.permMatrix ℝ

lemma permMatrix_apply' (σ : Equiv.Perm V) (i j : V) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

lemma IsPermMat.one : IsPermMat (1 : Matrix V V ℝ) := ⟨1, by simp⟩

lemma IsPermMat.mul {P Q : Matrix V V ℝ} (hP : IsPermMat P) (hQ : IsPermMat Q) :
    IsPermMat (P * Q) := by
  obtain ⟨σ, rfl⟩ := hP
  obtain ⟨τ, rfl⟩ := hQ
  exact ⟨τ * σ, by rw [Matrix.permMatrix_mul]⟩

lemma permMatrix_inv_mul (σ : Equiv.Perm V) :
    (σ⁻¹).permMatrix ℝ * σ.permMatrix ℝ = 1 := by
  rw [← Matrix.permMatrix_mul]; simp

lemma IsPermMat.inv_eq {P : Matrix V V ℝ} {σ : Equiv.Perm V} (h : P = σ.permMatrix ℝ) :
    P⁻¹ = (σ⁻¹).permMatrix ℝ := by
  rw [h]
  exact Matrix.inv_eq_left_inv (permMatrix_inv_mul σ)

lemma IsPermMat.inv {P : Matrix V V ℝ} (hP : IsPermMat P) : IsPermMat P⁻¹ := by
  obtain ⟨σ, h⟩ := hP
  exact ⟨σ⁻¹, IsPermMat.inv_eq h⟩

lemma IsPermMat.mul_inv {P : Matrix V V ℝ} (hP : IsPermMat P) : P * P⁻¹ = 1 := by
  obtain ⟨σ, h⟩ := hP
  rw [IsPermMat.inv_eq h, h, ← Matrix.permMatrix_mul]; simp

lemma IsPermMat.inv_mul {P : Matrix V V ℝ} (hP : IsPermMat P) : P⁻¹ * P = 1 := by
  obtain ⟨σ, h⟩ := hP
  rw [IsPermMat.inv_eq h, h, permMatrix_inv_mul]

lemma IsPermMat.orth {P : Matrix V V ℝ} (hP : IsPermMat P) :
    P ∈ Matrix.orthogonalGroup V ℝ := by
  obtain ⟨σ, rfl⟩ := hP
  rw [Matrix.mem_orthogonalGroup_iff', Matrix.transpose_permMatrix, permMatrix_inv_mul]

lemma IsPermMat.list_prod (L : List (Matrix V V ℝ)) (hL : ∀ P ∈ L, IsPermMat P) :
    IsPermMat L.prod := by
  induction L with
  | nil => simpa using IsPermMat.one
  | cons P L ih =>
    rw [List.prod_cons]
    exact (hL P (List.mem_cons_self)).mul (ih fun Q hQ => hL Q (List.mem_cons_of_mem _ hQ))

end perm

section word

variable {ι V : Type*} [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- the unit of a permutation matrix -/
noncomputable def unitOf (P : Matrix V V ℝ) (hP : IsPermMat P) : (Matrix V V ℝ)ˣ :=
  ⟨P, P⁻¹, hP.mul_inv, hP.inv_mul⟩

lemma wordEval_eq_lift (P : ι → Matrix V V ℝ) (hP : ∀ i, IsPermMat (P i)) (w : FreeGroup ι) :
    wordEval P w = ((FreeGroup.lift fun i => unitOf (P i) (hP i)) w : Matrix V V ℝ) := by
  conv_rhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [FreeGroup.lift_mk]
  unfold wordEval
  rw [← Units.coeHom_apply, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rcases a with ⟨i, b⟩
  cases b <;> simp [unitOf, Matrix.coe_units_inv]

lemma wordEval_mul (P : ι → Matrix V V ℝ) (hP : ∀ i, IsPermMat (P i)) (w w' : FreeGroup ι) :
    wordEval P (w * w') = wordEval P w * wordEval P w' := by
  rw [wordEval_eq_lift P hP, wordEval_eq_lift P hP, wordEval_eq_lift P hP, map_mul, Units.val_mul]

lemma wordEval_one (P : ι → Matrix V V ℝ) : wordEval P (1 : FreeGroup ι) = 1 := by
  simp [wordEval, FreeGroup.toWord_one]

lemma wordEval_isPerm (P : ι → Matrix V V ℝ) (hP : ∀ i, IsPermMat (P i)) (w : FreeGroup ι) :
    IsPermMat (wordEval P w) := by
  unfold wordEval
  apply IsPermMat.list_prod
  intro Q hQ
  rw [List.mem_map] at hQ
  obtain ⟨⟨i, b⟩, _, rfl⟩ := hQ
  cases b
  · exact (hP i).inv
  · exact hP i

end word

section leg

variable {k γ r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

lemma legRep_one (U : Fin k → Matrix V V ℝ) : legRep (γ := γ) (r := r) U 1 = 1 := by
  ext a b
  simp only [legRep, Pi.one_apply, wordEval_one, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => funext h, fun h l => congrFun h l⟩

lemma legRep_mul (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) (x y : G k γ r) :
    legRep U (x * y) = legRep U x * legRep U y := by
  ext a b
  simp only [legRep, Pi.mul_apply, wordEval_mul U hU, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma legRep_isPerm (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) (x : G k γ r) :
    IsPermMat (legRep U x) := by
  have h : ∀ l, ∃ σ : Equiv.Perm V, wordEval U (x l) = σ.permMatrix ℝ :=
    fun l => wordEval_isPerm U hU (x l)
  choose σ hσ using h
  refine ⟨Equiv.piCongrRight σ, ?_⟩
  ext a b
  simp only [legRep, hσ, permMatrix_apply']
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  refine propext ⟨fun h => funext h, fun h l => ?_⟩
  have := congrFun h l
  simpa using this

/-- the tensor-leg representation as a homomorphism into the orthogonal group -/
noncomputable def piHom (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) :
    G k γ r →* Matrix.orthogonalGroup (Leg γ r → V) ℝ where
  toFun x := ⟨legRep U x, (legRep_isPerm U hU x).orth⟩
  map_one' := Subtype.ext (legRep_one U)
  map_mul' x y := Subtype.ext (legRep_mul U hU x y)

lemma piHom_apply (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) (x : G k γ r) :
    ((piHom U hU x : Matrix.orthogonalGroup (Leg γ r → V) ℝ) : Matrix (Leg γ r → V) (Leg γ r → V) ℝ) =
      legRep U x := rfl

lemma brOf_piHom (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) :
    brOf (piHom (γ := γ) (r := r) U hU) = branch U := rfl

end leg

section fibre

/-- the fibre permutation matrices are permutation matrices, given the coloured-neighbour
structure of Proposition 5.1 -/
lemma rawPerm_isPerm (ℓ : ℕ)
    (h2 : ∀ v : Vfib ℓ, ∀ c : Fin 256, ∃! w : Vfib ℓ,
      (fibreGraph ℓ).Adj v w ∧ colour cK v.1 w.1 = cK c) (i : Fin 128) :
    IsPermMat (rawPerm ℓ i) := by
  classical
  let cc : Vfib ℓ → Fin 256 := fun v =>
    if v.1.1 = PL.P then (⟨2 * i.val, by omega⟩ : Fin 256) else (⟨2 * i.val + 1, by omega⟩ : Fin 256)
  choose f hf huniq using fun v => h2 v (cc v)
  have hadj : ∀ v w : Vfib ℓ, (fibreGraph ℓ).Adj v w ↔ (DK ℓ).Adj v.1 w.1 := fun v w => Iff.rfl
  have hbip : ∀ v w : Vfib ℓ, (fibreGraph ℓ).Adj v w → (v.1.1 = PL.P ↔ w.1.1 = PL.L) := by
    intro v w h
    rw [hadj] at h
    simp only [DK, coordGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · simp [h1, h2]
    · rw [h1, h2]; simp
  have hcol : ∀ v w : Vtx (4 * ℓ - 3) (Fin 256), colour cK v w = colour cK w v := by
    intro v w; simp [colour, add_comm]
  have hinj : Function.Injective f := by
    intro v v' hvv'
    have h1 := hf v
    have h2' := hf v'
    rw [hvv'] at h1
    -- both v and v' are neighbours of w = f v'
    have htag : v.1.1 = v'.1.1 := by
      have a1 := hbip v (f v') h1.1
      have a2 := hbip v' (f v') h2'.1
      cases hv : v.1.1 <;> cases hv' : v'.1.1 <;> simp_all
    have hcc : cc v = cc v' := by simp only [cc, htag]
    refine (h2 (f v') (cc v)).unique ⟨h1.1.symm, by rw [hcol]; exact h1.2⟩
      ⟨h2'.1.symm, by rw [hcol, hcc]; exact h2'.2⟩
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  set e := Equiv.ofBijective f hbij with he
  refine ⟨e.symm, ?_⟩
  ext w v
  rw [permMatrix_apply']
  have hiff : (e.symm w = v) ↔ ((DK ℓ).Adj v.1 w.1 ∧ colour cK v.1 w.1 = cK (cc v)) := by
    rw [Equiv.symm_apply_eq]
    constructor
    · rintro rfl
      exact hf v
    · intro h
      exact huniq v w h
  simp only [rawPerm, pairPerm]
  by_cases hc : e.symm w = v
  · rw [if_pos hc]; exact if_pos (hiff.mp hc)
  · rw [if_neg hc]; exact if_neg (fun h => hc (hiff.mpr h))

lemma encU_isPerm (m : ℕ)
    (h2 : ∀ v : Vfib (3 * m), ∀ c : Fin 256, ∃! w : Vfib (3 * m),
      (fibreGraph (3 * m)).Adj v w ∧ colour cK v.1 w.1 = cK c) (j : Fin 2048) :
    IsPermMat (encU m j) := by
  unfold encU
  exact ((rawPerm_isPerm _ h2 _).mul (rawPerm_isPerm _ h2 _)).mul (rawPerm_isPerm _ h2 _).inv

lemma vnU_isPerm (m : ℕ)
    (h2 : ∀ v : Vfib m, ∀ c : Fin 256, ∃! w : Vfib m,
      (fibreGraph m).Adj v w ∧ colour cK v.1 w.1 = cK c) (j : Fin 64) :
    IsPermMat (vnU m j) := rawPerm_isPerm _ h2 _

end fibre

section real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- a real matrix whose complexification is positive semidefinite is positive semidefinite -/
lemma psd_of_toC {M : Matrix n n ℝ} (h : (toC M).PosSemidef) : M.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec] at h ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have := congrFun (congrFun h.1 i) j
    simp only [toC, conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal] at this
    simpa using (Complex.ofReal_injective this)
  · have h2 := h.2 (fun i => (x i : ℂ))
    have e : star (fun i => (x i : ℂ)) ⬝ᵥ (toC M *ᵥ fun i => (x i : ℂ)) =
        ((star x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec, toC, Matrix.map_apply, Pi.star_apply, Complex.star_def,
        Complex.conj_ofReal, star_trivial]
      push_cast; rfl
    rw [e] at h2
    exact Complex.zero_le_real.mp h2

lemma toC_eq_of_im {M : Matrix n n ℂ} (h : ∀ i j, (M i j).im = 0) : toC (M.map Complex.re) = M := by
  ext i j
  apply Complex.ext <;> simp [toC, h i j]

lemma toC_one_sub_mul (F : Matrix n n ℝ) : toC (1 - F * F) = 1 - toC F * toC F := by
  have h : toC (1 - F * F) = (1 - F * F).map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
  have h2 : toC F = F.map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
  rw [h, h2, Matrix.map_sub _ (fun a b => map_sub _ a b), Matrix.map_mul,
    Matrix.map_one _ (map_zero _) (map_one _)]

lemma ntr_toC (M : Matrix n n ℝ) : ntr (toC M) = ((ntr M : ℝ) : ℂ) := by
  simp [ntr, toC, Matrix.trace, Matrix.map_apply]

end real

end G21
end s_Glue

section s_Arith

open RenyiGapFreeGirth

namespace G21

lemma card_Br (r : ℕ) : Fintype.card (Br 2048 8 r) = 2 ^ (15 * r) := by
  simp [Br, Letter, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, pow_mul]

lemma Dpar_ge (r : ℕ) (hr : 1 ≤ r) : 32768 ≤ Dpar r := by
  unfold Dpar
  have : 2 ^ 15 ≤ 2 ^ (15 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simpa using this

lemma tPar_ge (p0 : ℝ) (r : ℕ) : 3 ≤ tPar p0 r := by unfold tPar; omega

lemma hPar_ge (p0 : ℝ) (r : ℕ) : 6 * (Dpar r - 1) + tPar p0 r ≤ hPar p0 r := by
  unfold hPar; exact le_max_right _ _

lemma hPar_pos (p0 : ℝ) (r : ℕ) : 1 ≤ hPar p0 r := by
  have := hPar_ge p0 r; have := tPar_ge p0 r; omega

lemma mPar_ge (p0 : ℝ) (r : ℕ) : 64 ≤ mPar p0 r := by
  unfold mPar; have := hPar_pos p0 r; omega

lemma Npar_eq (p0 : ℝ) (r : ℕ) : Npar p0 r = 36864 * r * hPar p0 r - 56 * r := by
  unfold Npar mPar
  have h1 := hPar_pos p0 r
  have h7 : 7 ≤ 72 * (64 * hPar p0 r) := by omega
  zify [h7, show 56 * r ≤ 36864 * r * hPar p0 r by nlinarith]
  ring

lemma thetaPar_pos {p0 : ℝ} (hp0 : 0 < p0) : 0 < thetaPar p0 := by
  unfold thetaPar; exact lt_min hp0 (by norm_num)

lemma sPar_ge1 (p0 : ℝ) (r : ℕ) : 30 * r + 16 ≤ sPar p0 r := by unfold sPar; exact le_max_left _ _

lemma sPar_ge2 (p0 : ℝ) (r : ℕ) : ((r : ℝ) + 16) / thetaPar p0 ≤ sPar p0 r := by
  unfold sPar
  have h1 : ((r : ℝ) + 16) / thetaPar p0 ≤ (⌈((r : ℝ) + 16) / thetaPar p0⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈((r : ℝ) + 16) / thetaPar p0⌉₊ : ℝ) ≤ ((max (30 * r + 16) ⌈((r : ℝ) + 16) / thetaPar p0⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  linarith

lemma sPar_le {p0 : ℝ} (hp0 : 0 < p0) (r : ℕ) :
    (sPar p0 r : ℝ) ≤ 30 * r + 17 + ((r : ℝ) + 16) / thetaPar p0 := by
  unfold sPar
  have hθ := thetaPar_pos hp0
  have hx : 0 ≤ ((r : ℝ) + 16) / thetaPar p0 := by positivity
  have hc : (⌈((r : ℝ) + 16) / thetaPar p0⌉₊ : ℝ) < ((r : ℝ) + 16) / thetaPar p0 + 1 :=
    Nat.ceil_lt_add_one hx
  rcases le_total (30 * r + 16) ⌈((r : ℝ) + 16) / thetaPar p0⌉₊ with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; push_cast; linarith

lemma Npar_bound {p0 : ℝ} (hp0 : 0 < p0) (r : ℕ) (hr : 1 ≤ r) :
    (Npar p0 r : ℝ) ≤
      9216 * r * 2 ^ (30 * r) + 36864 * r * (45 * r + 20 + ((r : ℝ) + 16) / min p0 (1 / 2)) := by
  have hD := Dpar_ge r hr
  set D := Dpar r with hDdef
  set t := tPar p0 r with htdef
  set h := hPar p0 r with hhdef
  -- N ≤ 36864 r h
  have hN : (Npar p0 r : ℝ) ≤ 36864 * r * h := by
    have : Npar p0 r ≤ 36864 * r * h := by
      rw [Npar_eq]; exact Nat.sub_le _ _
    exact_mod_cast this
  -- h ≤ d/4 + t
  have hd : ((dpar r : ℕ) : ℝ) = (D : ℝ) * ((D : ℝ) - 1) := by
    unfold dpar; rw [← hDdef]; push_cast [Nat.cast_sub (show 1 ≤ D by omega)]; ring
  have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast tPar_ge p0 r
  have hh : (h : ℝ) ≤ (D : ℝ) * ((D : ℝ) - 1) / 4 + t := by
    have hDr : (32768 : ℝ) ≤ D := by exact_mod_cast hD
    simp only [hhdef, hPar]
    rcases le_total ⌈(((4 * dpar r + tPar p0 r + 3 : ℕ) : ℝ) / 16)⌉₊ (6 * (Dpar r - 1) + tPar p0 r) with hc | hc
    · rw [max_eq_right hc]
      push_cast [Nat.cast_sub (show 1 ≤ Dpar r by omega)]
      rw [← hDdef, ← htdef]
      nlinarith
    · rw [max_eq_left hc]
      set X : ℝ := (((4 * dpar r + tPar p0 r + 3 : ℕ) : ℝ) / 16) with hX
      have hx : (0 : ℝ) ≤ X := by positivity
      have h1 := Nat.ceil_lt_add_one hx
      have h2 : X = (4 * ((D : ℝ) * ((D : ℝ) - 1)) + t + 3) / 16 := by
        rw [hX]; push_cast; rw [hd, ← htdef]
      linarith
  -- d ≤ D²
  have hD2 : (D : ℝ) * ((D : ℝ) - 1) ≤ 2 ^ (30 * r) := by
    have hy : (D : ℝ) = (2 : ℝ) ^ (15 * r) := by rw [hDdef]; unfold Dpar; push_cast; rfl
    have h30 : (2 : ℝ) ^ (30 * r) = ((2 : ℝ) ^ (15 * r)) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    rw [hy, h30]
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (15 * r) := by positivity
    nlinarith
  have htle : (t : ℝ) ≤ 45 * r + 20 + ((r : ℝ) + 16) / min p0 (1 / 2) := by
    have := sPar_le hp0 r
    simp only [htdef, tPar]
    push_cast
    unfold thetaPar at this
    linarith
  have hr0 : (0 : ℝ) ≤ r := by positivity
  calc (Npar p0 r : ℝ) ≤ 36864 * r * h := hN
    _ ≤ 36864 * r * ((D : ℝ) * ((D : ℝ) - 1) / 4 + t) := by gcongr
    _ = 9216 * r * ((D : ℝ) * ((D : ℝ) - 1)) + 36864 * r * t := by ring
    _ ≤ 9216 * r * 2 ^ (30 * r) + 36864 * r * (45 * r + 20 + ((r : ℝ) + 16) / min p0 (1 / 2)) := by
        gcongr

lemma delta_pos (p0 : ℝ) (r : ℕ) : 0 < deltaPar p0 r := by unfold deltaPar; positivity

lemma h78b (p0 : ℝ) (r : ℕ) :
    (Fintype.card (Br 2048 8 r) : ℝ) ^ 2 * deltaPar p0 r ≤ ((2 : ℝ) ^ 16)⁻¹ := by
  rw [card_Br]
  unfold deltaPar
  have hs := sPar_ge1 p0 r
  push_cast
  rw [← pow_mul, show 15 * r * 2 = 30 * r by ring]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
    le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma h78c {p0 : ℝ} (hp0 : 0 < p0) (r : ℕ) :
    deltaPar p0 r ^ min p0 (1 / 2) ≤ ((2 : ℝ) ^ (r + 16))⁻¹ := by
  have hθ : 0 < min p0 (1 / 2) := lt_min hp0 (by norm_num)
  have hs := sPar_ge2 p0 r
  unfold thetaPar at hs
  unfold deltaPar
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [inv_le_inv₀ (by positivity) (by positivity), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := (div_le_iff₀ hθ).mp hs
  push_cast
  linarith

end G21
end s_Arith

section s_Jensen2

open Matrix

namespace L62

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- quadratic form of a Hermitian functional calculus -/
lemma quad_cfc {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) (ψ : n → ℂ) :
    star ψ ⬝ᵥ (cfc f H *ᵥ ψ) =
      ∑ k, ((f (hH.eigenvalues k) * ‖(star (hH.eigenvectorUnitary : Matrix n n ℂ) *ᵥ ψ) k‖ ^ 2 : ℝ) : ℂ) := by
  rw [hH.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  set c : n → ℂ := star U *ᵥ ψ
  have h1 : (U * diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) * star U) *ᵥ ψ =
      U *ᵥ (diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) *ᵥ c) := by
    simp only [c, mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, dotProduct_mulVec]
  have h2 : star ψ ᵥ* U = star c := by
    simp only [c, star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [h2]
  simp only [dotProduct, mulVec_diagonal, Function.comp_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [← Complex.conj_mul']
  simp only [RCLike.star_def]
  change (starRingEnd ℂ) (c k) * (((f (hH.eigenvalues k) : ℝ) : ℂ) * c k) = _
  ring

/-- spectral Jensen inequality -/
lemma jensen_cfc {H : Matrix n n ℂ} (hH : H.IsHermitian) (f g : ℝ → ℝ)
    (hg : ConvexOn ℝ Set.univ g) (hfg : ∀ y, g y ≤ f y) (ψ : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    g (star ψ ⬝ᵥ (H *ᵥ ψ)).re ≤ (star ψ ⬝ᵥ (cfc f H *ᵥ ψ)).re := by
  set w : n → ℝ := fun k => ‖(star (hH.eigenvectorUnitary : Matrix n n ℂ) *ᵥ ψ) k‖ ^ 2
  have hw0 : ∀ k ∈ Finset.univ, 0 ≤ w k := fun k _ => by positivity
  have hw1 : ∑ k, w k = 1 := by
    have h := quad_cfc hH (fun _ => 1) ψ
    rw [cfc_const_one ℝ H, one_mulVec, hψ] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, one_mul, Complex.re_sum, Complex.ofReal_re] at h'
    exact h'.symm
  have hH' : (star ψ ⬝ᵥ (H *ᵥ ψ)).re = ∑ k, w k • hH.eigenvalues k := by
    have h := quad_cfc hH id ψ
    rw [cfc_id ℝ H] at h
    rw [h]
    simp only [Complex.re_sum, Complex.ofReal_re, id, smul_eq_mul, w]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hF : (star ψ ⬝ᵥ (cfc f H *ᵥ ψ)).re = ∑ k, w k * f (hH.eigenvalues k) := by
    rw [quad_cfc hH f ψ]
    simp only [Complex.re_sum, Complex.ofReal_re, w]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hH', hF]
  calc g (∑ k, w k • hH.eigenvalues k) ≤ ∑ k, w k • g (hH.eigenvalues k) :=
        hg.map_sum_le hw0 hw1 (fun k _ => Set.mem_univ _)
    _ ≤ ∑ k, w k * f (hH.eigenvalues k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hfg _) (hw0 k (Finset.mem_univ _))

/-- the squared Chebyshev matrix as a functional calculus -/
lemma cheb_sq_eq_cfc {H : Matrix n n ℂ} (hH : H.IsHermitian) (B : ℝ) (m : ℕ) :
    (Polynomial.aeval (((B : ℂ))⁻¹ • H) (Polynomial.Chebyshev.T ℂ (m : ℤ))) ^ 2 =
      cfc (fun y => ((Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (B⁻¹ * y)) ^ 2) H := by
  have hsa : IsSelfAdjoint H := hH
  rw [← Polynomial.Chebyshev.map_T (algebraMap ℝ ℂ), Polynomial.aeval_map_algebraMap]
  have hs : ((B : ℂ))⁻¹ • H = (B⁻¹ : ℝ) • H := by
    rw [← Complex.ofReal_inv, Complex.coe_smul]
  rw [hs, ← cfc_polynomial (Polynomial.Chebyshev.T ℝ (m : ℤ)) ((B⁻¹ : ℝ) • H) ((IsSelfAdjoint.all (B⁻¹ : ℝ)).smul hsa)]
  rw [← cfc_comp_smul (B⁻¹ : ℝ) (fun y => (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval y) H]
  rw [← cfc_pow (fun y => (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (B⁻¹ • y)) 2 H]
  rfl

end L62
end s_Jensen2

section s_SphP

open MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise

namespace L62


lemma vol_ball_pos (ι : Type*) [Fintype ι] : 0 < (volume : Measure (EuclideanSpace ℝ ι)) (ball 0 1) :=
  measure_ball_pos _ _ one_pos

lemma toSphere_univ_ne_zero (ι : Type*) [Fintype ι] (hd : 1 ≤ Fintype.card ι) :
    (volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ ≠ 0 := by
  rw [Measure.toSphere_apply_univ]
  refine mul_ne_zero ?_ (vol_ball_pos ι).ne'
  simp [finrank_euclideanSpace]; omega

lemma toSphere_univ_ne_top (ι : Type*) [Fintype ι] :
    (volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _

instance sphere_prob (ι : Type*) [Fintype ι] [Fact (1 ≤ Fintype.card ι)] :
    IsProbabilityMeasure (RenyiGapFreeGirth.sphereMeasure ι) := by
  constructor
  simp only [RenyiGapFreeGirth.sphereMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (toSphere_univ_ne_zero ι Fact.out) (toSphere_univ_ne_top ι)

end L62
end s_SphP

section s_Moment

open MeasureTheory Metric Real Set
open scoped RealInnerProductSpace

namespace P63

section gamma

lemma Gamma_add_nat (x : ℝ) (hx : 0 < x) (k : ℕ) :
    Gamma (x + k) = Gamma x * ∏ l ∈ Finset.range k, (x + l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    push_cast
    rw [← add_assoc, Gamma_add_one (by positivity)]
    ring

/-- the radial Gaussian moments -/
lemma H_eq (s : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ s * exp (-r ^ 2) = (1 / 2) * Gamma ((s + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (s : ℝ)) (by norm_num)
    (by have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; linarith)
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma H_pos (s : ℕ) : 0 < ∫ r in Ioi (0 : ℝ), r ^ s * exp (-r ^ 2) := by
  rw [H_eq]
  have : 0 < Gamma ((s + 1) / 2) := Gamma_pos_of_pos (by positivity)
  positivity

lemma g_even (j : ℕ) : ∫ t : ℝ, t ^ (2 * j) * exp (-t ^ 2) = Gamma (j + 1 / 2) := by
  calc ∫ t : ℝ, t ^ (2 * j) * exp (-t ^ 2) = ∫ t : ℝ, |t| ^ (2 * j) * exp (-|t| ^ 2) := by
        congr 1; funext t; rw [Even.pow_abs ⟨j, by ring⟩, sq_abs]
    _ = 2 * ∫ y in Ioi (0 : ℝ), y ^ (2 * j) * exp (-y ^ 2) :=
        integral_comp_abs (f := fun y : ℝ => y ^ (2 * j) * exp (-y ^ 2))
    _ = Gamma (j + 1 / 2) := by
        rw [H_eq]; push_cast; ring_nf

lemma g_odd (j : ℕ) : ∫ t : ℝ, t ^ (2 * j + 1) * exp (-t ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => t ^ (2 * j + 1) * exp (-t ^ 2)) volume
  simp only [neg_sq, Odd.neg_pow (⟨j, rfl⟩ : Odd (2 * j + 1)), neg_mul, integral_neg] at h
  linarith

end gamma

section gauss

variable (ι : Type*) [Fintype ι]

lemma norm_sq_euclid' (x : EuclideanSpace ℝ ι) : ‖x‖ ^ 2 = ∑ i, (x.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun p _ => sq_nonneg _)]
  simp

/-- the Gaussian moment in product form -/
lemma gauss_prod (α : ι → ℕ) :
    ∫ x : EuclideanSpace ℝ ι, (∏ i, (x.ofLp i) ^ (α i)) * exp (-‖x‖ ^ 2) =
      ∏ i, ∫ t : ℝ, t ^ (α i) * exp (-t ^ 2) := by
  have h : ∀ x : EuclideanSpace ℝ ι, (∏ i, (x.ofLp i) ^ (α i)) * exp (-‖x‖ ^ 2) =
      (fun y : ι → ℝ => ∏ i, (y i ^ (α i) * exp (-(y i) ^ 2))) x.ofLp := by
    intro x
    simp only
    rw [Finset.prod_mul_distrib, norm_sq_euclid', ← Real.exp_sum, ← Finset.sum_neg_distrib]
  have key := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).integral_comp'
    (fun y : ι → ℝ => ∏ i, (y i ^ (α i) * exp (-(y i) ^ 2)))
  calc ∫ x : EuclideanSpace ℝ ι, (∏ i, (x.ofLp i) ^ (α i)) * exp (-‖x‖ ^ 2)
      = ∫ x : EuclideanSpace ℝ ι, (fun y : ι → ℝ => ∏ i, (y i ^ (α i) * exp (-(y i) ^ 2)))
          ((MeasurableEquiv.toLp 2 (ι → ℝ)).symm x) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => h x)
    _ = ∫ y : ι → ℝ, ∏ i, (y i ^ (α i) * exp (-(y i) ^ 2)) := key
    _ = ∏ i, ∫ t : ℝ, t ^ (α i) * exp (-t ^ 2) := by
        rw [volume_pi]
        exact integral_fintype_prod_eq_prod (fun i t => t ^ (α i) * exp (-t ^ 2))

end gauss

section polar

variable (ι : Type*) [Fintype ι]

/-- polar decomposition of the Gaussian moment -/
lemma polar (hn : Nonempty ι) (α : ι → ℕ) :
    ∫ x : EuclideanSpace ℝ ι, (∏ i, (x.ofLp i) ^ (α i)) * exp (-‖x‖ ^ 2) =
      (∫ θ, ∏ i, ((θ : EuclideanSpace ℝ ι).ofLp i) ^ (α i)
          ∂((volume : Measure (EuclideanSpace ℝ ι)).toSphere)) *
        ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1) *
          (r ^ (∑ i, α i) * exp (-r ^ 2)) := by
  have hnt : Nontrivial (EuclideanSpace ℝ ι) := by
    have : 0 < Module.finrank ℝ (EuclideanSpace ℝ ι) := by
      rw [finrank_euclideanSpace]; exact Fintype.card_pos
    exact Module.nontrivial_of_finrank_pos this
  set μ := (volume : Measure (EuclideanSpace ℝ ι))
  set F : EuclideanSpace ℝ ι → ℝ := fun x => (∏ i, (x.ofLp i) ^ (α i)) * exp (-‖x‖ ^ 2) with hF
  set gθ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ :=
    fun θ => ∏ i, ((θ : EuclideanSpace ℝ ι).ofLp i) ^ (α i) with hgθ
  set hr : Ioi (0 : ℝ) → ℝ := fun r => (r : ℝ) ^ (∑ i, α i) * exp (-(r : ℝ) ^ 2) with hhr
  have hpt : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℝ ι)),
      F x.1 = gθ (homeomorphUnitSphereProd _ x).1 * hr (homeomorphUnitSphereProd _ x).2 := by
    rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := hx
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    simp only [hF, hgθ, hhr, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    have hcoord : ∀ i, x.ofLp i = ‖x‖ * (‖x‖⁻¹ • x).ofLp i := by
      intro i; simp [PiLp.smul_apply, smul_eq_mul]; field_simp
    have : (∏ i, (x.ofLp i) ^ (α i)) = ‖x‖ ^ (∑ i, α i) * ∏ i, ((‖x‖⁻¹ • x).ofLp i) ^ (α i) := by
      conv_lhs => rw [Finset.prod_congr rfl fun i _ => by rw [hcoord i]]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [this]
    ring
  calc ∫ x, F x ∂μ = ∫ x : ({0}ᶜ : Set (EuclideanSpace ℝ ι)), F x.1 ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x => F x),
          restrict_compl_singleton]
    _ = ∫ x : ({0}ᶜ : Set (EuclideanSpace ℝ ι)),
          (fun p => gθ p.1 * hr p.2) (homeomorphUnitSphereProd _ x) ∂(μ.comap (↑)) := by
        congr 1; funext x; exact hpt x
    _ = ∫ p, gθ p.1 * hr p.2 ∂(μ.toSphere.prod (Measure.volumeIoiPow
          (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1))) :=
        μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) (fun p => gθ p.1 * hr p.2)
    _ = (∫ θ, gθ θ ∂μ.toSphere) * ∫ r, hr r ∂(Measure.volumeIoiPow
          (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1)) := integral_prod_mul gθ hr
    _ = _ := by
        congr 1
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul,
          integral_subtype_comap measurableSet_Ioi
            (fun a => Real.toNNReal (a ^ (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1)) •
              (a ^ (∑ i, α i) * exp (-a ^ 2)))]
        · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

end polar

section moment

variable (ι : Type*) [Fintype ι]

lemma radial_eq (n s : ℕ) (hn : 1 ≤ n) :
    ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (r ^ s * exp (-r ^ 2)) =
      (1 / 2) * Gamma ((n : ℝ) / 2 + (s : ℝ) / 2) := by
  have h := H_eq (s + (n - 1))
  have e : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (r ^ s * exp (-r ^ 2)) =
      ∫ r in Ioi (0 : ℝ), r ^ (s + (n - 1)) * exp (-r ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [pow_add]; ring
  rw [e, h]
  congr 2
  have : ((s + (n - 1) : ℕ) : ℝ) = (s : ℝ) + (n : ℝ) - 1 := by
    rw [Nat.cast_add, Nat.cast_sub hn]; push_cast; ring
  rw [this]; ring

/-- spherical moments are rational -/
theorem moment_rat (hn : Nonempty ι) (α : ι → ℕ) :
    ∃ q : ℚ, ∫ θ, ∏ i, ((θ : EuclideanSpace ℝ ι).ofLp i) ^ (α i)
      ∂(RenyiGapFreeGirth.sphereMeasure ι) = q := by
  classical
  have hn1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  set n := Fintype.card ι with hndef
  set S : (ι → ℕ) → ℝ := fun β => ∫ θ, ∏ i, ((θ : EuclideanSpace ℝ ι).ofLp i) ^ (β i)
    ∂((volume : Measure (EuclideanSpace ℝ ι)).toSphere) with hS
  have hpol : ∀ β : ι → ℕ, (∏ i, ∫ t : ℝ, t ^ (β i) * exp (-t ^ 2)) =
      S β * ((1 / 2) * Gamma ((n : ℝ) / 2 + ((∑ i, β i : ℕ) : ℝ) / 2)) := by
    intro β
    rw [← gauss_prod, polar ι hn β, hdim, radial_eq n _ hn1]
  -- the normalisation
  have hσ : ∀ β : ι → ℕ, ∫ θ, ∏ i, ((θ : EuclideanSpace ℝ ι).ofLp i) ^ (β i)
      ∂(RenyiGapFreeGirth.sphereMeasure ι) = S β / S 0 := by
    intro β
    simp only [RenyiGapFreeGirth.sphereMeasure]
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    have h0 : S 0 = ((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ).toReal := by
      simp [hS, measureReal_def]
    rw [h0, div_eq_inv_mul]
  have hG0 : 0 < Gamma ((n : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have hhalf : 0 < Gamma (1 / 2) := Gamma_pos_of_pos (by norm_num)
  have hS0 : S 0 = (Gamma (1 / 2)) ^ n / ((1 / 2) * Gamma ((n : ℝ) / 2)) := by
    have h := hpol 0
    simp only [Pi.zero_apply, pow_zero, one_mul, Finset.sum_const_zero, Nat.cast_zero, zero_div,
      add_zero] at h
    have hg : ∫ t : ℝ, exp (-t ^ 2) = Gamma (1 / 2) := by
      have := g_even 0
      simpa using this
    rw [hg, Finset.prod_const, Finset.card_univ] at h
    rw [h]; field_simp
  by_cases hodd : ∃ i, Odd (α i)
  · obtain ⟨i, j, hj⟩ := hodd
    refine ⟨0, ?_⟩
    have hz : (∏ i, ∫ t : ℝ, t ^ (α i) * exp (-t ^ 2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hj]; exact g_odd j)
    have hpos : 0 < (1 / 2) * Gamma ((n : ℝ) / 2 + ((∑ i, α i : ℕ) : ℝ) / 2) := by
      have := Gamma_pos_of_pos (show (0 : ℝ) < (n : ℝ) / 2 + ((∑ i, α i : ℕ) : ℝ) / 2 by positivity)
      positivity
    have hSα : S α = 0 := by
      have h := hpol α
      rw [hz] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hpos.ne'
    rw [hσ, hSα]; simp
  · push Not at hodd
    have hev : ∀ i, α i = 2 * (α i / 2) := fun i => by
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp (hodd i)
      omega
    set β : ι → ℕ := fun i => α i / 2 with hβ
    set J := ∑ i, β i with hJ
    have hsum : (∑ i, α i) = 2 * J := by
      rw [hJ, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hev i
    set P : ℚ := ∏ i, ∏ l ∈ Finset.range (β i), ((1 : ℚ) / 2 + l) with hP
    set Q : ℚ := ∏ l ∈ Finset.range J, ((n : ℚ) / 2 + l) with hQ
    have hQpos : (0 : ℝ) < (Q : ℝ) := by
      rw [hQ]; push_cast
      exact Finset.prod_pos fun l _ => by positivity
    refine ⟨P / Q, ?_⟩
    have hgα : (∏ i, ∫ t : ℝ, t ^ (α i) * exp (-t ^ 2)) = (Gamma (1 / 2)) ^ n * (P : ℝ) := by
      have : ∀ i, ∫ t : ℝ, t ^ (α i) * exp (-t ^ 2) =
          Gamma (1 / 2) * ∏ l ∈ Finset.range (β i), ((1 : ℝ) / 2 + l) := by
        intro i
        rw [hev i, g_even, show ((α i / 2 : ℕ) : ℝ) + 1 / 2 = 1 / 2 + ((β i : ℕ) : ℝ) by
          rw [hβ]; ring, Gamma_add_nat _ (by norm_num)]
      rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, hP]
      push_cast; rfl
    have hGJ : Gamma ((n : ℝ) / 2 + ((∑ i, α i : ℕ) : ℝ) / 2) = Gamma ((n : ℝ) / 2) * (Q : ℝ) := by
      rw [hsum, show (((2 * J : ℕ) : ℝ) / 2) = (J : ℝ) by push_cast; ring,
        Gamma_add_nat _ (by positivity), hQ]
      push_cast; rfl
    have hSα : S α = (Gamma (1 / 2)) ^ n * (P : ℝ) / ((1 / 2) * (Gamma ((n : ℝ) / 2) * (Q : ℝ))) := by
      have h := hpol α
      rw [hgα, hGJ] at h
      rw [h]; field_simp
    rw [hσ, hSα, hS0]
    push_cast
    field_simp

end moment

end P63
end s_Moment

section s_PolyInt

open MeasureTheory Metric Matrix

namespace P63
open RenyiGapFreeGirth

/-- the field of algebraic numbers inside `ℂ` -/
noncomputable abbrev KA : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

lemma mem_KA {z : ℂ} : z ∈ KA ↔ IsAlgebraic ℚ z := mem_algebraicClosure_iff

lemma I_mem_KA : Complex.I ∈ KA := by
  rw [mem_KA]
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  · simp

lemma ratCast_mem_KA (q : ℚ) : (q : ℂ) ∈ KA := by
  rw [mem_KA]; exact isAlgebraic_algebraMap q

lemma natCast_mem_KA (n : ℕ) : (n : ℂ) ∈ KA := by
  have := ratCast_mem_KA n; simpa using this

lemma intCast_mem_KA (n : ℤ) : (n : ℂ) ∈ KA := by
  have := ratCast_mem_KA n; simpa using this

variable {η : Type*} [Fintype η]

/-- polynomial functions of the coordinates with algebraic coefficients -/
def AF (f : EuclideanSpace ℝ η → ℂ) : Prop :=
  ∃ Q : MvPolynomial η KA, ∀ x, f x = MvPolynomial.aeval (fun p => ((x.ofLp p : ℝ) : ℂ)) Q

lemma AF.add {f g : EuclideanSpace ℝ η → ℂ} (hf : AF f) (hg : AF g) : AF (fun x => f x + g x) := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun x => by show f x + g x = _; rw [map_add, ← hP, ← hQ]⟩

lemma AF.mul {f g : EuclideanSpace ℝ η → ℂ} (hf : AF f) (hg : AF g) : AF (fun x => f x * g x) := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun x => by show f x * g x = _; rw [map_mul, ← hP, ← hQ]⟩

lemma AF.const {c : ℂ} (hc : c ∈ KA) : AF (fun _ : EuclideanSpace ℝ η => c) :=
  ⟨MvPolynomial.C ⟨c, hc⟩, fun x => by simp⟩

lemma AF.coord (p : η) : AF (fun x : EuclideanSpace ℝ η => ((x.ofLp p : ℝ) : ℂ)) :=
  ⟨MvPolynomial.X p, fun x => by simp⟩

lemma AF.zero : AF (fun _ : EuclideanSpace ℝ η => (0 : ℂ)) := AF.const (zero_mem _)

lemma AF.neg {f : EuclideanSpace ℝ η → ℂ} (hf : AF f) : AF (fun x => -f x) := by
  have := (AF.const (η := η) (neg_mem (one_mem KA))).mul hf
  simpa using this

lemma AF.sub {f g : EuclideanSpace ℝ η → ℂ} (hf : AF f) (hg : AF g) : AF (fun x => f x - g x) := by
  have := hf.add hg.neg
  simpa [sub_eq_add_neg] using this

lemma AF.smul {f : EuclideanSpace ℝ η → ℂ} {c : ℂ} (hc : c ∈ KA) (hf : AF f) :
    AF (fun x => c * f x) := (AF.const hc).mul hf

lemma AF.sum {β : Type*} (s : Finset β) (f : β → EuclideanSpace ℝ η → ℂ) (hf : ∀ b ∈ s, AF (f b)) :
    AF (fun x => ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (AF.zero (η := η))
  | insert a s ha ih =>
    have := (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert ha] using this

lemma AF.congr {f g : EuclideanSpace ℝ η → ℂ} (hf : AF f) (h : ∀ x, f x = g x) : AF g := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P, fun x => by rw [← h, hP]⟩

/-- monomials -/
noncomputable def mono (d : η →₀ ℕ) (x : EuclideanSpace ℝ η) : ℝ := ∏ p, (x.ofLp p) ^ (d p)

lemma aeval_eq_sum (Q : MvPolynomial η KA) (x : EuclideanSpace ℝ η) :
    MvPolynomial.aeval (fun p => ((x.ofLp p : ℝ) : ℂ)) Q =
      ∑ d ∈ Q.support, ((Q.coeff d : KA) : ℂ) * ((mono d x : ℝ) : ℂ) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [mono]

end P63
end s_PolyInt

section s_Int

open MeasureTheory Metric Matrix

namespace P63
open RenyiGapFreeGirth

variable {η : Type*} [Fintype η]

lemma integrable_sphere' [IsFiniteMeasure (sphereMeasure η)] {E : Type*} [NormedAddCommGroup E]
    (f : sphere (0 : EuclideanSpace ℝ η) 1 → E) (hf : Continuous f) :
    Integrable f (sphereMeasure η) :=
  hf.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport f) (Set.subset_univ _))

lemma mono_continuous (d : η →₀ ℕ) : Continuous (mono d) := by
  unfold mono
  exact continuous_finset_prod _ fun p _ =>
    ((continuous_apply p).comp (PiLp.continuous_ofLp 2 _)).pow _

/-- integrals of algebraic polynomial functions over the sphere are algebraic -/
lemma AF.integral_mem [IsFiniteMeasure (sphereMeasure η)] (hn : Nonempty η)
    {f : EuclideanSpace ℝ η → ℂ} (hf : AF f) :
    (∫ θ, f (θ : EuclideanSpace ℝ η) ∂(sphereMeasure η)) ∈ KA := by
  obtain ⟨Q, hQ⟩ := hf
  have h1 : ∀ θ : sphere (0 : EuclideanSpace ℝ η) 1, f (θ : EuclideanSpace ℝ η) =
      ∑ d ∈ Q.support, ((Q.coeff d : KA) : ℂ) * ((mono d (θ : EuclideanSpace ℝ η) : ℝ) : ℂ) :=
    fun θ => by rw [hQ, aeval_eq_sum]
  simp_rw [h1]
  rw [integral_finset_sum]
  · refine sum_mem fun d _ => ?_
    rw [integral_const_mul]
    refine mul_mem (Q.coeff d).2 ?_
    rw [integral_complex_ofReal]
    obtain ⟨q, hq⟩ := moment_rat η hn (⇑d)
    have : ∫ θ, mono d (θ : EuclideanSpace ℝ η) ∂(sphereMeasure η) = (q : ℝ) := by
      rw [← hq]; rfl
    rw [this]
    have := ratCast_mem_KA q
    simpa using this
  · intro d _
    apply integrable_sphere'
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((mono_continuous d).comp continuous_subtype_val))

section mat

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- matrix-valued polynomial functions with algebraic coefficients -/
def MAF (Φ : EuclideanSpace ℝ η → Matrix n n ℂ) : Prop := ∀ i j, AF (fun x => Φ x i j)

lemma MAF.add {Φ Ψ : EuclideanSpace ℝ η → Matrix n n ℂ} (h1 : MAF Φ) (h2 : MAF Ψ) :
    MAF (fun x => Φ x + Ψ x) := fun i j => (h1 i j).add (h2 i j)

lemma MAF.mul {Φ Ψ : EuclideanSpace ℝ η → Matrix n n ℂ} (h1 : MAF Φ) (h2 : MAF Ψ) :
    MAF (fun x => Φ x * Ψ x) := fun i j => by
  simp only [Matrix.mul_apply]
  exact AF.sum _ _ fun k _ => (h1 i k).mul (h2 k j)

lemma MAF.smul {Φ : EuclideanSpace ℝ η → Matrix n n ℂ} {c : ℂ} (hc : c ∈ KA) (h : MAF Φ) :
    MAF (fun x => c • Φ x) := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact (h i j).smul hc

lemma MAF.const {M : Matrix n n ℂ} (hM : ∀ i j, M i j ∈ KA) : MAF (fun _ : EuclideanSpace ℝ η => M) :=
  fun i j => AF.const (hM i j)

lemma MAF.one : MAF (fun _ : EuclideanSpace ℝ η => (1 : Matrix n n ℂ)) :=
  MAF.const fun i j => by
    rw [Matrix.one_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _

lemma MAF.pow {Φ : EuclideanSpace ℝ η → Matrix n n ℂ} (h : MAF Φ) (k : ℕ) :
    MAF (fun x => Φ x ^ k) := by
  induction k with
  | zero => simpa using (MAF.one (η := η) (n := n))
  | succ k ih =>
    have := ih.mul h
    simpa [pow_succ] using this

lemma MAF.sum {β : Type*} (s : Finset β) (Φ : β → EuclideanSpace ℝ η → Matrix n n ℂ)
    (h : ∀ b ∈ s, MAF (Φ b)) : MAF (fun x => ∑ b ∈ s, Φ b x) := fun i j => by
  simp only [Matrix.sum_apply]
  exact AF.sum _ _ fun b hb => h b hb i j

lemma MAF.aeval {Φ : EuclideanSpace ℝ η → Matrix n n ℂ} (h : MAF Φ) (p : Polynomial ℂ)
    (hp : ∀ k, p.coeff k ∈ KA) : MAF (fun x => Polynomial.aeval (Φ x) p) := by
  have e : ∀ x, Polynomial.aeval (Φ x) p =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • (Φ x) ^ k := by
    intro x
    rw [Polynomial.aeval_eq_sum_range]
  intro i j
  refine AF.congr (f := fun x => (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • (Φ x) ^ k) i j) ?_
    (fun x => by show _ = (Polynomial.aeval (Φ x) p) i j; rw [e x])
  exact (MAF.sum _ _ fun k _ => (h.pow k).smul (hp k)) i j

/-- spherical averages of algebraic polynomial matrices are algebraic -/
lemma MAF.sphereAvg_mem [IsFiniteMeasure (sphereMeasure η)] (hne : Nonempty η)
    {Φ : EuclideanSpace ℝ η → Matrix n n ℂ} (h : MAF Φ) (i j : n) :
    sphereAvg Φ i j ∈ KA := by
  simp only [sphereAvg, Matrix.of_apply]
  exact (h i j).integral_mem hne

end mat

end P63
end s_Int

section s_Spec

open MeasureTheory Metric Matrix

namespace P63
open RenyiGapFreeGirth

section spec

variable {η : Type*} [Fintype η] {n : Type*} [Fintype n] [DecidableEq n]

lemma MAF.fsmul {c : EuclideanSpace ℝ η → ℂ} (hc : AF c) {M : Matrix n n ℂ}
    (hM : ∀ i j, M i j ∈ KA) : MAF (fun x => c x • M) := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hc.mul (AF.const (hM i j))

lemma inv_two_mem_KA : (2 : ℂ)⁻¹ ∈ KA := inv_mem (by simpa using natCast_mem_KA 2)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma AF_adOf (s t : κ) : AF (fun x : EuclideanSpace ℝ (OffDiag κ) => adOf x s t) := by
  by_cases h : s ≠ t
  · refine AF.congr (f := fun x : EuclideanSpace ℝ (OffDiag κ) =>
      (2 : ℂ)⁻¹ * ((((x.ofLp ⟨(s, t), h⟩ : ℝ) : ℂ) + ((x.ofLp ⟨(t, s), Ne.symm h⟩ : ℝ) : ℂ)) +
        Complex.I * (((x.ofLp ⟨(s, t), h⟩ : ℝ) : ℂ) - ((x.ofLp ⟨(t, s), Ne.symm h⟩ : ℝ) : ℂ))))
      ?_ ?_
    · exact ((AF.coord _).add (AF.coord _)).add ((AF.coord _).sub (AF.coord _) |>.smul I_mem_KA)
        |>.smul inv_two_mem_KA
    · intro x
      simp only [adOf, dif_pos h]
      push_cast; ring
  · refine AF.congr (AF.zero) fun x => ?_
    simp only [adOf, dif_neg h]

/-- `x ↦ T_{A(x)}` is an algebraic polynomial matrix -/
lemma MAF_testT (W : κ → Matrix n n ℝ) (hW : ∀ s i j, toC (W s) i j ∈ KA) :
    MAF (η := OffDiag κ) (fun x => testT W (adOf x)) := by
  unfold testT
  refine MAF.sum _ _ fun s _ => MAF.sum _ _ fun t _ => ?_
  by_cases h : s ≠ t
  · simp only [if_pos h]
    refine MAF.fsmul (AF_adOf s t) fun i j => ?_
    simp only [Matrix.mul_apply, conjTranspose_apply]
    refine sum_mem fun k _ => mul_mem ?_ (hW t k j)
    have := hW s k i
    simp only [toC, Matrix.map_apply] at this ⊢
    rw [Complex.star_def, Complex.conj_ofReal]; exact this
  · simp only [if_neg h]
    exact MAF.const fun i j => zero_mem _

lemma AF_zOf (s : κ) : AF (fun y : EuclideanSpace ℝ (κ × Fin 2) => zOf y s) := by
  simp only [zOf]
  exact (AF.coord _).add ((AF.coord _).smul I_mem_KA)

lemma MAF_testL (W : κ → Matrix n n ℝ) (hW : ∀ s i j, toC (W s) i j ∈ KA) :
    MAF (η := κ × Fin 2) (fun y => testL W (zOf y)) := by
  unfold testL
  exact MAF.sum _ _ fun s _ => MAF.fsmul (AF_zOf s) (hW s)

lemma MAF_testLH (W : κ → Matrix n n ℝ) (hW : ∀ s i j, toC (W s) i j ∈ KA) :
    MAF (η := κ × Fin 2) (fun y => (testL W (zOf y))ᴴ) := by
  have e : ∀ y : EuclideanSpace ℝ (κ × Fin 2), (testL W (zOf y))ᴴ =
      ∑ s, (((y.ofLp (s, 0) : ℝ) : ℂ) - Complex.I * ((y.ofLp (s, 1) : ℝ) : ℂ)) • (toC (W s))ᴴ := by
    intro y
    simp only [testL, conjTranspose_sum, conjTranspose_smul, zOf]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    simp [Complex.star_def, map_add, map_mul, Complex.conj_I]
    ring
  intro i j
  refine AF.congr (f := fun y => (∑ s, (((y.ofLp (s, 0) : ℝ) : ℂ) - Complex.I * ((y.ofLp (s, 1) : ℝ) : ℂ)) •
      (toC (W s))ᴴ) i j) ?_ (fun y => by show _ = ((testL W (zOf y))ᴴ) i j; rw [e y])
  refine (MAF.sum _ _ fun s _ => MAF.fsmul ((AF.coord _).sub ((AF.coord _).smul I_mem_KA)) ?_) i j
  intro a b
  have := hW s b a
  simp only [conjTranspose_apply, toC, Matrix.map_apply] at this ⊢
  rw [Complex.star_def, Complex.conj_ofReal]; exact this

lemma cheb_coeff_mem (m : ℕ) (k : ℕ) : (Polynomial.Chebyshev.T ℂ (m : ℤ)).coeff k ∈ KA := by
  rw [← Polynomial.Chebyshev.map_T (Int.castRingHom ℂ), Polynomial.coeff_map]
  exact intCast_mem_KA _

lemma sqrt_nat_inv_mem (N : ℕ) : ((Real.sqrt N : ℝ) : ℂ)⁻¹ ∈ KA := by
  refine inv_mem ?_
  rw [mem_KA]
  refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [← mem_KA]; simpa using natCast_mem_KA N

end spec

end P63
end s_Spec

section s_Sym

open MeasureTheory Metric Matrix
open scoped Pointwise

namespace P63
open RenyiGapFreeGirth

section inv

variable {η : Type*} [Fintype η]

/-- a linear isometry acting on the unit sphere -/
noncomputable def sphMap (L : EuclideanSpace ℝ η ≃ₗᵢ[ℝ] EuclideanSpace ℝ η) :
    sphere (0 : EuclideanSpace ℝ η) 1 → sphere (0 : EuclideanSpace ℝ η) 1 :=
  fun θ => ⟨L θ, by rw [mem_sphere_zero_iff_norm, L.norm_map]; exact norm_eq_of_mem_sphere θ⟩

lemma sphMap_continuous (L : EuclideanSpace ℝ η ≃ₗᵢ[ℝ] EuclideanSpace ℝ η) :
    Continuous (sphMap L) :=
  (L.continuous.comp continuous_subtype_val).subtype_mk _

noncomputable def sphEquiv (L : EuclideanSpace ℝ η ≃ₗᵢ[ℝ] EuclideanSpace ℝ η) :
    sphere (0 : EuclideanSpace ℝ η) 1 ≃ᵐ sphere (0 : EuclideanSpace ℝ η) 1 where
  toFun := sphMap L
  invFun := sphMap L.symm
  left_inv θ := Subtype.ext (by simp [sphMap])
  right_inv θ := Subtype.ext (by simp [sphMap])
  measurable_toFun := (sphMap_continuous L).measurable
  measurable_invFun := (sphMap_continuous L.symm).measurable

lemma toSphere_preserving (L : EuclideanSpace ℝ η ≃ₗᵢ[ℝ] EuclideanSpace ℝ η) :
    MeasurePreserving (sphEquiv L) ((volume : Measure (EuclideanSpace ℝ η)).toSphere)
      ((volume : Measure (EuclideanSpace ℝ η)).toSphere) := by
  refine ⟨(sphEquiv L).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphEquiv L).measurable hs, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ ((sphEquiv L).measurable hs)]
  congr 1
  have himg : Subtype.val '' ((sphEquiv L) ⁻¹' s) = L.symm '' (Subtype.val '' s) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨(sphEquiv L θ : EuclideanSpace ℝ η), ⟨_, hθ, rfl⟩, by simp [sphEquiv, sphMap]⟩
    · rintro ⟨y, ⟨θ, hθ, rfl⟩, rfl⟩
      refine ⟨sphMap L.symm θ, ?_, rfl⟩
      have : sphEquiv L (sphMap L.symm θ) = θ := Subtype.ext (by simp [sphEquiv, sphMap])
      rw [this]; exact hθ
  rw [himg]
  have hsm : Set.Ioo (0 : ℝ) 1 • (L.symm '' (Subtype.val '' s)) =
      L.symm '' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext z
    simp only [Set.mem_smul, Set.mem_image]
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨r • y, ⟨r, hr, y, hy, rfl⟩, by simp⟩
    · rintro ⟨w, ⟨r, hr, y, hy, rfl⟩, rfl⟩
      exact ⟨r, hr, L.symm y, ⟨y, hy, rfl⟩, by simp⟩
  rw [hsm]
  have hpre : ⇑L.symm '' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
      L.toHomeomorph.toMeasurableEquiv ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro hz
      exact ⟨L z, hz, by simp⟩
  rw [hpre]
  have hmp : MeasurePreserving L.toHomeomorph.toMeasurableEquiv volume volume := L.measurePreserving
  exact hmp.measure_preimage_equiv _

lemma integral_sphere_LI (L : EuclideanSpace ℝ η ≃ₗᵢ[ℝ] EuclideanSpace ℝ η)
    (f : sphere (0 : EuclideanSpace ℝ η) 1 → ℂ) :
    ∫ θ, f (sphEquiv L θ) ∂(sphereMeasure η) = ∫ θ, f θ ∂(sphereMeasure η) := by
  simp only [sphereMeasure]
  rw [integral_smul_measure, integral_smul_measure, (toSphere_preserving L).integral_comp' f]

end inv

section conj

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- entrywise complex conjugation as an `ℝ`-algebra homomorphism -/
noncomputable def cj : Matrix n n ℂ →ₐ[ℝ] Matrix n n ℂ := (Complex.conjAe.toAlgHom).mapMatrix

lemma cj_apply (M : Matrix n n ℂ) (i j : n) : cj M i j = starRingEnd ℂ (M i j) := rfl

lemma cj_cheb_sq (M : Matrix n n ℂ) (c : ℝ) (m : ℕ) :
    cj ((Polynomial.aeval ((c : ℂ) • M) (Polynomial.Chebyshev.T ℂ (m : ℤ))) ^ 2) =
      (Polynomial.aeval ((c : ℂ) • cj M) (Polynomial.Chebyshev.T ℂ (m : ℤ))) ^ 2 := by
  rw [← Polynomial.Chebyshev.map_T (algebraMap ℝ ℂ), Polynomial.aeval_map_algebraMap,
    Polynomial.aeval_map_algebraMap, map_pow, ← Polynomial.aeval_algHom_apply]
  congr 2
  rw [Complex.coe_smul, Complex.coe_smul, map_smul]

lemma cj_gram_pow (L : Matrix n n ℂ) (c : ℝ) (m : ℕ) :
    cj (((c : ℂ) • (Lᴴ * L)) ^ m) = ((c : ℂ) • ((cj L)ᴴ * cj L)) ^ m := by
  rw [map_pow, Complex.coe_smul, Complex.coe_smul, map_smul, map_mul]
  congr 3

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma cj_testT (W : κ → Matrix n n ℝ) (A : Matrix κ κ ℂ) :
    cj (testT W A) = testT W (A.map (starRingEnd ℂ)) := by
  ext i j
  simp only [cj_apply, testT, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · simp [Matrix.mul_apply, conjTranspose_apply, toC, map_sum]
  · simp

lemma cj_testL (W : κ → Matrix n n ℝ) (z : κ → ℂ) :
    cj (testL W z) = testL W (fun s => starRingEnd ℂ (z s)) := by
  ext i j
  simp [cj_apply, testL, Matrix.sum_apply, map_sum, toC]

/-- the coordinate swap `x_{st} ↦ x_{ts}` -/
def swapE (κ : Type*) : OffDiag κ ≃ OffDiag κ where
  toFun p := ⟨(p.1.2, p.1.1), p.2.symm⟩
  invFun p := ⟨(p.1.2, p.1.1), p.2.symm⟩
  left_inv p := rfl
  right_inv p := rfl

noncomputable def swapLI (κ : Type*) [Fintype κ] [DecidableEq κ] :
    EuclideanSpace ℝ (OffDiag κ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (OffDiag κ) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (swapE κ)

lemma adOf_swap (x : EuclideanSpace ℝ (OffDiag κ)) :
    adOf (swapLI κ x) = (adOf x).map (starRingEnd ℂ) := by
  ext s t
  simp only [adOf, Matrix.map_apply]
  split_ifs with h
  · change ((((x.ofLp ⟨(t, s), Ne.symm h⟩ + x.ofLp ⟨(s, t), h⟩ : ℝ) : ℂ) +
        Complex.I * ((x.ofLp ⟨(t, s), Ne.symm h⟩ - x.ofLp ⟨(s, t), h⟩ : ℝ) : ℂ)) / 2) =
      starRingEnd ℂ ((((x.ofLp ⟨(s, t), h⟩ + x.ofLp ⟨(t, s), Ne.symm h⟩ : ℝ) : ℂ) +
        Complex.I * ((x.ofLp ⟨(s, t), h⟩ - x.ofLp ⟨(t, s), Ne.symm h⟩ : ℝ) : ℂ)) / 2)
    simp only [map_div₀, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    push_cast
    ring
  · simp

/-- the reflection `y_{s,1} ↦ -y_{s,1}` -/
noncomputable def reflLI (κ : Type*) [Fintype κ] :
    EuclideanSpace ℝ (κ × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (κ × Fin 2) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun p : κ × Fin 2 =>
    if p.2 = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

lemma zOf_refl (y : EuclideanSpace ℝ (κ × Fin 2)) (s : κ) :
    zOf (reflLI κ y) s = starRingEnd ℂ (zOf y s) := by
  simp [zOf, reflLI, LinearIsometryEquiv.piLpCongrRight_apply, map_add, map_mul,
    Complex.conj_I, Complex.conj_ofReal]

end conj

end P63
end s_Sym

section s_Real

open MeasureTheory Metric Matrix

namespace P63
open RenyiGapFreeGirth

variable {n : Type*} [Fintype n] [DecidableEq n] {η : Type*} [Fintype η]

lemma sphereAvg_real (Φ : EuclideanSpace ℝ η → Matrix n n ℂ)
    (L : EuclideanSpace ℝ η ≃ₗᵢ[ℝ] EuclideanSpace ℝ η) (hΦ : ∀ x, cj (Φ x) = Φ (L x)) (i j : n) :
    (sphereAvg Φ i j).im = 0 := by
  have h : starRingEnd ℂ (sphereAvg Φ i j) = sphereAvg Φ i j := by
    simp only [sphereAvg, Matrix.of_apply]
    rw [← integral_conj]
    have : ∀ θ : sphere (0 : EuclideanSpace ℝ η) 1,
        starRingEnd ℂ (Φ (θ : EuclideanSpace ℝ η) i j) =
          (fun θ' : sphere (0 : EuclideanSpace ℝ η) 1 => Φ (θ' : EuclideanSpace ℝ η) i j)
            (sphEquiv L θ) := by
      intro θ
      have := congrFun (congrFun (hΦ (θ : EuclideanSpace ℝ η)) i) j
      rw [cj_apply] at this
      rw [this]; rfl
    simp_rw [this]
    exact integral_sphere_LI L (fun θ' => Φ (θ' : EuclideanSpace ℝ η) i j)
  exact Complex.conj_eq_iff_im.mp h

lemma smul_real_im {c : ℝ} {M : Matrix n n ℂ} (h : ∀ i j, (M i j).im = 0) (i j : n) :
    (((c : ℂ) • M) i j).im = 0 := by
  simp [Matrix.smul_apply, h i j]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma R2_real_gen (W : κ → Matrix n n ℝ) (J α : ℝ) (m : ℕ) (i j : n) :
    (((α : ℂ) • sphereAvg (ι := OffDiag κ) fun x =>
      (Polynomial.aeval (((J : ℂ))⁻¹ • testT W (adOf x)) (Polynomial.Chebyshev.T ℂ (m : ℤ))) ^ 2)
        i j).im = 0 := by
  refine smul_real_im (fun i j => sphereAvg_real _ (swapLI κ) (fun x => ?_) i j) i j
  rw [show ((J : ℂ))⁻¹ = ((J⁻¹ : ℝ) : ℂ) by push_cast; rfl, cj_cheb_sq, cj_testT, ← adOf_swap]

lemma RInf_real_gen (W : κ → Matrix n n ℝ) (a α : ℝ) (m : ℕ) (i j : n) :
    (((α : ℂ) • sphereAvg (ι := κ × Fin 2) fun y =>
      (((a : ℂ))⁻¹ • ((testL W (zOf y))ᴴ * testL W (zOf y))) ^ m) i j).im = 0 := by
  refine smul_real_im (fun i j => sphereAvg_real _ (reflLI κ) (fun y => ?_) i j) i j
  have hz : (fun s => starRingEnd ℂ (zOf y s)) = zOf (reflLI κ y) :=
    funext fun s => (zOf_refl y s).symm
  rw [show ((a : ℂ))⁻¹ = ((a⁻¹ : ℝ) : ℂ) by push_cast; rfl, cj_gram_pow, cj_testL, hz]

end P63
end s_Real

section s_Alg

open Matrix Polynomial

namespace P63
open RenyiGapFreeGirth

/-- real algebraic complex numbers -/
def RA (z : ℂ) : Prop := z ∈ KA ∧ z.im = 0

lemma RA.add {z w : ℂ} (hz : RA z) (hw : RA w) : RA (z + w) :=
  ⟨add_mem hz.1 hw.1, by simp [hz.2, hw.2]⟩

lemma RA.mul {z w : ℂ} (hz : RA z) (hw : RA w) : RA (z * w) :=
  ⟨mul_mem hz.1 hw.1, by simp [Complex.mul_im, hz.2, hw.2]⟩

lemma RA.zero : RA 0 := ⟨zero_mem _, by simp⟩
lemma RA.one : RA 1 := ⟨one_mem _, by simp⟩

lemma RA.sum {β : Type*} (s : Finset β) (f : β → ℂ) (h : ∀ b ∈ s, RA (f b)) : RA (∑ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RA.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma RA.ofReal {x : ℝ} (hx : IsAlgebraic ℚ x) : RA (x : ℂ) := by
  refine ⟨?_, by simp⟩
  rw [mem_KA]
  exact (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mpr hx

lemma RA.re_alg {z : ℂ} (hz : RA z) : IsAlgebraic ℚ z.re := by
  have h1 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz.2])
  have h2 := mem_KA.mp hz.1
  rw [h1] at h2
  exact (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp h2

lemma RA.isRealAlg {z : ℂ} (hz : RA z) : IsRealAlg z := ⟨hz.2, hz.re_alg⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma RA_mul_mat {M N : Matrix n n ℂ} (hM : ∀ i j, RA (M i j)) (hN : ∀ i j, RA (N i j)) :
    ∀ i j, RA ((M * N) i j) := fun i j => by
  rw [Matrix.mul_apply]
  exact RA.sum _ _ fun k _ => (hM i k).mul (hN k j)

lemma RA_pow_mat {M : Matrix n n ℂ} (hM : ∀ i j, RA (M i j)) (k : ℕ) : ∀ i j, RA ((M ^ k) i j) := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact RA.one
    · exact RA.zero
  | succ k ih =>
    rw [pow_succ]
    exact RA_mul_mat ih hM

instance KA_alg : Algebra.IsAlgebraic ℚ KA := by
  constructor
  intro x
  have h := mem_KA.mp x.2
  exact (isAlgebraic_algebraMap_iff (algebraMap KA ℂ).injective).mp h

/-- the eigenvalues of a Hermitian matrix with algebraic entries are algebraic -/
lemma eig_alg {M : Matrix n n ℂ} (hM : M.IsHermitian) (hK : ∀ i j, M i j ∈ KA) (k : n) :
    IsAlgebraic ℚ (hM.eigenvalues k) := by
  set MK : Matrix n n KA := fun i j => ⟨M i j, hK i j⟩
  have hMK : MK.map (algebraMap KA ℂ) = M := by ext i j; rfl
  have hroot : aeval ((hM.eigenvalues k : ℝ) : ℂ) MK.charpoly = 0 := by
    rw [aeval_def, ← eval_map, ← Matrix.charpoly_map, hMK, hM.charpoly_eq, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  have halg : IsAlgebraic KA ((hM.eigenvalues k : ℝ) : ℂ) :=
    ⟨MK.charpoly, (Matrix.charpoly_monic MK).ne_zero, hroot⟩
  have h2 : IsAlgebraic ℚ ((hM.eigenvalues k : ℝ) : ℂ) := halg.restrictScalars ℚ
  exact (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp h2

/-- real algebraic numbers -/
noncomputable abbrev KR : IntermediateField ℚ ℝ := algebraicClosure ℚ ℝ

/-- the functional calculus of a Hermitian matrix with real algebraic entries, by a function taking
algebraic values at the eigenvalues, has real algebraic entries (Lagrange interpolation) -/
lemma cfc_RA {M : Matrix n n ℂ} (hM : M.IsHermitian) (hRA : ∀ i j, RA (M i j)) (f : ℝ → ℝ)
    (hf : ∀ k, IsAlgebraic ℚ (f (hM.eigenvalues k))) : ∀ i j, RA ((cfc f M) i j) := by
  classical
  have hev : ∀ k, hM.eigenvalues k ∈ KR := fun k =>
    mem_algebraicClosure_iff.mpr (eig_alg hM (fun i j => (hRA i j).1) k)
  set s : Finset KR := Finset.univ.image (fun k => (⟨hM.eigenvalues k, hev k⟩ : KR)) with hs
  set rr : KR → KR := fun y => if h : IsAlgebraic ℚ (f y) then ⟨f y, mem_algebraicClosure_iff.mpr h⟩
    else 0 with hrr
  set p : KR[X] := Lagrange.interpolate s id rr with hp
  set q : ℝ[X] := p.map (algebraMap KR ℝ) with hq
  have hqe : ∀ k, q.eval (hM.eigenvalues k) = f (hM.eigenvalues k) := by
    intro k
    set y : KR := ⟨hM.eigenvalues k, hev k⟩ with hy
    have hys : y ∈ s := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have hnode := Lagrange.eval_interpolate_at_node (s := s) (v := id) rr (Set.injOn_id _) hys
    simp only [id] at hnode
    rw [hq, eval_map]
    calc eval₂ (algebraMap KR ℝ) (hM.eigenvalues k) p = algebraMap KR ℝ (eval y p) :=
          eval₂_at_apply (algebraMap KR ℝ) y
      _ = f (hM.eigenvalues k) := by
          have hf' : IsAlgebraic ℚ (f (y : ℝ)) := hf k
          rw [hp, hnode, hrr]
          simp only [dif_pos hf']
          rfl
  have hcfc : cfc f M = Polynomial.aeval M q := by
    rw [← cfc_polynomial q M]
    refine cfc_congr fun x hx => ?_
    rw [hM.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨k, rfl⟩ := hx
    exact (hqe k).symm
  intro i j
  rw [hcfc, Polynomial.aeval_eq_sum_range, Matrix.sum_apply]
  refine RA.sum _ _ fun k _ => ?_
  rw [Matrix.smul_apply, Complex.real_smul]
  refine (RA.ofReal ?_).mul (RA_pow_mat hRA k i j)
  rw [hq, coeff_map]
  exact mem_algebraicClosure_iff.mp (p.coeff k).2

end P63
end s_Alg

section s_Ffacts

open Matrix
open scoped ComplexOrder

namespace P63
open RenyiGapFreeGirth

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma cont_spec (N : Matrix n n ℂ) (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ N) :=
  (Matrix.finite_real_spectrum (A := N)).continuousOn g

/-- the functional calculus of a nonnegative function is positive semidefinite -/
lemma psd_cfc {N : Matrix n n ℂ} (hN : N.IsHermitian) (g : ℝ → ℝ)
    (hg : ∀ k, 0 ≤ g (hN.eigenvalues k)) : (cfc g N).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨(cfc_predicate g N).isHermitian, fun v => ?_⟩
  rw [L62.quad_cfc hN g v]
  have : 0 ≤ ∑ k, (g (hN.eigenvalues k) *
      ‖(star (hN.eigenvectorUnitary : Matrix n n ℂ) *ᵥ v) k‖ ^ 2 : ℝ) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hg k) (sq_nonneg _)
  rw [← Complex.ofReal_sum]
  exact Complex.zero_le_real.mpr this

/-- the functional calculus of a positive function is positive definite -/
lemma pd_cfc {N : Matrix n n ℂ} (hN : N.IsHermitian) (g : ℝ → ℝ)
    (hg : ∀ k, 0 < g (hN.eigenvalues k)) : (cfc g N).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨(cfc_predicate g N).isHermitian, fun v hv => ?_⟩
  rw [L62.quad_cfc hN g v]
  set U : Matrix n n ℂ := (hN.eigenvectorUnitary : Matrix n n ℂ)
  have hc : star U *ᵥ v ≠ 0 := by
    intro h
    apply hv
    have hU : U * star U = 1 := Unitary.mul_star_self_of_mem (hN.eigenvectorUnitary).2
    calc v = (U * star U) *ᵥ v := by rw [hU, one_mulVec]
      _ = U *ᵥ (star U *ᵥ v) := by rw [mulVec_mulVec]
      _ = 0 := by rw [h, mulVec_zero]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hc
  have : 0 < ∑ k, (g (hN.eigenvalues k) * ‖(star U *ᵥ v) k‖ ^ 2 : ℝ) := by
    refine Finset.sum_pos' (fun j _ => mul_nonneg (hg j).le (sq_nonneg _)) ⟨k, Finset.mem_univ _, ?_⟩
    exact mul_pos (hg k) (pow_pos (norm_pos_iff.mpr (by simpa using hk)) 2)
  rw [← Complex.ofReal_sum]
  exact Complex.zero_lt_real.mpr this

/-- eigenvalues of `1 + R` with `R ⪰ 0` are at least one -/
lemma eig_ge_one {R : Matrix n n ℂ} (hR : R.PosSemidef) (hN : (1 + R).IsHermitian) (k : n) :
    1 ≤ hN.eigenvalues k := by
  rw [hN.eigenvalues_eq k]
  set u := ⇑(hN.eigenvectorBasis k)
  have hu : star u ⬝ᵥ u = 1 := by
    have h := (hN.eigenvectorBasis).orthonormal.1 k
    rw [EuclideanSpace.norm_eq] at h
    have h2 : ∑ i, ‖(hN.eigenvectorBasis k).ofLp i‖ ^ 2 = 1 := by
      have := Real.sqrt_eq_one.mp h
      exact this
    simp only [dotProduct, Pi.star_apply]
    have : ∀ i, star (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [RCLike.star_def, Complex.conj_mul']; push_cast; rfl
    simp_rw [this]
    rw [← Complex.ofReal_sum]
    have h3 : ∑ i, ‖u i‖ ^ 2 = 1 := h2
    rw [h3]; simp
  rw [add_mulVec, one_mulVec, dotProduct_add, hu]
  have h0 := (posSemidef_iff_dotProduct_mulVec.mp hR).2 u
  have : 0 ≤ (star u ⬝ᵥ (R *ᵥ u)).re := (Complex.nonneg_iff.mp h0).1
  simp only [map_add, RCLike.one_re]
  change 1 ≤ 1 + (star u ⬝ᵥ (R *ᵥ u)).re
  linarith

section filt

variable {R : Matrix n n ℂ} (hR : R.PosSemidef)
include hR

lemma N_herm : (1 + R).IsHermitian := (isHermitian_one).add hR.1

lemma N_sa : IsSelfAdjoint (1 + R) := N_herm hR

/-- the filter `F = (1 + R)^{-1/2}` -/
noncomputable def filt (R : Matrix n n ℂ) : Matrix n n ℂ := cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (1 + R)

lemma spec_ge_one {x : ℝ} (hx : x ∈ spectrum ℝ (1 + R)) : 1 ≤ x := by
  rw [(N_herm hR).spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨k, rfl⟩ := hx
  exact eig_ge_one hR (N_herm hR) k

omit hR in
lemma filt_herm : (filt R).IsHermitian :=
  IsSelfAdjoint.isHermitian (cfc_predicate (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (1 + R))

lemma filt_pd : (filt R).PosDef :=
  pd_cfc (N_herm hR) _ fun k => Real.rpow_pos_of_pos (by linarith [eig_ge_one hR (N_herm hR) k]) _

lemma one_sub_filt_psd : (1 - filt R).PosSemidef := by
  have h : (1 : Matrix n n ℂ) - filt R = cfc (fun x : ℝ => 1 - x ^ (-(1 / 2 : ℝ))) (1 + R) := by
    rw [cfc_sub (fun _ => (1 : ℝ)) (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (1 + R)
      (cont_spec _ _) (cont_spec _ _), cfc_const_one ℝ (1 + R) (N_sa hR)]
    rfl
  rw [h]
  refine psd_cfc (N_herm hR) _ fun k => ?_
  have h1 := eig_ge_one hR (N_herm hR) k
  have : (N_herm hR).eigenvalues k ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  linarith

omit hR in
lemma filt_mul_filt : filt R * filt R = cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ))) (1 + R) := by
  rw [filt, ← cfc_mul _ _ (1 + R) (cont_spec _ _) (cont_spec _ _)]

lemma one_sub_filt_sq_eq : (1 : Matrix n n ℂ) - filt R * filt R =
      cfc (fun x : ℝ => 1 - x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ))) (1 + R) := by
  rw [filt_mul_filt, cfc_sub (fun _ => (1 : ℝ)) _ (1 + R) (cont_spec _ _) (cont_spec _ _),
    cfc_const_one ℝ (1 + R) (N_sa hR)]

lemma one_sub_filt_sq_psd : (1 - filt R * filt R).PosSemidef := by
  rw [one_sub_filt_sq_eq hR]
  refine psd_cfc (N_herm hR) _ fun k => ?_
  have h1 := eig_ge_one hR (N_herm hR) k
  have h2 : (N_herm hR).eigenvalues k ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have h3 : 0 ≤ (N_herm hR).eigenvalues k ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  nlinarith

lemma filt_N_filt : filt R * (1 + R) * filt R = 1 := by
  have e : filt R * (1 + R) * filt R = cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (1 + R) *
      cfc (fun x : ℝ => x) (1 + R) * cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (1 + R) := by
    rw [cfc_id' ℝ (1 + R) (N_sa hR)]; rfl
  rw [e, ← cfc_mul _ _ (1 + R) (cont_spec _ _) (cont_spec _ _),
    ← cfc_mul _ _ (1 + R) (cont_spec _ _) (cont_spec _ _)]
  refine Eq.trans ?_ (cfc_const_one ℝ (1 + R) (N_sa hR))
  refine cfc_congr fun x hx => ?_
  have hx1 := spec_ge_one hR hx
  have hx0 : 0 < x := by linarith
  rw [mul_comm (x ^ (-(1 / 2 : ℝ))) x, mul_assoc, ← Real.rpow_add hx0]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp

lemma filt_sqrt : ∃ H : Matrix n n ℂ, Hᴴ * H = 1 - filt R * filt R := by
  refine ⟨cfc (fun x : ℝ => Real.sqrt (1 - x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)))) (1 + R), ?_⟩
  rw [(IsSelfAdjoint.isHermitian (cfc_predicate
    (fun x : ℝ => Real.sqrt (1 - x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)))) (1 + R))).eq,
    ← cfc_mul _ _ (1 + R) (cont_spec _ _) (cont_spec _ _), one_sub_filt_sq_eq hR]
  refine cfc_congr fun x hx => ?_
  have hx1 := spec_ge_one hR hx
  have h2 : x ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have h3 : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  exact Real.mul_self_sqrt (by nlinarith)

omit hR in
lemma filt_conj_mono {X Y : Matrix n n ℂ} (h : LoewnerLE X Y) :
    LoewnerLE (filt R * X * filt R) (filt R * Y * filt R) := by
  unfold LoewnerLE at h ⊢
  have := h.conjTranspose_mul_mul_same (filt R)
  rw [(filt_herm (R := R)).eq] at this
  convert this using 1
  rw [Matrix.mul_sub, Matrix.sub_mul]

end filt

end P63
end s_Ffacts

section s_OpN

open Matrix
open scoped ComplexOrder

namespace P63
open RenyiGapFreeGirth

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma eigvec_unit {H : Matrix n n ℂ} (hH : H.IsHermitian) (k : n) :
    star ⇑(hH.eigenvectorBasis k) ⬝ᵥ ⇑(hH.eigenvectorBasis k) = 1 := by
  set u := ⇑(hH.eigenvectorBasis k)
  have h := (hH.eigenvectorBasis).orthonormal.1 k
  rw [EuclideanSpace.norm_eq] at h
  have h2 : ∑ i, ‖(hH.eigenvectorBasis k).ofLp i‖ ^ 2 = 1 := Real.sqrt_eq_one.mp h
  simp only [dotProduct, Pi.star_apply]
  have : ∀ i, star (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [RCLike.star_def, Complex.conj_mul']; push_cast; rfl
  simp_rw [this]
  rw [← Complex.ofReal_sum]
  have h3 : ∑ i, ‖u i‖ ^ 2 = 1 := h2
  rw [h3]; simp

lemma eig_le {H : Matrix n n ℂ} (hH : H.IsHermitian) (b : ℝ) (hP : LoewnerLE H ((b : ℂ) • 1))
    (k : n) : hH.eigenvalues k ≤ b := by
  rw [hH.eigenvalues_eq k]
  set u := ⇑(hH.eigenvectorBasis k)
  have h0 := (posSemidef_iff_dotProduct_mulVec.mp hP).2 u
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, eigvec_unit hH k] at h0
  have := (Complex.nonneg_iff.mp h0).1
  simp only [Complex.sub_re, smul_eq_mul, mul_one, Complex.ofReal_re] at this
  change (star u ⬝ᵥ (H *ᵥ u)).re ≤ b
  linarith

lemma eig_ge {H : Matrix n n ℂ} (hH : H.IsHermitian) (b : ℝ) (hP : LoewnerLE (-((b : ℂ) • 1)) H)
    (k : n) : -b ≤ hH.eigenvalues k := by
  rw [hH.eigenvalues_eq k]
  set u := ⇑(hH.eigenvectorBasis k)
  have h0 := (posSemidef_iff_dotProduct_mulVec.mp hP).2 u
  rw [sub_neg_eq_add, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul,
    eigvec_unit hH k] at h0
  have := (Complex.nonneg_iff.mp h0).1
  simp only [Complex.add_re, smul_eq_mul, mul_one, Complex.ofReal_re] at this
  change -b ≤ (star u ⬝ᵥ (H *ᵥ u)).re
  linarith

/-- a Hermitian matrix with `-c ⪯ M ⪯ c` has operator norm at most `c` -/
lemma opNorm_le_of_two_sided {M : Matrix n n ℂ} (hM : M.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (h1 : LoewnerLE (-((c : ℂ) • 1)) M) (h2 : LoewnerLE M ((c : ℂ) • 1)) : opNorm M ≤ c := by
  have hsa : IsSelfAdjoint M := hM
  have hMM : M * M = cfc (fun x : ℝ => x * x) M := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) M ((Matrix.finite_real_spectrum (A := M)).continuousOn _)
      ((Matrix.finite_real_spectrum (A := M)).continuousOn _), cfc_id' ℝ M hsa]
  have hsq : LoewnerLE (Mᴴ * M) (((c ^ 2 : ℝ) : ℂ) • 1) := by
    unfold LoewnerLE
    rw [hM.eq, hMM]
    have : ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - cfc (fun x : ℝ => x * x) M =
        cfc (fun x : ℝ => c ^ 2 - x * x) M := by
      rw [cfc_sub (fun _ => c ^ 2) (fun x : ℝ => x * x) M
        ((Matrix.finite_real_spectrum (A := M)).continuousOn _)
        ((Matrix.finite_real_spectrum (A := M)).continuousOn _), cfc_const (c ^ 2) M hsa]
      rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    rw [this]
    refine psd_cfc hM _ fun k => ?_
    have a := eig_le hM c h2 k
    have b := eig_ge hM c h1 k
    nlinarith
  unfold opNorm
  have hb : (⨆ j, sqSing M j) ≤ c ^ 2 := by
    refine Real.iSup_le (fun j => ?_) (sq_nonneg c)
    exact eig_le (isHermitian_conjTranspose_mul_self M) (c ^ 2) hsq j
  calc Real.sqrt (⨆ j, sqSing M j) ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hb
    _ = c := Real.sqrt_sq hc

end P63
end s_OpN

section s_Lin

open Matrix MeasureTheory Metric
open scoped ComplexOrder

namespace P63
open RenyiGapFreeGirth

section lin

variable {n : Type*} [Fintype n] [DecidableEq n] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
lemma adOf_apply_ne (x : EuclideanSpace ℝ (OffDiag κ)) (s t : κ) (h : s ≠ t) :
    adOf x s t = (((x.ofLp (⟨(s, t), h⟩ : OffDiag κ) + x.ofLp (⟨(t, s), Ne.symm h⟩ : OffDiag κ) : ℝ) : ℂ) +
      Complex.I * ((x.ofLp (⟨(s, t), h⟩ : OffDiag κ) - x.ofLp (⟨(t, s), Ne.symm h⟩ : OffDiag κ) : ℝ) : ℂ)) / 2 := by
  simp only [adOf, dif_pos h]

omit [Fintype κ] in
lemma adOf_apply_eq (x : EuclideanSpace ℝ (OffDiag κ)) (s : κ) : adOf x s s = 0 := by
  simp [adOf]

lemma adOf_add (x y : EuclideanSpace ℝ (OffDiag κ)) : adOf (x + y) = adOf x + adOf y := by
  ext s t
  rw [Matrix.add_apply]
  by_cases h : s ≠ t
  · rw [adOf_apply_ne _ _ _ h, adOf_apply_ne _ _ _ h, adOf_apply_ne _ _ _ h]
    have e1 : (x + y).ofLp (⟨(s, t), h⟩ : OffDiag κ) =
        x.ofLp (⟨(s, t), h⟩ : OffDiag κ) + y.ofLp (⟨(s, t), h⟩ : OffDiag κ) := rfl
    have e2 : (x + y).ofLp (⟨(t, s), Ne.symm h⟩ : OffDiag κ) =
        x.ofLp (⟨(t, s), Ne.symm h⟩ : OffDiag κ) + y.ofLp (⟨(t, s), Ne.symm h⟩ : OffDiag κ) := rfl
    rw [e1, e2]
    push_cast; ring
  · push Not at h; subst h; simp [adOf_apply_eq]

lemma adOf_smul (c : ℝ) (x : EuclideanSpace ℝ (OffDiag κ)) : adOf (c • x) = (c : ℂ) • adOf x := by
  ext s t
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases h : s ≠ t
  · rw [adOf_apply_ne _ _ _ h, adOf_apply_ne _ _ _ h]
    have e1 : (c • x).ofLp (⟨(s, t), h⟩ : OffDiag κ) = c * x.ofLp (⟨(s, t), h⟩ : OffDiag κ) := rfl
    have e2 : (c • x).ofLp (⟨(t, s), Ne.symm h⟩ : OffDiag κ) =
        c * x.ofLp (⟨(t, s), Ne.symm h⟩ : OffDiag κ) := rfl
    rw [e1, e2]
    push_cast; ring
  · push Not at h; subst h; simp [adOf_apply_eq]

lemma testT_add (W : κ → Matrix n n ℝ) (A B : Matrix κ κ ℂ) :
    testT W (A + B) = testT W A + testT W B := by
  unfold testT
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · rw [Matrix.add_apply, add_smul]
  · simp

lemma testT_smul (W : κ → Matrix n n ℝ) (c : ℂ) (A : Matrix κ κ ℂ) :
    testT W (c • A) = c • testT W A := by
  unfold testT
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · rw [Matrix.smul_apply, smul_eq_mul, mul_smul]
  · simp

lemma testT_zero (W : κ → Matrix n n ℝ) : testT W 0 = 0 := by
  simpa using testT_smul W 0 0

lemma testL_smul (W : κ → Matrix n n ℝ) (c : ℂ) (z : κ → ℂ) :
    testL W (c • z) = c • testL W z := by
  unfold testL
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_smul]

lemma testT_herm (W : κ → Matrix n n ℝ) {A : Matrix κ κ ℂ} (hA : A.IsHermitian) :
    (testT W A).IsHermitian := by
  unfold testT
  rw [IsHermitian, conjTranspose_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : s ≠ t
  · rw [if_pos h, if_pos (Ne.symm h), conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
    congr 1
    have := congrFun (congrFun hA t) s
    rw [conjTranspose_apply] at this
    rw [← this]
  · rw [if_neg h, if_neg (fun h' => h (Ne.symm h')), conjTranspose_zero]

/-- the off-diagonal coordinates of a matrix in `A_D` -/
noncomputable def coordOf (A : Matrix κ κ ℂ) : EuclideanSpace ℝ (OffDiag κ) :=
  WithLp.toLp 2 fun p => (A p.1.1 p.1.2).re + (A p.1.1 p.1.2).im

lemma adOf_coordOf {A : Matrix κ κ ℂ} (hA : InAD A) : adOf (coordOf A) = A := by
  ext s t
  simp only [adOf]
  split_ifs with h
  · have hts : A t s = starRingEnd ℂ (A s t) := by
      have := congrFun (congrFun hA.1 s) t
      rw [conjTranspose_apply] at this
      rw [← this]; simp
    simp only [coordOf, PiLp.toLp_apply]
    rw [hts]
    apply Complex.ext <;> simp <;> ring
  · push Not at h
    rw [h, hA.2 t]

lemma norm_coordOf {A : Matrix κ κ ℂ} (hA : InAD A) : ‖coordOf A‖ = hsNorm A := by
  unfold hsNorm
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [coordOf, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  -- the cross terms cancel in pairs
  have hcross : ∑ p : OffDiag κ, (A p.1.1 p.1.2).re * (A p.1.1 p.1.2).im = 0 := by
    have hsym : ∑ p : OffDiag κ, (A p.1.1 p.1.2).re * (A p.1.1 p.1.2).im =
        ∑ p : OffDiag κ, -((A p.1.1 p.1.2).re * (A p.1.1 p.1.2).im) := by
      refine Fintype.sum_equiv (swapE κ) _ _ fun p => ?_
      have := congrFun (congrFun hA.1 p.1.1) p.1.2
      rw [conjTranspose_apply] at this
      show (A p.1.1 p.1.2).re * (A p.1.1 p.1.2).im = -((A p.1.2 p.1.1).re * (A p.1.2 p.1.1).im)
      rw [← this]
      simp [Complex.star_def]
    rw [Finset.sum_neg_distrib] at hsym
    linarith
  have hexp : ∀ p : OffDiag κ, ((A p.1.1 p.1.2).re + (A p.1.1 p.1.2).im) ^ 2 =
      ‖A p.1.1 p.1.2‖ ^ 2 + 2 * ((A p.1.1 p.1.2).re * (A p.1.1 p.1.2).im) := by
    intro p
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  -- sum over off-diagonal pairs = full double sum (diagonal vanishes)
  rw [← Finset.sum_product', Finset.univ_product_univ]
  have : ∑ p : OffDiag κ, ‖A p.1.1 p.1.2‖ ^ 2 =
      ∑ q ∈ (Finset.univ : Finset (κ × κ)).filter (fun q => q.1 ≠ q.2), ‖A q.1 q.2‖ ^ 2 :=
    (Finset.sum_subtype _ (fun q => by simp) (fun q : κ × κ => ‖A q.1 q.2‖ ^ 2)).symm
  rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with h
  · rfl
  · push Not at h; rw [h, hA.2]; simp

end lin

end P63
end s_Lin

section s_Tr

open MeasureTheory Metric Matrix
open scoped Pointwise

namespace P63
open RenyiGapFreeGirth

section inv2

variable {η η' : Type*} [Fintype η] [Fintype η']

noncomputable def sphMap2 (L : EuclideanSpace ℝ η ≃ₗᵢ[ℝ] EuclideanSpace ℝ η') :
    sphere (0 : EuclideanSpace ℝ η) 1 → sphere (0 : EuclideanSpace ℝ η') 1 :=
  fun θ => ⟨L θ, by rw [mem_sphere_zero_iff_norm, L.norm_map]; exact norm_eq_of_mem_sphere θ⟩

lemma sphMap2_continuous (L : EuclideanSpace ℝ η ≃ₗᵢ[ℝ] EuclideanSpace ℝ η') :
    Continuous (sphMap2 L) :=
  (L.continuous.comp continuous_subtype_val).subtype_mk _

noncomputable def sphEquiv2 (L : EuclideanSpace ℝ η ≃ₗᵢ[ℝ] EuclideanSpace ℝ η') :
    sphere (0 : EuclideanSpace ℝ η) 1 ≃ᵐ sphere (0 : EuclideanSpace ℝ η') 1 where
  toFun := sphMap2 L
  invFun := sphMap2 L.symm
  left_inv θ := Subtype.ext (by simp [sphMap2])
  right_inv θ := Subtype.ext (by simp [sphMap2])
  measurable_toFun := (sphMap2_continuous L).measurable
  measurable_invFun := (sphMap2_continuous L.symm).measurable

lemma toSphere_preserving2 (L : EuclideanSpace ℝ η ≃ₗᵢ[ℝ] EuclideanSpace ℝ η') :
    MeasurePreserving (sphEquiv2 L) ((volume : Measure (EuclideanSpace ℝ η)).toSphere)
      ((volume : Measure (EuclideanSpace ℝ η')).toSphere) := by
  refine ⟨(sphEquiv2 L).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphEquiv2 L).measurable hs, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ ((sphEquiv2 L).measurable hs)]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ η) = Module.finrank ℝ (EuclideanSpace ℝ η') :=
    L.toLinearEquiv.finrank_eq
  rw [hdim]
  congr 1
  have himg : Subtype.val '' ((sphEquiv2 L) ⁻¹' s) = L.symm '' (Subtype.val '' s) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨(sphEquiv2 L θ : EuclideanSpace ℝ η'), ⟨_, hθ, rfl⟩, by simp [sphEquiv2, sphMap2]⟩
    · rintro ⟨y, ⟨θ, hθ, rfl⟩, rfl⟩
      refine ⟨sphMap2 L.symm θ, ?_, rfl⟩
      have : sphEquiv2 L (sphMap2 L.symm θ) = θ := Subtype.ext (by simp [sphEquiv2, sphMap2])
      rw [this]; exact hθ
  rw [himg]
  have hsm : Set.Ioo (0 : ℝ) 1 • (L.symm '' (Subtype.val '' s)) =
      L.symm '' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext z
    simp only [Set.mem_smul, Set.mem_image]
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨r • y, ⟨r, hr, y, hy, rfl⟩, by simp⟩
    · rintro ⟨w, ⟨r, hr, y, hy, rfl⟩, rfl⟩
      exact ⟨r, hr, L.symm y, ⟨y, hy, rfl⟩, by simp⟩
  rw [hsm]
  have hpre : ⇑L.symm '' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
      L.toHomeomorph.toMeasurableEquiv ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro hz
      exact ⟨L z, hz, by simp⟩
  rw [hpre]
  have hmp : MeasurePreserving L.toHomeomorph.toMeasurableEquiv volume volume := L.measurePreserving
  exact hmp.measure_preimage_equiv _

lemma integral_sphere2 (L : EuclideanSpace ℝ η ≃ₗᵢ[ℝ] EuclideanSpace ℝ η')
    (f : sphere (0 : EuclideanSpace ℝ η') 1 → ℂ) :
    ∫ θ, f (sphEquiv2 L θ) ∂(sphereMeasure η) = ∫ θ, f θ ∂(sphereMeasure η') := by
  have huniv : (volume : Measure (EuclideanSpace ℝ η)).toSphere Set.univ =
      (volume : Measure (EuclideanSpace ℝ η')).toSphere Set.univ := by
    rw [← (toSphere_preserving2 L).map_eq, Measure.map_apply (sphEquiv2 L).measurable
      MeasurableSet.univ, Set.preimage_univ]
  simp only [sphereMeasure]
  rw [integral_smul_measure, integral_smul_measure, (toSphere_preserving2 L).integral_comp' f, huniv]

lemma sphereAvg_transfer {n : Type*} (L : EuclideanSpace ℝ η ≃ₗᵢ[ℝ] EuclideanSpace ℝ η')
    (g : EuclideanSpace ℝ η' → Matrix n n ℂ) :
    sphereAvg (ι := η) (fun x => g (L x)) = sphereAvg (ι := η') g := by
  ext i j
  simp only [sphereAvg, Matrix.of_apply]
  exact integral_sphere2 L (fun θ' => g (θ' : EuclideanSpace ℝ η') i j)

end inv2

end P63
end s_Tr

section s_Comp1

open MeasureTheory Metric Matrix
open scoped ComplexOrder

namespace P63
open RenyiGapFreeGirth

section comp1

variable {n : Type*} [Fintype n] [DecidableEq n] {κ : Type*} [Fintype κ] [DecidableEq κ]

instance instDecOffDiag : DecidableEq (OffDiag κ) :=
  inferInstanceAs (DecidableEq {p : κ × κ // p.1 ≠ p.2})

omit [Fintype κ] in
lemma adOf_herm (x : EuclideanSpace ℝ (OffDiag κ)) : (adOf x).IsHermitian := by
  ext s t
  rw [conjTranspose_apply]
  by_cases h : s ≠ t
  · rw [adOf_apply_ne _ _ _ h, adOf_apply_ne _ _ _ (Ne.symm h)]
    apply Complex.ext <;> simp <;> ring
  · push Not at h; subst h; simp [adOf_apply_eq]

lemma testT_adOf_sum (W : κ → Matrix n n ℝ) (x : EuclideanSpace ℝ (OffDiag κ)) :
    testT W (adOf x) = ∑ p, ((x.ofLp p : ℝ) : ℂ) • testT W (adOf ((EuclideanSpace.basisFun (OffDiag κ) ℝ) p)) := by
  have hx : x = ∑ p, x.ofLp p • (EuclideanSpace.basisFun (OffDiag κ) ℝ) p := by
    have := (EuclideanSpace.basisFun (OffDiag κ) ℝ).sum_repr x
    simp only [EuclideanSpace.basisFun_repr] at this
    exact this.symm
  let φ : EuclideanSpace ℝ (OffDiag κ) →+ Matrix κ κ ℂ := AddMonoidHom.mk' adOf adOf_add
  let ψ : Matrix κ κ ℂ →+ Matrix n n ℂ := AddMonoidHom.mk' (testT W) (testT_add W)
  conv_lhs => rw [hx]
  have h1 : adOf (∑ p, x.ofLp p • (EuclideanSpace.basisFun (OffDiag κ) ℝ) p) =
      ∑ p, ((x.ofLp p : ℝ) : ℂ) • adOf ((EuclideanSpace.basisFun (OffDiag κ) ℝ) p) := by
    have := map_sum φ (fun p => x.ofLp p • (EuclideanSpace.basisFun (OffDiag κ) ℝ) p) Finset.univ
    simp only [φ, AddMonoidHom.mk'_apply] at this
    rw [this]
    exact Finset.sum_congr rfl fun p _ => adOf_smul _ _
  rw [h1]
  have := map_sum ψ (fun p => ((x.ofLp p : ℝ) : ℂ) • adOf ((EuclideanSpace.basisFun (OffDiag κ) ℝ) p)) Finset.univ
  simp only [ψ, AddMonoidHom.mk'_apply] at this
  rw [this]
  exact Finset.sum_congr rfl fun p _ => testT_smul _ _ _

lemma card_offDiag : Fintype.card (OffDiag κ) = Fintype.card κ * (Fintype.card κ - 1) := by
  classical
  have h1 : Fintype.card (OffDiag κ) = ((Finset.univ : Finset κ).offDiag).card := by
    have h0 : Fintype.card (OffDiag κ) = Fintype.card {p : κ × κ // p.1 ≠ p.2} :=
      Fintype.card_congr (Equiv.refl _)
    rw [h0, Fintype.card_subtype]
    congr 1
    ext p
    simp [Finset.mem_offDiag]
  rw [h1, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]

end comp1

/-- the numerical ratio `C_r / J_r` -/
lemma ratio_ineq (r : ℕ) :
    1000 * ((Kmain + 968) ^ r - Kmain ^ r) ≤ 968 * ((Kmain + 1000) ^ r - Kmain ^ r) := by
  have hK : (0 : ℝ) ≤ Kmain := by unfold Kmain; norm_num
  induction r with
  | zero => simp
  | succ r ih =>
    have hb : 0 ≤ (Kmain + 968) ^ r - Kmain ^ r :=
      sub_nonneg.mpr (pow_le_pow_left₀ hK (by linarith) r)
    have hKr : 0 ≤ Kmain ^ r := pow_nonneg hK r
    have e1 : (Kmain + 968) ^ (r + 1) - Kmain ^ (r + 1) =
        (Kmain + 968) * ((Kmain + 968) ^ r - Kmain ^ r) + 968 * Kmain ^ r := by ring
    have e2 : (Kmain + 1000) ^ (r + 1) - Kmain ^ (r + 1) =
        (Kmain + 1000) * ((Kmain + 1000) ^ r - Kmain ^ r) + 1000 * Kmain ^ r := by ring
    rw [e1, e2]
    nlinarith

lemma Jr_pos (r : ℕ) (hr : 1 ≤ r) : 0 < Jr r := by
  unfold Jr
  apply Real.sqrt_pos.mpr
  have hK : (0 : ℝ) ≤ Kmain := by unfold Kmain; norm_num
  have := pow_lt_pow_left₀ (show Kmain < Kmain + 968 by linarith) hK (by omega : r ≠ 0)
  linarith

lemma Cr_pos (r : ℕ) (hr : 1 ≤ r) : 0 < Cr r := by
  unfold Cr
  apply Real.sqrt_pos.mpr
  have hK : (0 : ℝ) ≤ Kmain := by unfold Kmain; norm_num
  have := pow_lt_pow_left₀ (show Kmain < Kmain + 1000 by linarith) hK (by omega : r ≠ 0)
  linarith

lemma h115a_main (r : ℕ) (hr : 1 ≤ r) :
    ((10 / 9 : ℝ) + (10 / 9 : ℝ)⁻¹) / 2 ≤ 127 * Cr r / (128 * Jr r) := by
  have hJ := Jr_pos r hr
  have hC := Cr_pos r hr
  have hK : (0 : ℝ) ≤ Kmain := by unfold Kmain; norm_num
  have hb : 0 ≤ (Kmain + 968) ^ r - Kmain ^ r := sub_nonneg.mpr (pow_le_pow_left₀ hK (by linarith) r)
  have ha : 0 ≤ (Kmain + 1000) ^ r - Kmain ^ r := sub_nonneg.mpr (pow_le_pow_left₀ hK (by linarith) r)
  have hJ2 : Jr r ^ 2 = (Kmain + 968) ^ r - Kmain ^ r := Real.sq_sqrt hb
  have hC2 : Cr r ^ 2 = (Kmain + 1000) ^ r - Kmain ^ r := Real.sq_sqrt ha
  have hrat := ratio_ineq r
  have hsq : (181 * 128 * Jr r) ^ 2 ≤ (180 * 127 * Cr r) ^ 2 := by
    rw [show (181 * 128 * Jr r) ^ 2 = 181 ^ 2 * 128 ^ 2 * (Jr r ^ 2) by ring,
      show (180 * 127 * Cr r) ^ 2 = 180 ^ 2 * 127 ^ 2 * (Cr r ^ 2) by ring, hJ2, hC2]
    nlinarith
  have hlin : 181 * 128 * Jr r ≤ 180 * 127 * Cr r :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  norm_num
  linarith

lemma h115b_main (m : ℕ) (hm : 64 ≤ m) : (4 : ℝ) ≤ (10 / 9 : ℝ) ^ (2 * m) := by
  calc (4 : ℝ) ≤ (10 / 9 : ℝ) ^ 128 := by norm_num
    _ ≤ (10 / 9 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)

end P63
end s_Comp1

section s_Comp2

open MeasureTheory Metric Matrix
open scoped ComplexOrder

namespace P63
open RenyiGapFreeGirth

lemma d_eq (r : ℕ) : Fintype.card (OffDiag (Br 2048 8 r)) = dpar r := by
  rw [card_offDiag, G21.card_Br]; rfl

/-- Lemma 6.1 at the parameters of Proposition 6.3 -/
lemma R2_bound (p0 : ℝ) (hp0 : 0 < p0) (r : ℕ) (hr : 1 ≤ r) :
    (R2 p0 r).PosSemidef ∧ ∀ x : EuclideanSpace ℝ (OffDiag (Br 2048 8 r)), ‖x‖ = 1 →
      LoewnerLE (-((Cr r : ℂ) • (1 + R2 p0 r))) (testT (Wpar p0 r) (adOf x)) ∧
      LoewnerLE (testT (Wpar p0 r) (adOf x)) ((Cr r : ℂ) • (1 + R2 p0 r)) := by
  obtain ⟨d, hdd⟩ : ∃ d, Fintype.card (OffDiag (Br 2048 8 r)) = d := ⟨_, rfl⟩
  let e : OffDiag (Br 2048 8 r) ≃ Fin d := (Fintype.equivFin _).trans (finCongr hdd)
  let L : EuclideanSpace ℝ (OffDiag (Br 2048 8 r)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let X : Fin d → Matrix (InMain (mPar p0 r) r) (InMain (mPar p0 r) r) ℂ :=
    fun a => testT (Wpar p0 r) (adOf ((EuclideanSpace.basisFun (OffDiag (Br 2048 8 r)) ℝ) (e.symm a)))
  have hX : ∀ a, (X a).IsHermitian := fun a => testT_herm _ (adOf_herm _)
  have hTx : ∀ x, ∑ a, (((L x).ofLp a : ℝ) : ℂ) • X a = testT (Wpar p0 r) (adOf x) := by
    intro x
    rw [testT_adOf_sum (Wpar p0 r) x]
    exact Fintype.sum_equiv e.symm _ _ (fun a => rfl)
  have hd : 3 ≤ d := by
    rw [← hdd, d_eq]
    unfold dpar
    have := G21.Dpar_ge r hr
    calc 3 ≤ 32768 * 1 := by norm_num
      _ ≤ Dpar r * (Dpar r - 1) := Nat.mul_le_mul this (by omega)
  have hm : 1 ≤ mPar p0 r := by have := G21.mPar_ge p0 r; omega
  have h61 := lemma_6_1 d hd X hX (mPar p0 r) hm (Jr r) (Cr r) (10 / 9) (Jr_pos r hr) (Cr_pos r hr)
    (by norm_num) (h115a_main r hr) (h115b_main (mPar p0 r) (G21.mPar_ge p0 r))
  dsimp only at h61
  have hR : (((2 ^ (4 * d + 3) * ((10 / 9 : ℝ) ^ (2 * mPar p0 r))⁻¹ : ℝ)) : ℂ) •
      sphereAvg (ι := Fin d) (fun y => (Polynomial.aeval (((Jr r : ℂ))⁻¹ •
        ∑ a, ((y.ofLp a : ℝ) : ℂ) • X a) (Polynomial.Chebyshev.T ℂ (mPar p0 r : ℤ))) ^ 2) =
        R2 p0 r := by
    have hα : (2 ^ (4 * d + 3) * ((10 / 9 : ℝ) ^ (2 * mPar p0 r))⁻¹ : ℝ) = alpha2 p0 r := by
      unfold alpha2
      rw [← hdd, d_eq, ← inv_pow, inv_div]
    rw [hα, R2]
    refine congrArg (fun M => ((alpha2 p0 r : ℝ) : ℂ) • M) ?_
    rw [← sphereAvg_transfer L (fun y : EuclideanSpace ℝ (Fin d) => (Polynomial.aeval (((Jr r : ℂ))⁻¹ •
        ∑ a, ((y.ofLp a : ℝ) : ℂ) • X a) (Polynomial.Chebyshev.T ℂ (mPar p0 r : ℤ))) ^ 2)]
    refine congrArg (sphereAvg (ι := OffDiag (Br 2048 8 r))) (funext fun x => ?_)
    simp only
    rw [hTx x]
  rw [hR] at h61
  obtain ⟨h1, h2⟩ := h61
  refine ⟨h1, fun x hx => ?_⟩
  have := h2 (L x) (by rw [L.norm_map]; exact hx)
  rw [hTx x] at this
  exact this

end P63
end s_Comp2

section s_Comp3

open MeasureTheory Metric Matrix
open scoped ComplexOrder

namespace P63
open RenyiGapFreeGirth

section loe

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma loe_trans {X Y Z : Matrix n n ℂ} (h1 : LoewnerLE X Y) (h2 : LoewnerLE Y Z) : LoewnerLE X Z := by
  unfold LoewnerLE at *
  have := h2.add h1
  rwa [sub_add_sub_cancel] at this

lemma loe_refl (X : Matrix n n ℂ) : LoewnerLE X X := by
  unfold LoewnerLE; rw [sub_self]; exact PosSemidef.zero

lemma loe_smul {X Y : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c) (h : LoewnerLE X Y) :
    LoewnerLE ((c : ℂ) • X) ((c : ℂ) • Y) := by
  unfold LoewnerLE at *
  rw [← smul_sub]
  exact h.smul (by exact_mod_cast hc)

lemma loe_neg {X Y : Matrix n n ℂ} (h : LoewnerLE X Y) : LoewnerLE (-Y) (-X) := by
  unfold LoewnerLE at *
  rwa [neg_sub_neg]

lemma loe_add_left {X Y : Matrix n n ℂ} (h : (Y - X).PosSemidef) : LoewnerLE (1 + X) (1 + Y) := by
  unfold LoewnerLE; rwa [add_sub_add_left_eq_sub]

lemma filt_conj_smul (R : Matrix n n ℂ) (c : ℂ) (M : Matrix n n ℂ) :
    filt R * (c • M) * filt R = c • (filt R * M * filt R) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

end loe

section compress

variable {n : Type*} [Fintype n] [DecidableEq n] {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma compress_T (W : κ → Matrix n n ℝ) {R R2 : Matrix n n ℂ} (hR : R.PosSemidef)
    (hRR2 : (R - R2).PosSemidef) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x : EuclideanSpace ℝ (OffDiag κ), ‖x‖ = 1 →
      LoewnerLE (-((C : ℂ) • (1 + R2))) (testT W (adOf x)) ∧
      LoewnerLE (testT W (adOf x)) ((C : ℂ) • (1 + R2)))
    (A : Matrix κ κ ℂ) (hA : InAD A) :
    opNorm (filt R * testT W A * filt R) ≤ C * hsNorm A := by
  set x := coordOf A with hxdef
  have hxA : adOf x = A := adOf_coordOf hA
  have hxn : ‖x‖ = hsNorm A := norm_coordOf hA
  have hherm : (filt R * testT W A * filt R).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, (filt_herm (R := R)).eq, (testT_herm W hA.1).eq,
      Matrix.mul_assoc]
  by_cases hx0 : x = 0
  · have hA0 : A = 0 := by
      rw [← hxA, hx0]
      have := adOf_smul (κ := κ) 0 0
      simpa using this
    rw [hA0, testT_zero, Matrix.mul_zero, Matrix.zero_mul]
    have h0 : opNorm (0 : Matrix n n ℂ) ≤ 0 :=
      opNorm_le_of_two_sided (isHermitian_zero) le_rfl
        (by simpa using loe_refl (0 : Matrix n n ℂ)) (by simpa using loe_refl (0 : Matrix n n ℂ))
    have : 0 ≤ C * hsNorm (0 : Matrix κ κ ℂ) := mul_nonneg hC (by unfold hsNorm; exact Real.sqrt_nonneg _)
    linarith
  · have hν : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set x' := ‖x‖⁻¹ • x with hx'
    have hx'n : ‖x'‖ = 1 := by
      rw [hx', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hν.ne']
    have hxx : x = ‖x‖ • x' := by rw [hx', smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
    have hT : testT W A = ((‖x‖ : ℝ) : ℂ) • testT W (adOf x') := by
      rw [← hxA, hxx, adOf_smul, testT_smul]
      congr 2
      rw [hx', smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
    obtain ⟨hlo, hhi⟩ := hbd x' hx'n
    have hup : LoewnerLE ((C : ℂ) • (1 + R2)) ((C : ℂ) • (1 + R)) := loe_smul hC (loe_add_left hRR2)
    have hhi' := loe_trans hhi hup
    have hlo' := loe_trans (loe_neg hup) hlo
    have hFNF : filt R * ((C : ℂ) • (1 + R)) * filt R = (C : ℂ) • 1 := by
      rw [filt_conj_smul, filt_N_filt hR]
    have hFNF' : filt R * (-((C : ℂ) • (1 + R))) * filt R = -((C : ℂ) • 1) := by
      rw [Matrix.mul_neg, Matrix.neg_mul, hFNF]
    have c1 := filt_conj_mono (R := R) hhi'
    have c2 := filt_conj_mono (R := R) hlo'
    rw [hFNF] at c1
    rw [hFNF'] at c2
    have e1 : filt R * testT W A * filt R = ((‖x‖ : ℝ) : ℂ) • (filt R * testT W (adOf x') * filt R) := by
      rw [hT, filt_conj_smul]
    have hb1 := loe_smul hν.le c1
    have hb2 := loe_smul hν.le c2
    rw [← e1, smul_smul, ← Complex.ofReal_mul] at hb1
    rw [← e1, smul_neg, smul_smul, ← Complex.ofReal_mul] at hb2
    have := opNorm_le_of_two_sided hherm (mul_nonneg hν.le hC) hb2 hb1
    rw [hxn] at this
    linarith [this, mul_comm (hsNorm A) C]

lemma compress_L (W : κ → Matrix n n ℝ) {R RI : Matrix n n ℂ} (hR : R.PosSemidef)
    (hRRI : (R - RI).PosSemidef) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ z : κ → ℂ, ∑ s, ‖z s‖ ^ 2 = 1 →
      LoewnerLE ((testL W z)ᴴ * testL W z) ((B : ℂ) • (1 + RI)))
    (z : κ → ℂ) :
    LoewnerLE (filt R * (testL W z)ᴴ * testL W z * filt R)
      (((B * ∑ s, ‖z s‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)) := by
  set S := ∑ s, ‖z s‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun s _ => sq_nonneg _
  by_cases hz : S = 0
  · have hz0 : z = 0 := by
      funext s
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg ‖z s‖)).mp hz.symm.symm s
        (Finset.mem_univ s)
      simpa using this
    rw [hz, hz0]
    have : testL W (0 : κ → ℂ) = 0 := by
      have := testL_smul W 0 0
      simpa using this
    rw [this]
    simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, mul_zero, Complex.ofReal_zero,
      zero_smul]
    exact loe_refl 0
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hz)
    set ν := Real.sqrt S with hν
    have hνpos : 0 < ν := Real.sqrt_pos.mpr hSpos
    set z' : κ → ℂ := ((ν⁻¹ : ℝ) : ℂ) • z with hz'
    have hz'n : ∑ s, ‖z' s‖ ^ 2 = 1 := by
      simp only [hz', Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_of_pos hνpos, mul_pow]
      rw [← Finset.mul_sum, ← hS, inv_pow, Real.sq_sqrt hS0, inv_mul_cancel₀ hz]
    have hzz : z = ((ν : ℝ) : ℂ) • z' := by
      rw [hz', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hνpos.ne', Complex.ofReal_one,
        one_smul]
    have hL : (testL W z)ᴴ * testL W z = ((ν ^ 2 : ℝ) : ℂ) • ((testL W z')ᴴ * testL W z') := by
      rw [hzz, testL_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    have h1 := hbd z' hz'n
    have hup : LoewnerLE ((B : ℂ) • (1 + RI)) ((B : ℂ) • (1 + R)) := loe_smul hB (loe_add_left hRRI)
    have h2 := loe_smul (sq_nonneg ν) (loe_trans h1 hup)
    rw [← hL] at h2
    have h3 := filt_conj_mono (R := R) h2
    rw [filt_conj_smul, filt_conj_smul, filt_N_filt hR, smul_smul, ← Complex.ofReal_mul] at h3
    rw [Matrix.mul_assoc (filt R) (testL W z)ᴴ (testL W z)]
    have : ν ^ 2 * B = B * S := by rw [hν, Real.sq_sqrt hS0]; ring
    rw [this] at h3
    exact h3

end compress

end P63
end s_Comp3

section s_Chan

open Matrix
open scoped ComplexOrder

namespace P63
open RenyiGapFreeGirth

section chan

variable {n : Type*} [Fintype n] [DecidableEq n] {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma tr_single (X Y : Matrix n n ℂ) (i j : n) :
    (X * Matrix.single i j (1 : ℂ) * Y).trace = (Y * X) j i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_single]
  simp

lemma chan_linear (W : κ → Matrix n n ℝ) (F : Matrix n n ℝ) : IsLinearMap ℂ (chanForm W F) := by
  constructor
  · intro X Y
    funext s t
    show chanForm W F (X + Y) s t = chanForm W F X s t + chanForm W F Y s t
    simp only [chanForm]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, trace_add, Matrix.mul_add, trace_add]
    split_ifs <;> ring
  · intro c X
    funext s t
    show chanForm W F (c • X) s t = c * chanForm W F X s t
    simp only [chanForm]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, Matrix.mul_smul, trace_smul,
      smul_eq_mul, smul_eq_mul]
    split_ifs <;> ring

lemma chan_tp (W : κ → Matrix n n ℝ) (F : Matrix n n ℝ)
    (hW : ∀ s, (toC (W s))ᴴ * toC (W s) = 1) (hκ : Fintype.card κ ≠ 0) (X : Matrix n n ℂ) :
    (chanForm W F X).trace = X.trace := by
  have e0 : (chanForm W F X).trace = ∑ s, chanForm W F X s s := rfl
  have h1 : ∀ s, (toC (W s) * toC F * X * toC F * (toC (W s))ᴴ).trace = (toC F * toC F * X).trace := by
    intro s
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW s,
      Matrix.one_mul, trace_mul_comm, ← Matrix.mul_assoc]
  rw [e0]
  simp only [chanForm, if_true, Finset.sum_add_distrib]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hD : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hD, one_mul, one_mul, Matrix.sub_mul,
    Matrix.one_mul, trace_sub]
  ring

lemma chan_choi_psd (W : κ → Matrix n n ℝ) (F : Matrix n n ℝ) (hG : (toC F).IsHermitian)
    (H : Matrix n n ℂ) (hH : Hᴴ * H = 1 - toC F * toC F) :
    (choi (chanForm W F)).PosSemidef := by
  set G := toC F with hGdef
  let M : Matrix n (κ × n) ℂ := fun k a => star ((toC (W a.1) * G) k a.2)
  let K : Matrix (κ × n) (κ × n) ℂ := fun c a => if c.1 = a.1 then star (H c.2 a.2) else 0
  have hD : (0 : ℂ) ≤ ((Fintype.card κ : ℂ))⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  have hK : ∀ (s t : κ) (i j : n) (s' : κ) (k : n),
      star (K (s', k) (s, i)) * K (s', k) (t, j) =
        if s' = s ∧ s' = t then H k i * star (H k j) else 0 := by
    intro s t i j s' k
    simp only [K]
    by_cases h1 : s' = s
    · by_cases h2 : s' = t
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, star_star]
      · rw [if_neg h2, if_neg (show ¬(s' = s ∧ s' = t) from fun h => h2 h.2)]; ring
    · rw [if_neg h1, if_neg (show ¬(s' = s ∧ s' = t) from fun h => h1 h.1)]; simp
  have key : choi (chanForm W F) = ((Fintype.card κ : ℂ))⁻¹ • (Mᴴ * M + Kᴴ * K) := by
    ext ⟨s, i⟩ ⟨t, j⟩
    simp only [choi, chanForm]
    rw [show toC (W s) * G * Matrix.single i j (1 : ℂ) * G * (toC (W t))ᴴ =
      (toC (W s) * G) * Matrix.single i j (1 : ℂ) * (G * (toC (W t))ᴴ) by
        simp only [Matrix.mul_assoc], tr_single, trace_mul_single]
    rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add]
    congr 1
    · congr 1
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e : (G * (toC (W t))ᴴ) j k = star ((toC (W t) * G) k j) := by
        rw [← conjTranspose_apply, conjTranspose_mul, hG.eq]
      rw [e, conjTranspose_apply]
      simp only [M, star_star]
      ring
    · rw [← hH, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [conjTranspose_apply, MulOpposite.op_one, one_smul]
      simp_rw [hK s t i j]
      by_cases hst : s = t
      · subst hst
        rw [if_pos rfl, Finset.sum_eq_single s]
        · simp only [and_self, if_true]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        · intro s' _ hs'
          exact Finset.sum_eq_zero fun k _ => by rw [if_neg (fun h => hs' h.1)]
        · intro h; exact absurd (Finset.mem_univ s) h
      · rw [if_neg hst]
        symm
        rw [mul_eq_zero]
        right
        refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun k _ => ?_
        rw [if_neg (fun h => hst (h.1.symm.trans h.2))]
  rw [key]
  exact ((posSemidef_conjTranspose_mul_self M).add (posSemidef_conjTranspose_mul_self K)).smul hD

lemma RA.neg {z : ℂ} (hz : RA z) : RA (-z) := ⟨neg_mem hz.1, by simp [hz.2]⟩

lemma RA_star {z : ℂ} (hz : RA z) : RA (star z) := by
  have : star z = z := Complex.conj_eq_iff_im.mpr hz.2
  rw [this]; exact hz

lemma RA_conjT {M : Matrix n n ℂ} (h : ∀ i j, RA (M i j)) : ∀ i j, RA (Mᴴ i j) := fun i j => by
  rw [conjTranspose_apply]; exact RA_star (h j i)

lemma RA_sub_mat {M N : Matrix n n ℂ} (hM : ∀ i j, RA (M i j)) (hN : ∀ i j, RA (N i j)) :
    ∀ i j, RA ((M - N) i j) := fun i j => by
  rw [Matrix.sub_apply, sub_eq_add_neg]; exact (hM i j).add (hN i j).neg

lemma RA_one_mat : ∀ i j : n, RA ((1 : Matrix n n ℂ) i j) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  · exact RA.one
  · exact RA.zero

lemma RA_single (a b : n) : ∀ i j : n, RA ((Matrix.single a b (1 : ℂ)) i j) := fun i j => by
  rw [Matrix.single_apply]; split_ifs
  · exact RA.one
  · exact RA.zero

lemma RA_trace {M : Matrix n n ℂ} (h : ∀ i j, RA (M i j)) : RA M.trace :=
  RA.sum _ _ fun i _ => h i i

lemma RA_natinv (D : ℕ) : RA ((D : ℂ))⁻¹ :=
  ⟨inv_mem (natCast_mem_KA D), by rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]⟩

lemma choi_RA (W : κ → Matrix n n ℝ) (F : Matrix n n ℝ) (hW : ∀ s i j, RA (toC (W s) i j))
    (hF : ∀ i j, RA (toC F i j)) : HasRealAlgEntries (chanForm W F) := by
  intro a b
  apply RA.isRealAlg
  simp only [choi, chanForm]
  refine RA.add (RA.mul (RA_natinv _) (RA_trace ?_)) ?_
  · exact RA_mul_mat (RA_mul_mat (RA_mul_mat (RA_mul_mat (hW _) hF) (RA_single _ _)) hF)
      (RA_conjT (hW _))
  · split_ifs
    · exact RA.mul (RA_natinv _) (RA_trace (RA_mul_mat (RA_sub_mat RA_one_mat (RA_mul_mat hF hF))
        (RA_single _ _)))
    · exact RA.zero

end chan

end P63
end s_Chan

open Matrix
open scoped ComplexOrder
open RenyiGapFreeGirth P63

theorem solution (p0 : ℝ) (hp0 : 0 < p0) (r : ℕ) (hr : 1 ≤ r) :
    (∀ i j, (Rmain p0 r i j).im = 0) ∧ (Rmain p0 r).IsHermitian ∧ (Rmain p0 r).PosSemidef ∧
    (∀ i j, IsRealAlg (Fmain p0 r i j)) ∧ (Fmain p0 r)ᵀ = Fmain p0 r ∧
    (Fmain p0 r).PosDef ∧ (1 - Fmain p0 r).PosSemidef ∧
    Compress (Wpar p0 r) ((Fmain p0 r).map Complex.re) (Cr r) (Brr r) ∧
    IsChannel (PhiMain p0 r) ∧ HasRealAlgEntries (PhiMain p0 r) := by
  -- the branch matrices are permutation matrices (Proposition 5.1)
  have hm64 : 64 ≤ mPar p0 r := G21.mPar_ge p0 r
  have h51 := proposition_5_1 (3 * mPar p0 r) (by omega)
  have h2 : ∀ v : Vfib (3 * mPar p0 r), ∀ c : Fin 256, ∃! w : Vfib (3 * mPar p0 r),
      (fibreGraph (3 * mPar p0 r)).Adj v w ∧ colour cK v.1 w.1 = cK c := fun v => (h51.2.1 v).2
  have hU : ∀ j, G21.IsPermMat (encU (mPar p0 r) j) := G21.encU_isPerm (mPar p0 r) h2
  have hWperm : ∀ s, G21.IsPermMat (Wpar p0 r s) :=
    fun s => G21.legRep_isPerm (encU (mPar p0 r)) hU (gs s)
  have hWent : ∀ s i j, RA (toC (Wpar p0 r s) i j) := by
    intro s i j
    obtain ⟨σ, hσ⟩ := hWperm s
    simp only [toC, Matrix.map_apply, hσ, G21.permMatrix_apply']
    split_ifs
    · simpa using RA.one
    · simpa using RA.zero
  have hWKA : ∀ s i j, toC (Wpar p0 r s) i j ∈ KA := fun s i j => (hWent s i j).1
  have hWorth : ∀ s, (toC (Wpar p0 r s))ᴴ * toC (Wpar p0 r s) = 1 := by
    intro s
    have h : (Wpar p0 r s)ᵀ * Wpar p0 r s = 1 := by
      have := (hWperm s).orth
      rwa [Matrix.mem_orthogonalGroup_iff'] at this
    have e1 : (toC (Wpar p0 r s))ᴴ = toC ((Wpar p0 r s)ᵀ) := by
      ext i j; simp [toC, conjTranspose_apply]
    rw [e1]
    have e2 : toC ((Wpar p0 r s)ᵀ) * toC (Wpar p0 r s) = toC ((Wpar p0 r s)ᵀ * Wpar p0 r s) := by
      simp only [toC]
      exact (Matrix.map_mul (f := Complex.ofRealHom)).symm
    rw [e2, h]
    ext i j; simp [toC, Matrix.one_apply]; split_ifs <;> simp
  have hκ : Fintype.card (Br 2048 8 r) ≠ 0 := by rw [G21.card_Br]; positivity
  -- the penalty
  obtain ⟨hR2psd, hR2bd⟩ := R2_bound p0 hp0 r hr
  obtain ⟨hRIpsd, hRIbd⟩ := lemma_6_2 p0 hp0 r hr
  have hRpsd : (Rmain p0 r).PosSemidef := hR2psd.add hRIpsd
  have hRR2 : (Rmain p0 r - R2 p0 r).PosSemidef := by
    rw [Rmain, add_sub_cancel_left]; exact hRIpsd
  have hRRI : (Rmain p0 r - RInf p0 r).PosSemidef := by
    rw [Rmain, add_sub_cancel_right]; exact hR2psd
  -- realness of the penalty
  have h32 : ((32 : ℂ) ^ r) = (((32 : ℝ) ^ r : ℝ) : ℂ) := by push_cast; rfl
  have hRim : ∀ i j, (Rmain p0 r i j).im = 0 := by
    intro i j
    rw [Rmain, Matrix.add_apply, Complex.add_im]
    have a := R2_real_gen (Wpar p0 r) (Jr r) (alpha2 p0 r) (mPar p0 r) i j
    have b := RInf_real_gen (Wpar p0 r) ((32 : ℝ) ^ r) (alphaInf p0 r) (mPar p0 r) i j
    rw [← h32] at b
    rw [R2, RInf, a, b, add_zero]
  -- algebraicity of the penalty
  haveI : Fact (1 ≤ Fintype.card (OffDiag (Br 2048 8 r))) := ⟨by
    rw [d_eq]; unfold dpar; have := G21.Dpar_ge r hr
    calc 1 ≤ 32768 * 1 := by norm_num
      _ ≤ Dpar r * (Dpar r - 1) := Nat.mul_le_mul this (by omega)⟩
  haveI : Fact (1 ≤ Fintype.card (Br 2048 8 r × Fin 2)) := ⟨by
    rw [Fintype.card_prod, G21.card_Br, Fintype.card_fin]
    have := Nat.one_le_two_pow (n := 15 * r); omega⟩
  have hne1 : Nonempty (OffDiag (Br 2048 8 r)) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le zero_lt_one Fact.out)
  have hne2 : Nonempty (Br 2048 8 r × Fin 2) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le zero_lt_one Fact.out)
  have hJ : ((Jr r : ℂ))⁻¹ ∈ KA := by
    have e : Jr r = Real.sqrt ((33736 ^ r - 32768 ^ r : ℕ) : ℝ) := by
      unfold Jr Kmain
      congr 1
      rw [Nat.cast_sub (Nat.pow_le_pow_left (by norm_num) r)]
      push_cast; norm_num
    rw [e]; exact sqrt_nat_inv_mem _
  have hα2 : ((alpha2 p0 r : ℝ) : ℂ) ∈ KA := by
    have : ((alpha2 p0 r : ℝ) : ℂ) = (((2 : ℚ) ^ (4 * dpar r + 3) * (9 / 10) ^ (2 * mPar p0 r) : ℚ) : ℂ) := by
      unfold alpha2; push_cast; ring
    rw [this]; exact ratCast_mem_KA _
  have hαI : ((alphaInf p0 r : ℝ) : ℂ) ∈ KA := by
    have : ((alphaInf p0 r : ℝ) : ℂ) =
        (((2 : ℚ) ^ (6 * (Dpar r - 1)) * (2048 / 2079) ^ mPar p0 r : ℚ) : ℂ) := by
      unfold alphaInf; push_cast; ring
    rw [this]; exact ratCast_mem_KA _
  have h32KA : ((32 : ℂ) ^ r)⁻¹ ∈ KA := inv_mem (by simpa using natCast_mem_KA (32 ^ r))
  have hRKA : ∀ i j, Rmain p0 r i j ∈ KA := by
    intro i j
    rw [Rmain, Matrix.add_apply, R2, RInf, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul]
    refine add_mem (mul_mem hα2 ?_) (mul_mem hαI ?_)
    · exact MAF.sphereAvg_mem hne1 ((((MAF_testT (Wpar p0 r) hWKA).smul hJ).aeval _
        (cheb_coeff_mem (mPar p0 r))).pow 2) i j
    · exact MAF.sphereAvg_mem hne2 ((((MAF_testLH (Wpar p0 r) hWKA).mul
        (MAF_testL (Wpar p0 r) hWKA)).smul h32KA).pow (mPar p0 r)) i j
  have hRRA : ∀ i j, RA (Rmain p0 r i j) := fun i j => ⟨hRKA i j, hRim i j⟩
  -- the filter
  have hN : (1 + Rmain p0 r).IsHermitian := N_herm hRpsd
  have hNRA : ∀ i j, RA ((1 + Rmain p0 r) i j) := fun i j => by
    rw [Matrix.add_apply]; exact (RA_one_mat i j).add (hRRA i j)
  have hFRA : ∀ i j, RA (Fmain p0 r i j) := by
    refine cfc_RA hN hNRA (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) fun k => ?_
    have hal := eig_alg hN (fun i j => (hNRA i j).1) k
    have h1 := eig_ge_one hRpsd hN k
    have hx0 : 0 ≤ hN.eigenvalues k := by linarith
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    have : (hN.eigenvalues k ^ (-(1 / 2 : ℝ))) ^ 2 = (hN.eigenvalues k)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num; exact Real.rpow_neg_one _
    rw [this]
    exact hal.inv
  have hFfilt : Fmain p0 r = filt (Rmain p0 r) := rfl
  have hFr : toC ((Fmain p0 r).map Complex.re) = Fmain p0 r :=
    G21.toC_eq_of_im (fun i j => (hFRA i j).2)
  refine ⟨hRim, hRpsd.1, hRpsd, fun i j => (hFRA i j).isRealAlg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.transpose_apply]
    have h := congrFun (congrFun (filt_herm (R := Rmain p0 r)).eq i) j
    rw [conjTranspose_apply, ← hFfilt] at h
    rw [← h]
    exact (Complex.conj_eq_iff_im.mpr (hFRA j i).2).symm
  · exact filt_pd hRpsd
  · exact one_sub_filt_psd hRpsd
  · refine ⟨fun A hA => ?_, fun z => ?_⟩
    · rw [hFr]
      exact compress_T (Wpar p0 r) hRpsd hRR2 (Cr_pos r hr).le hR2bd A hA
    · rw [hFr]
      have hB : 0 ≤ Brr r := by
        unfold Brr; have : (1 : ℝ) ≤ 34 ^ r := one_le_pow₀ (by norm_num); linarith
      exact compress_L (Wpar p0 r) hRpsd hRRI hB hRIbd z
  · refine ⟨chan_linear _ _, ?_, chan_tp _ _ hWorth hκ⟩
    obtain ⟨H, hH⟩ := filt_sqrt hRpsd
    refine chan_choi_psd (Wpar p0 r) ((Fmain p0 r).map Complex.re) ?_ H ?_
    · rw [hFr]; exact filt_herm
    · rw [hFr]; exact hH
  · exact choi_RA (Wpar p0 r) ((Fmain p0 r).map Complex.re) hWent (by rw [hFr]; exact hFRA)
