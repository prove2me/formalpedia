-- Prove2me | solution 1 for RenyiGapFreeGirth.proposition_5_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:33:35.187433+00:00
-- url     : https://prove2.me/submissions/6251b84c-9844-4255-b15d-3e489fa02816
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_aa.hex_b2.Def_RenyiGapFreeGirth_Realization
import Theorems.hex_ec.hex_d4.Thm_RenyiGapFreeGirth_proposition_5_1
import Theorems.hex_3a.hex_14.Thm_RenyiGapFreeGirth_lemma_5_2
import Theorems.hex_a8.hex_f1.Thm_RenyiGapFreeGirth_lemma_5_3

section sec_Glue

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
end sec_Glue

section sec_Moments

open Matrix

namespace P54
open RenyiGapFreeGirth

section gen

variable {k γ r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma toC_mul (A B : Matrix ι ι ℝ) : toC (A * B) = toC A * toC B := by
  have h : ∀ M : Matrix ι ι ℝ, toC M = M.map (Complex.ofRealHom : ℝ →+* ℂ) := fun _ => rfl
  rw [h, h, h, Matrix.map_mul]

lemma toC_one : toC (1 : Matrix ι ι ℝ) = 1 := by
  have h : toC (1 : Matrix ι ι ℝ) = (1 : Matrix ι ι ℝ).map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
  rw [h, Matrix.map_one _ (map_zero _) (map_one _)]

lemma toC_transpose (A : Matrix ι ι ℝ) : toC Aᵀ = (toC A)ᴴ := by
  ext i j; simp [toC, conjTranspose_apply]

/-- the complexified representation -/
noncomputable def phiC (π : G k γ r →* Matrix.orthogonalGroup ι ℝ) :
    G k γ r →* Matrix ι ι ℂ where
  toFun x := toC (π x : Matrix ι ι ℝ)
  map_one' := by rw [map_one]; exact toC_one
  map_mul' x y := by rw [map_mul, Submonoid.coe_mul, toC_mul]

lemma phiC_inv (π : G k γ r →* Matrix.orthogonalGroup ι ℝ) (x : G k γ r) :
    phiC π x⁻¹ = (phiC π x)ᴴ := by
  simp only [phiC, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_inv, ← toC_transpose]
  congr 1

/-- the algebra homomorphism `ℂ[G] → Mₙ(ℂ)` -/
noncomputable def Phi (π : G k γ r →* Matrix.orthogonalGroup ι ℝ) :
    MonoidAlgebra ℂ (G k γ r) →ₐ[ℂ] Matrix ι ι ℂ :=
  MonoidAlgebra.lift ℂ (Matrix ι ι ℂ) (G k γ r) (phiC π)

lemma Phi_single (π : G k γ r →* Matrix.orthogonalGroup ι ℝ) (g : G k γ r) (a : ℂ) :
    Phi π (MonoidAlgebra.single g a) = a • phiC π g := by
  simp [Phi, MonoidAlgebra.lift_single]

lemma Phi_freeT (π : G k γ r →* Matrix.orthogonalGroup ι ℝ) (A : Matrix (Br k γ r) (Br k γ r) ℂ) :
    Phi π (freeT A) = testT (brOf π) A := by
  simp only [freeT, testT, map_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rw [Phi_single, map_mul, phiC_inv]
    rfl
  · simp

lemma Phi_freeL (π : G k γ r →* Matrix.orthogonalGroup ι ℝ) (z : Br k γ r → ℂ) :
    Phi π (freeL z) = testL (brOf π) z := by
  simp only [freeL, testL, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Phi_single]
  rfl

lemma Phi_freeLstar (π : G k γ r →* Matrix.orthogonalGroup ι ℝ) (z : Br k γ r → ℂ) :
    Phi π (freeLstar z) = (testL (brOf π) z)ᴴ := by
  simp only [freeLstar, testL, map_sum, conjTranspose_sum, conjTranspose_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Phi_single, phiC_inv]
  rfl

/-- normalized trace of `Φ(y)` -/
lemma ntr_Phi (π : G k γ r →* Matrix.orthogonalGroup ι ℝ) (y : MonoidAlgebra ℂ (G k γ r)) :
    ntr (Phi π y) = y.coeff.sum fun g a => a * ntr (phiC π g) := by
  rw [Phi, MonoidAlgebra.lift_apply]
  simp only [ntr, Finsupp.sum, trace_sum, trace_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => by ring

/-- support bound: all leg norms at most `n` -/
def SuppLe (n : ℕ) (y : MonoidAlgebra ℂ (G k γ r)) : Prop :=
  ∀ g ∈ y.coeff.support, ∀ l, (g l).norm ≤ n

lemma SuppLe.mono {n n' : ℕ} {y : MonoidAlgebra ℂ (G k γ r)} (h : SuppLe n y) (hn : n ≤ n') :
    SuppLe n' y := fun g hg l => (h g hg l).trans hn

lemma SuppLe.mul {n n' : ℕ} {y y' : MonoidAlgebra ℂ (G k γ r)} (h : SuppLe n y) (h' : SuppLe n' y') :
    SuppLe (n + n') (y * y') := by
  classical
  intro g hg l
  have := MonoidAlgebra.support_coeff_mul_subset y y' hg
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp this
  calc ((a * b) l).norm = (a l * b l).norm := rfl
    _ ≤ (a l).norm + (b l).norm := FreeGroup.norm_mul_le _ _
    _ ≤ n + n' := Nat.add_le_add (h a ha l) (h' b hb l)

lemma SuppLe.one : SuppLe 0 (1 : MonoidAlgebra ℂ (G k γ r)) := by
  intro g hg l
  have := MonoidAlgebra.support_coeff_one_subset hg
  rw [Finset.mem_one] at this
  subst this
  simp

lemma SuppLe.pow {n : ℕ} {y : MonoidAlgebra ℂ (G k γ r)} (h : SuppLe n y) (j : ℕ) :
    SuppLe (j * n) (y ^ j) := by
  induction j with
  | zero => simpa using SuppLe.one
  | succ j ih =>
    rw [pow_succ, show (j + 1) * n = j * n + n by ring]
    exact ih.mul h

lemma SuppLe.add {n : ℕ} {y y' : MonoidAlgebra ℂ (G k γ r)} (h : SuppLe n y) (h' : SuppLe n y') :
    SuppLe n (y + y') := by
  classical
  intro g hg l
  rw [MonoidAlgebra.coeff_add] at hg
  rcases Finset.mem_union.mp (Finsupp.support_add hg) with hg | hg
  · exact h g hg l
  · exact h' g hg l

lemma SuppLe.sum {n : ℕ} {β : Type*} (s : Finset β) (f : β → MonoidAlgebra ℂ (G k γ r))
    (h : ∀ b ∈ s, SuppLe n (f b)) : SuppLe n (∑ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro g hg; simp at hg
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma SuppLe.single {n : ℕ} (g : G k γ r) (a : ℂ) (hg : ∀ l, (g l).norm ≤ n) :
    SuppLe n (MonoidAlgebra.single g a) := by
  intro g' hg' l
  rw [MonoidAlgebra.coeff_single] at hg'
  have := Finsupp.support_single_subset hg'
  rw [Finset.mem_singleton] at this
  subst this
  exact hg l

lemma SuppLe.zero {n : ℕ} : SuppLe n (0 : MonoidAlgebra ℂ (G k γ r)) := by
  intro g hg; simp at hg

lemma gs_norm (s : Br k γ r) (l : Leg γ r) : (gs s l).norm ≤ 1 := by
  simp only [gs]
  split_ifs
  · simp only [letterElt]
    split_ifs <;> simp [FreeGroup.norm_inv_eq, FreeGroup.norm_of]
  · simp

lemma gs_inv_norm (s : Br k γ r) (l : Leg γ r) : ((gs s)⁻¹ l).norm ≤ 1 := by
  rw [Pi.inv_apply, FreeGroup.norm_inv_eq]; exact gs_norm s l

lemma SuppLe_freeT (A : Matrix (Br k γ r) (Br k γ r) ℂ) : SuppLe 2 (freeT A) := by
  unfold freeT
  refine SuppLe.sum _ _ fun s _ => SuppLe.sum _ _ fun t _ => ?_
  split_ifs
  · refine SuppLe.single _ _ fun l => ?_
    calc (((gs s)⁻¹ * gs t) l).norm = ((gs s)⁻¹ l * gs t l).norm := rfl
      _ ≤ ((gs s)⁻¹ l).norm + (gs t l).norm := FreeGroup.norm_mul_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (gs_inv_norm s l) (gs_norm t l)
  · exact SuppLe.zero

lemma SuppLe_freeL (z : Br k γ r → ℂ) : SuppLe 1 (freeL z) := by
  unfold freeL
  exact SuppLe.sum _ _ fun s _ => SuppLe.single _ _ fun l => gs_norm s l

lemma SuppLe_freeLstar (z : Br k γ r → ℂ) : SuppLe 1 (freeLstar z) := by
  unfold freeLstar
  exact SuppLe.sum _ _ fun s _ => SuppLe.single _ _ fun l => gs_inv_norm s l

/-- exact transfer of moments -/
lemma ntr_Phi_eq_tauG (π : G k γ r →* Matrix.orthogonalGroup ι ℝ) (N : ℕ)
    (H : ∀ x : G k γ r, (∀ l, (x l).norm ≤ N) →
      ntr (π x : Matrix ι ι ℝ) = if x = 1 then 1 else 0)
    (y : MonoidAlgebra ℂ (G k γ r)) (hy : SuppLe N y) :
    ntr (Phi π y) = tauG y := by
  classical
  rw [ntr_Phi]
  have hterm : ∀ g ∈ y.coeff.support, y.coeff g * ntr (phiC π g) =
      if g = 1 then y.coeff g else 0 := by
    intro g hg
    have hH := H g (hy g hg)
    have : ntr (phiC π g) = ((ntr (π g : Matrix ι ι ℝ) : ℝ) : ℂ) := by
      simp [phiC, ntr, toC, Matrix.trace, Matrix.map_apply]
    rw [this, hH]
    split_ifs <;> simp
  rw [Finsupp.sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  unfold tauG
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

end gen

end P54

namespace P54
open RenyiGapFreeGirth

lemma norm_map_le {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) (w : FreeGroup α) :
    (FreeGroup.map f w).norm ≤ w.norm := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [FreeGroup.map.mk]
  refine FreeGroup.norm_mk_le.trans ?_
  rw [List.length_map]
  rfl

section legs

variable {k γ r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

lemma ntr_legRep (U : Fin k → Matrix V V ℝ) (x : G k γ r) :
    ntr (legRep U x) = ∏ l, ntr (wordEval U (x l)) := by
  simp only [ntr, Matrix.trace, Matrix.diag, legRep]
  rw [Finset.prod_mul_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ]
  congr 1
  rw [Fintype.card_fun, Finset.prod_const, Finset.card_univ]
  push_cast
  rw [inv_pow]

lemma H_of_legs (U : Fin k → Matrix V V ℝ) (N : ℕ)
    (h : ∀ w : FreeGroup (Fin k), w.norm ≤ N → ntr (wordEval U w) = if w = 1 then 1 else 0)
    (x : G k γ r) (hx : ∀ l, (x l).norm ≤ N) :
    ntr (legRep U x) = if x = 1 then 1 else 0 := by
  classical
  rw [ntr_legRep]
  simp only [fun l => h (x l) (hx l)]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => funext h, fun h l => congrFun h l⟩

end legs

end P54
end sec_Moments

section sec_Enc

open Matrix

namespace P54
open RenyiGapFreeGirth G21

/-- the index of an encoded generator -/
def encIdx (jj : Fin 2048) : Fin 64 × Fin 32 := finProdFinEquiv.symm (Fin.cast (by norm_num) jj)

/-- the raw letters used by the encoding -/
def ιraw : Fin 64 ⊕ Fin 32 → Fin 128 :=
  Sum.elim (fun i => Fin.castLE (by norm_num) i) (fun j => ⟨64 + j.val, by omega⟩)

lemma ιraw_inj : Function.Injective ιraw := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;> simp [ιraw, Fin.ext_iff] at h ⊢ <;> omega

lemma encIdx_inj : Function.Injective encIdx := by
  intro a b h
  simp only [encIdx] at h
  have := finProdFinEquiv.symm.injective h
  exact Fin.cast_injective _ this

/-- the encoding homomorphism `F₂₀₄₈ → F₁₂₈` -/
noncomputable def encHom : FreeGroup (Fin 2048) →* FreeGroup (Fin 128) :=
  (FreeGroup.map ιraw).comp (cEnc.comp (FreeGroup.map encIdx))

lemma encHom_inj (h : Function.Injective cEnc) : Function.Injective encHom := by
  unfold encHom
  exact (FreeGroup.map_injective ιraw_inj).comp (h.comp (FreeGroup.map_injective encIdx_inj))

lemma encHom_norm (h : ∀ w, (cEnc w).norm ≤ 3 * w.norm) (w : FreeGroup (Fin 2048)) :
    (encHom w).norm ≤ 3 * w.norm := by
  unfold encHom
  simp only [MonoidHom.coe_comp, Function.comp_apply]
  calc (FreeGroup.map ιraw (cEnc (FreeGroup.map encIdx w))).norm
      ≤ (cEnc (FreeGroup.map encIdx w)).norm := norm_map_le _ _
    _ ≤ 3 * (FreeGroup.map encIdx w).norm := h _
    _ ≤ 3 * w.norm := Nat.mul_le_mul_left _ (norm_map_le _ _)

lemma wordEval_encU (m : ℕ) (hP : ∀ i, IsPermMat (rawPerm (3 * m) i))
    (hU : ∀ j, IsPermMat (encU m j)) (w : FreeGroup (Fin 2048)) :
    wordEval (encU m) w = wordEval (rawPerm (3 * m)) (encHom w) := by
  rw [wordEval_eq_lift (encU m) hU, wordEval_eq_lift (rawPerm (3 * m)) hP]
  congr 1
  show (FreeGroup.lift fun i => unitOf (encU m i) (hU i)) w =
    ((FreeGroup.lift fun i => unitOf (rawPerm (3 * m) i) (hP i)).comp encHom) w
  congr 1
  refine FreeGroup.ext_hom _ _ fun jj => ?_
  apply Units.ext
  simp only [FreeGroup.lift_apply_of, MonoidHom.coe_comp, Function.comp_apply, encHom,
    FreeGroup.map.of, cEnc, map_mul, map_inv, Units.val_mul, Matrix.coe_units_inv]
  simp only [unitOf, ιraw, Sum.elim_inl, Sum.elim_inr, encU, encIdx]

end P54
end sec_Enc

open Matrix
open scoped ComplexOrder
open RenyiGapFreeGirth

namespace P54
open G21

/-- the moment identities for any orthogonal representation with regular traces up to `4m` -/
lemma moments_generic {k γ r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : G k γ r →* Matrix.orthogonalGroup ι ℝ) (m : ℕ) (hm : 1 ≤ m)
    (H : ∀ x : G k γ r, (∀ l, (x l).norm ≤ 4 * m) →
      ntr (π x : Matrix ι ι ℝ) = if x = 1 then 1 else 0) :
    FourLetter (fun x => (π x : Matrix ι ι ℝ)) ∧
    (∀ A : Matrix (Br k γ r) (Br k γ r) ℂ, InAD A → ∀ j ≤ 2 * m,
        ntr (testT (brOf π) A ^ j) = tauG (freeT A ^ j)) ∧
    (∀ z : Br k γ r → ℂ,
        ntr (((testL (brOf π) z)ᴴ * testL (brOf π) z) ^ m) = tauG ((freeLstar z * freeL z) ^ m)) := by
  refine ⟨fun x hx => H x fun l => (hx l).trans (by omega), fun A _ j hj => ?_, fun z => ?_⟩
  · rw [← Phi_freeT, ← map_pow]
    exact ntr_Phi_eq_tauG π (4 * m) H _ (((SuppLe_freeT A).pow j).mono (by omega))
  · rw [← Phi_freeLstar π z, ← Phi_freeL π z, ← map_mul, ← map_pow]
    exact ntr_Phi_eq_tauG π (4 * m) H _
      ((((SuppLe_freeLstar z).mul (SuppLe_freeL z)).pow m).mono (by omega))

lemma wordEval_comp {α β V : Type*} [DecidableEq α] [DecidableEq β] [Fintype V] [DecidableEq V]
    (P : β → Matrix V V ℝ) (hP : ∀ i, IsPermMat (P i)) (f : α → β) (w : FreeGroup α) :
    wordEval (fun a => P (f a)) w = wordEval P (FreeGroup.map f w) := by
  rw [wordEval_eq_lift (fun a => P (f a)) (fun a => hP (f a)), wordEval_eq_lift P hP]
  congr 1
  show (FreeGroup.lift fun a => unitOf (P (f a)) (hP (f a))) w =
    ((FreeGroup.lift fun i => unitOf (P i) (hP i)).comp (FreeGroup.map f)) w
  congr 1
  refine FreeGroup.ext_hom _ _ fun a => ?_
  simp [FreeGroup.map.of]

end P54

open P54 G21 in
/-- **Proposition 5.4**, reduced to Proposition 5.1 (coloured-neighbour structure), Lemma 5.2 and
Lemma 5.3. -/
theorem solution (m : ℕ) (hm : 2 ≤ m) :
    (∀ r : ℕ, 1 ≤ r →
      (∀ x : G 2048 8 r, (∀ l, (x l).norm ≤ 4 * m) →
          ntr (piMain m r x) = if x = 1 then 1 else 0) ∧
      FourLetter (piMain m r) ∧
      (∀ A : Matrix (Br 2048 8 r) (Br 2048 8 r) ℂ, InAD A → ∀ j ≤ 2 * m,
          ntr (testT (WMain m r) A ^ j) = tauG (freeT A ^ j)) ∧
      (∀ z : Br 2048 8 r → ℂ,
          ntr (((testL (WMain m r) z)ᴴ * testL (WMain m r) z) ^ m) =
            tauG ((freeLstar z * freeL z) ^ m))) ∧
    ((∀ x : G 64 2 1, (∀ l, (x l).norm ≤ 4 * m) →
          ntr (piVN m x) = if x = 1 then 1 else 0) ∧
      FourLetter (piVN m) ∧
      (∀ A : Matrix (Br 64 2 1) (Br 64 2 1) ℂ, InAD A → ∀ j ≤ 2 * m,
          ntr (testT (WVN m) A ^ j) = tauG (freeT A ^ j)) ∧
      (∀ z : Br 64 2 1 → ℂ,
          ntr (((testL (WVN m) z)ᴴ * testL (WVN m) z) ^ m) =
            tauG ((freeLstar z * freeL z) ^ m))) := by
  have h53 := lemma_5_3
  -- main construction: legs carry `V_{3m}`
  have h51a := proposition_5_1 (3 * m) (by omega)
  have hPa : ∀ i, IsPermMat (rawPerm (3 * m) i) := rawPerm_isPerm (3 * m) fun v => (h51a.2.1 v).2
  have hUa : ∀ j, IsPermMat (encU m j) := encU_isPerm m fun v => (h51a.2.1 v).2
  have hlega : ∀ w : FreeGroup (Fin 2048), w.norm ≤ 4 * m →
      ntr (wordEval (encU m) w) = if w = 1 then 1 else 0 := by
    intro w hw
    rw [wordEval_encU m hPa hUa w]
    have hn : (encHom w).norm ≤ 4 * (3 * m) := (encHom_norm h53.2 w).trans (by omega)
    rw [lemma_5_2 (3 * m) (by omega) (encHom w) hn]
    by_cases h1 : w = 1
    · subst h1; simp
    · have : encHom w ≠ 1 := fun h => h1 (encHom_inj h53.1 (h.trans (map_one encHom).symm))
      simp [h1, this]
  -- von Neumann construction: legs carry `V_m`
  have h51b := proposition_5_1 m hm
  have hPb : ∀ i, IsPermMat (rawPerm m i) := rawPerm_isPerm m fun v => (h51b.2.1 v).2
  have hUb : ∀ j, IsPermMat (vnU m j) := vnU_isPerm m fun v => (h51b.2.1 v).2
  have hlegb : ∀ w : FreeGroup (Fin 64), w.norm ≤ 4 * m →
      ntr (wordEval (vnU m) w) = if w = 1 then 1 else 0 := by
    intro w hw
    have e : wordEval (vnU m) w = wordEval (rawPerm m) (FreeGroup.map (Fin.castLE (by norm_num)) w) :=
      wordEval_comp (rawPerm m) hPb _ w
    rw [e, lemma_5_2 m hm _ ((norm_map_le _ w).trans hw)]
    by_cases h1 : w = 1
    · subst h1; simp
    · have : FreeGroup.map (Fin.castLE (by norm_num : 64 ≤ 128)) w ≠ 1 := by
        intro h
        apply h1
        apply FreeGroup.map_injective (Fin.castLE_injective (by norm_num : 64 ≤ 128))
        rw [h, map_one]
      simp [h1, this]
  refine ⟨fun r hr => ?_, ?_⟩
  · let π : G 2048 8 r →* Matrix.orthogonalGroup (InMain m r) ℝ :=
      piHom (γ := 8) (r := r) (encU m) hUa
    have hH : ∀ x : G 2048 8 r, (∀ l, (x l).norm ≤ 4 * m) →
        ntr (π x : Matrix (InMain m r) (InMain m r) ℝ) = if x = 1 then 1 else 0 :=
      fun x hx => H_of_legs (encU m) (4 * m) hlega x hx
    have hg := moments_generic π m (by omega) hH
    exact ⟨hH, hg.1, hg.2.1, hg.2.2⟩
  · let π : G 64 2 1 →* Matrix.orthogonalGroup (InVN m) ℝ :=
      piHom (γ := 2) (r := 1) (vnU m) hUb
    have hH : ∀ x : G 64 2 1, (∀ l, (x l).norm ≤ 4 * m) →
        ntr (π x : Matrix (InVN m) (InVN m) ℝ) = if x = 1 then 1 else 0 :=
      fun x hx => H_of_legs (vnU m) (4 * m) hlegb x hx
    have hg := moments_generic π m (by omega) hH
    exact ⟨hH, hg.1, hg.2.1, hg.2.2⟩
