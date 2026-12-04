-- Prove2me | solution 1 for GlobalTheory.GLp.ParInd.map_fix
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:55:16.248954+00:00
-- url     : https://prove2.me/submissions/001ddd9e-24d2-475c-bdd7-90c0409f7a40

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_cc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionActionOnFixK1
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUpperMulInc
import Definitions.hex_e2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducibleStatement
import Definitions.hex_55.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelOfParabolicVector
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPrincipalCongruenceFixedVectorsIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.ParInd
variable {g : ℕ} [Fact g.Prime] {a b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W]
variable {π : Representation ℂ (GL (Fin (a + b)) ℚ_[g]) V} {σ : Representation ℂ (GL (Fin a) ℚ_[g]) W}
  {ν₁ ν₂ : ℚ_[g]ˣ →* ℂˣ} {Λ : V →ₗ[ℂ] W} {χ : (ZMod g)ˣ →* ℂˣ}
theorem solution (hΛ : Eqv π σ ν₁ ν₂ Λ)
    (h1 : ∀ u : ℤ_[g]ˣ, ν₁ (Units.map (algebraMap ℤ_[g] ℚ_[g]).toMonoidHom u) = 1)
    (h2 : ∀ u : ℤ_[g]ˣ, ν₂ (Units.map (algebraMap ℤ_[g] ℚ_[g]).toMonoidHom u) =
      χ (Units.map (PadicInt.toZMod (p := g)).toMonoidHom u))
    (v : V) (hv : v ∈ fixK1 π) : Λ v ∈ fixK1 σ := by
  have hint : ∀ (k : GL (Fin (a + b)) ℤ_[g]) (x : GL (Fin a) ℤ_[g]) (y : GL (Fin b) ℤ_[g]),
      (∀ i j : Fin (a + b), (j : ℕ) < a → a ≤ (i : ℕ) → k.val i j = 0) →
      (∀ i j : Fin a, x.val i j = Formalism.MainNotions.ArithmeticCylinders.entN k.val i j) →
      (∀ i j : Fin b, y.val i j = Formalism.MainNotions.ArithmeticCylinders.entN k.val (a + i) (a + j)) →
      ∀ v : V, Λ (π (inc g _ k) v) = ((χ (Matrix.GeneralLinearGroup.det (red g b y)) : ℂˣ) : ℂ) • σ (inc g a x) (Λ v) := by
    intro k x y hk hx hy v
    have hdet : ∀ {m : ℕ} {S : Type} [CommRing S] (f : ℤ_[g] →+* S) (z : GL (Fin m) ℤ_[g]),
        Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map f z) =
          Units.map f.toMonoidHom (Matrix.GeneralLinearGroup.det z) := by
      intro m S _ f z; ext; simp [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]
    have hent : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ_[g]) (i j : ℕ),
        Formalism.MainNotions.ArithmeticCylinders.entN (M.map (algebraMap ℤ_[g] ℚ_[g])) i j =
          algebraMap ℤ_[g] ℚ_[g] (Formalism.MainNotions.ArithmeticCylinders.entN M i j) := by
      intro m M i j; unfold Formalism.MainNotions.ArithmeticCylinders.entN; split_ifs <;> simp
    have key := hΛ (inc g _ k) (inc g a x) (inc g b y) ?_ ?_ ?_ v
    · rw [key]
      simp only [inc, red, hdet, h1, h2, one_mul]
    · intro i j hj hi
      show algebraMap ℤ_[g] ℚ_[g] (k.val i j) = 0
      rw [hk i j hj hi, map_zero]
    · intro i j
      show algebraMap ℤ_[g] ℚ_[g] (x.val i j) =
        Formalism.MainNotions.ArithmeticCylinders.entN (k.val.map (algebraMap ℤ_[g] ℚ_[g])) i j
      rw [hent, hx]
    · intro i j
      show algebraMap ℤ_[g] ℚ_[g] (y.val i j) =
        Formalism.MainNotions.ArithmeticCylinders.entN (k.val.map (algebraMap ℤ_[g] ℚ_[g])) (a + i) (a + j)
      rw [hent, hy]
  have hE : ∀ (X : Matrix (Fin a) (Fin a) ℤ_[g]) (Y : Matrix (Fin b) (Fin b) ℤ_[g]),
      dg X Y = (Matrix.fromBlocks X 0 0 Y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    intro X Y
    ext i j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective j
    rcases s with s | s <;> rcases t with t | t <;>
      simp [dg, Formalism.MainNotions.ArithmeticCylinders.entN, s.isLt, t.isLt]
  simp only [fixK1, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero] at hv ⊢
  rintro ⟨x, hx⟩
  have hu : IsUnit (dg x.val (1 : Matrix (Fin b) (Fin b) ℤ_[g])) := by
    rw [hE, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one]
    exact Matrix.isUnits_det_units x
  let K : GL (Fin (a + b)) ℤ_[g] := hu.unit
  have hKv : K.val = dg x.val 1 := rfl
  have hK : K ∈ (red g (a + b)).ker := by
    rw [MonoidHom.mem_ker] at hx ⊢
    have hx' : x.val.map (PadicInt.toZMod (p := g)) = 1 := congrArg Units.val hx
    ext1
    show (K.val).map (PadicInt.toZMod (p := g)) = 1
    rw [hKv, hE, ← Matrix.submatrix_map, Matrix.fromBlocks_map, hx', Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  have h := hv ⟨K, hK⟩
  have key := hint K x 1 ?_ ?_ ?_ v
  · rw [h] at key
    simp only [map_one, Units.val_one, one_smul] at key
    exact key.symm
  · intro i j hj hi
    rw [hKv]; simp only [dg]
    rw [if_neg (by omega), if_neg (by omega)]
  · intro i j
    have hi := i.isLt; have hj := j.isLt
    rw [hKv]; unfold Formalism.MainNotions.ArithmeticCylinders.entN
    rw [dif_pos ⟨by omega, by omega⟩]; simp only [dg]
    rw [if_pos ⟨i.isLt, j.isLt⟩]; unfold Formalism.MainNotions.ArithmeticCylinders.entN
    rw [dif_pos ⟨i.isLt, j.isLt⟩]
  · intro i j
    have hi := i.isLt; have hj := j.isLt
    rw [hKv]; unfold Formalism.MainNotions.ArithmeticCylinders.entN
    rw [dif_pos ⟨by omega, by omega⟩]; simp only [dg]
    rw [if_neg (by simp), if_pos ⟨by simp, by simp⟩]
    unfold Formalism.MainNotions.ArithmeticCylinders.entN
    simp [Matrix.one_apply, Fin.ext_iff]
