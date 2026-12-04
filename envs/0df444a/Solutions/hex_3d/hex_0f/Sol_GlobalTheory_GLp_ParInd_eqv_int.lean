-- Prove2me | solution 1 for GlobalTheory.GLp.ParInd.eqv_int
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:53:55.118213+00:00
-- url     : https://prove2.me/submissions/2ec83e19-9af5-4c6a-9259-83c1a98d9050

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
    (k : GL (Fin (a + b)) ℤ_[g]) (x : GL (Fin a) ℤ_[g]) (y : GL (Fin b) ℤ_[g])
    (hk : ∀ i j : Fin (a + b), (j : ℕ) < a → a ≤ (i : ℕ) → k.val i j = 0)
    (hx : ∀ i j : Fin a, x.val i j = entN k.val i j)
    (hy : ∀ i j : Fin b, y.val i j = entN k.val (a + i) (a + j)) (v : V) :
    Λ (π (inc g _ k) v) = ((χ (Matrix.GeneralLinearGroup.det (red g b y)) : ℂˣ) : ℂ) • σ (inc g a x) (Λ v) := by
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
