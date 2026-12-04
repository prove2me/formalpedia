-- Prove2me | solution 2 for GlobalTheory.GLp.ParInd.eqv_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:27:48.532794+00:00
-- url     : https://prove2.me/submissions/9d0269fc-7a58-4600-8c23-da2f8e76fb3a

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
import Theorems.hex_a0.hex_e0.Thm_GlobalTheory_GLp_ParInd_entN_map
import Theorems.hex_d4.hex_7e.Thm_GlobalTheory_GLp_ParInd_inc_val
import Theorems.hex_4b.hex_af.Thm_GlobalTheory_GLp_ParInd_det_inc
import Theorems.hex_bc.hex_94.Thm_GlobalTheory_GLp_ParInd_det_red
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_5d.hex_fa.Thm_GlobalTheory_GLp_OneLabel_inc_val
import Theorems.hex_6e.hex_4d.Thm_GlobalTheory_SerSys_Loc_det_inc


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
namespace GlobalTheory.GLp.ParInd
theorem _root_.solution (hΛ : Eqv π σ ν₁ ν₂ Λ)
    (h1 : ∀ u : ℤ_[g]ˣ, ν₁ (Units.map (algebraMap ℤ_[g] ℚ_[g]).toMonoidHom u) = 1)
    (h2 : ∀ u : ℤ_[g]ˣ, ν₂ (Units.map (algebraMap ℤ_[g] ℚ_[g]).toMonoidHom u) =
      χ (Units.map (PadicInt.toZMod (p := g)).toMonoidHom u))
    (k : GL (Fin (a + b)) ℤ_[g]) (x : GL (Fin a) ℤ_[g]) (y : GL (Fin b) ℤ_[g])
    (hk : ∀ i j : Fin (a + b), (j : ℕ) < a → a ≤ (i : ℕ) → k.val i j = 0)
    (hx : ∀ i j : Fin a, x.val i j = entN k.val i j)
    (hy : ∀ i j : Fin b, y.val i j = entN k.val (a + i) (a + j)) (v : V) :
    Λ (π (inc g _ k) v) = ((χ (Matrix.GeneralLinearGroup.det (red g b y)) : ℂˣ) : ℂ) • σ (inc g a x) (Λ v) := by
  rw [hΛ (inc g _ k) (inc g a x) (inc g b y), det_inc, det_inc, h1, h2, det_red, one_mul]
  · intro i j hj hi
    rw [inc_val, Matrix.map_apply, hk i j hj hi, map_zero]
  · intro i j
    rw [inc_val, inc_val, entN_map, Matrix.map_apply, hx]
  · intro i j
    rw [inc_val, inc_val, entN_map, Matrix.map_apply, hy]
end GlobalTheory.GLp.ParInd
