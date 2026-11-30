-- Prove2me | solution 1 for GlobalTheory.Cyc.TraceTilt.norm_root_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:16:04.914668+00:00
-- url     : https://prove2.me/submissions/b3b9adb9-fb66-4267-aab5-a313096677ca

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_1f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjectiveStatement
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumTranslateEq
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsLast
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_Cyc_norm_primitiveRoot_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.TraceTilt
theorem _root_.solution (k : ℕ) (ζ : Om l) (hζ : IsPrimitiveRoot ζ (l ^ (k + 1))) :
    ‖ζ - 1‖ ^ (l ^ k * (l - 1)) = (l : ℝ)⁻¹ := by
  have hp : l.Prime := Fact.out
  have h1 := norm_primitiveRoot_sub_one l (k + 1) (by omega) _
    (hζ.map_of_injective (algebraMap (Om l) (PadicComplex l)).injective)
  have h2 : ‖algebraMap (Om l) (PadicComplex l) ζ - 1‖ = ‖ζ - 1‖ := by
    rw [← PadicComplex.norm_extends l (ζ - 1), PadicComplex.coe_eq, map_sub, map_one]
  have hc : ((l ^ k * (l - 1) : ℕ) : ℝ) = (l : ℝ) ^ k * ((l : ℝ) - 1) := by
    push_cast [Nat.cast_sub hp.one_le]; ring
  have hl : (1 : ℝ) < l := by exact_mod_cast hp.one_lt
  have hne : (l : ℝ) ^ k * ((l : ℝ) - 1) ≠ 0 := by
    have : 0 < (l : ℝ) - 1 := by linarith
    positivity
  rw [← h2, h1, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hc, Nat.add_sub_cancel,
    div_mul_cancel₀ _ hne, Real.rpow_neg_one]
end GlobalTheory.Cyc.TraceTilt
