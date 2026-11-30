-- Prove2me | solution 1 for GlobalTheory.PsiLemmaCompare.substL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:25:21.757814+00:00
-- url     : https://prove2.me/submissions/9023c712-a3ee-45f7-a3d1-b4fa08a3b2af

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Theorems.hex_4e.hex_d0.Thm_GlobalTheory_PsiLemmaCompare_vv_eq
import Theorems.hex_fb.hex_62.Thm_GlobalTheory_PsiLemmaCompare_single_eq
import Theorems.hex_e2.hex_83.Thm_GlobalTheory_PsiLemmaCompare_substHom_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable {k : Type} [Field k]
namespace GlobalTheory.PsiLemmaCompare
theorem _root_.solution (f : k⟦X⟧) (h0 : PowerSeries.constantCoeff f = 0) (h1 : f ≠ 0) (x : k⸨X⸩) :
    FrobeniusBinomialReduction.substL f x = substHom f h0 h1 x := by
  conv_rhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart x]
  rw [map_mul, substHom_coe, single_eq, map_zpow₀, vv_eq, substHom_coe,
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' h0), FrobeniusBinomialReduction.substL]
end GlobalTheory.PsiLemmaCompare
