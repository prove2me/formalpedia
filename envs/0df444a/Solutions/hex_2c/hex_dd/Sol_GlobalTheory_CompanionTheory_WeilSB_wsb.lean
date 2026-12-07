-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSB.wsb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:40:40.700789+00:00
-- url     : https://prove2.me/submissions/22729d27-d701-499a-92ed-a4b7e38dc377

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Theorems.hex_ac.hex_84.Thm_GlobalTheory_CompanionTheory_WeilSB_valuativeExtension_of_continuous
import Theorems.hex_a8.hex_a0.Thm_GlobalTheory_CompanionTheory_WeilSB_rW_mem_SBE
import Theorems.hex_02.hex_32.Thm_GlobalTheory_CompanionTheory_WeilSB_rW_isotypic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSB
namespace GlobalTheory.CompanionTheory.WeilSB
theorem _root_.solution : Ad3.K.GL2LocalData.WSB := by
  intro F _ _ _ _ _ _ _ χ hχ hχ1 E _ _ _ _ _ _ _ hfr hcont σ hσ η hη g hg Φ hΦ
  haveI : Fact (Module.finrank F E = 2) := ⟨hfr⟩
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  haveI : ValuativeExtension F E := valuativeExtension_of_continuous hcont
  haveI : Algebra.IsSeparable F E := inferInstance
  have hσc : σ = conj F E := (eq_one_or_eq_conj σ).resolve_left hσ
  subst hσc
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact hg
  have hm := rW_mem_SBE (E := E) hχ hχ1 hcont (muE E χ) (lamE E χ η) hdet hΦ
  refine ⟨hm, fun c hc => ⟨hm.1, hm.2, fun u hu x => ?_⟩⟩
  exact rW_isotypic χ (muE E χ) (lamE E χ η) _ _ _ _ hu (hc.2.2 u hu) x
end GlobalTheory.CompanionTheory.WeilSB
