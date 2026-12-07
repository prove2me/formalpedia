-- Prove2me | solution 1 for PositivityTheory.ThKH.Locpair.cont_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:04:51.922815+00:00
-- url     : https://prove2.me/submissions/4419357d-1854-41bd-8488-4977c42bead4

import Definitions.hex_ea.hex_9e.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locpair
import Definitions.hex_2b.hex_7f.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairUnit
import Definitions.hex_88.hex_f9.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_MaxDef
import Definitions.hex_e9.hex_ce.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairU
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_aa.hex_06.Thm_GlobalTheory_StdFrames_exists_base
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_e3.hex_aa.Thm_PositivityTheory_ThKH_Locrep_eq_of_acts
import Theorems.hex_97.hex_1e.Thm_PositivityTheory_ThKH_Locrep_exists_base
import Theorems.hex_3e.hex_e2.Thm_PositivityTheory_ThKH_Locrep_res_adm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locpair
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK PositivityTheory.ThKH.Locrep
open MeasureTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] {ψ : AddChar (AF F) ℂ}
  [LocallyCompactSpace (Fv F v)]
variable {G : Type} [Group G] {om : G →* Module.End ℂ ((κ → AF F) → ℂ)} {omv : G →* Module.End ℂ ((κ → Fv F v) → ℂ)}
namespace PositivityTheory.ThKH.Locpair
theorem _root_.solution [TopologicalSpace G] (ho : IsLocOm v om omv) (h : IsContOn (adeleClass F) om) :
    IsContOn (sbClass (Fv F v)) omv := by
  intro l _ φ hφ
  obtain ⟨r₀, x₀, hr₀, h₁⟩ := PositivityTheory.ThKH.Locrep.exists_base κ v
  have key : (fun g => l (omv g φ)) =
      fun g => (l ∘ₗ PositivityTheory.ThKH.Locrep.res v x₀) (om g (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.tens (evFin F v) φ r₀)) := by
    funext g
    rw [LinearMap.comp_apply, ← PositivityTheory.ThKH.Locrep.eq_of_acts v h₁ (hr₀ φ hφ) (ho g φ hφ).2]
  rw [key]
  exact h _ (PositivityTheory.ThKH.Locrep.res_adm v x₀ l) _ (hr₀ φ hφ).2
end PositivityTheory.ThKH.Locpair
