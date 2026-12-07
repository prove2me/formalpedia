-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Comp.SoL.exists_continuousLinearMap_tens_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:11:09.231202+00:00
-- url     : https://prove2.me/submissions/75940825-c091-42d1-b3e6-4286d059a547

import Definitions.hex_71.hex_df.Def_Development_WeilBound_ThetaLifts_SmallCones_SoDefs
import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_9c.hex_64.Def_Development_WeilBound_ThetaLifts_SmallCones_FourierUniq
import Definitions.hex_8f.hex_9f.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoStatement
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_3d.hex_69.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_ConeIntegralFactorisation
import Definitions.hex_08.hex_45.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_EigenKillSet
import Theorems.hex_8e.hex_fd.Thm_PositivityTheory_ThKEnd_Comp_SoL_upd_sb
import Theorems.hex_a3.hex_ae.Thm_PositivityTheory_ThKEnd_Comp_SoL_upd_cof
import Theorems.hex_8d.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_RT_Inj_pure_at
import Theorems.hex_87.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_RT_Inj_pure_eq_pureA
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Comp PositivityTheory.ThKEnd.Comp.SoL
open Filter Topology NumberField IsDedekindDomain Matrix GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  GlobalTheory.CompanionTheory.Ar.RT.Move GlobalTheory.LatVac PositivityTheory.KCo GlobalTheory.ThK PositivityTheory.ThKCT PositivityTheory.ThKG.Loc GlobalTheory.LFun
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField Classical.propDecidable
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F} {n d d₁ : ℕ}
  {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁} {B : Base F E} {M : Model σ X W} {M₁ : Model σ X W₁}
namespace PositivityTheory.ThKEnd.Comp.SoL
theorem _root_.solution (hM : M.IsGood B.ψ) (f : SInf F (Fin n × Fin d)) (v : Pl F) : ∃ r, (∀ φ, pure f (Function.update M.vac v φ) =
    tens (evFin F v) φ r) ∧ ∀ φ ∈ SB _, Rest (evFin F v) φ r := by
  obtain ⟨r, hr, er⟩ := GlobalTheory.CompanionTheory.Ar.RT.Inj.pure_at M B.ψ hM M.vac (Eventually.of_forall fun _ => rfl) f v
  have e : ∀ φ, pure f (Function.update M.vac v φ) = tens (evFin F v) φ r := fun φ => by
    rw [er _ fun w hw => Function.update_of_ne hw _ _, Function.update_self]
  refine ⟨r, e, fun φ hφ => ⟨hr, ?_⟩⟩
  obtain ⟨g, hg, e'⟩ := GlobalTheory.CompanionTheory.Ar.RT.Inj.pure_eq_pureA M B.ψ hM _ (upd_sb (fun u => (hM.vac u).1) hφ) (upd_cof φ)
  rw [← e, e' f]
  exact Submodule.subset_span ⟨f, g, hg, rfl⟩
end PositivityTheory.ThKEnd.Comp.SoL
