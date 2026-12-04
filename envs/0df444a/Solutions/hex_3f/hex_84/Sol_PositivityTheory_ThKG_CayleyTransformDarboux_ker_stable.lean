-- Prove2me | solution 1 for PositivityTheory.ThKG.CayleyTransformDarboux.ker_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:16:18.930485+00:00
-- url     : https://prove2.me/submissions/89f1e1bc-fe5f-4157-a9b2-7f56a1a0fabc

import Definitions.hex_1b.hex_f9.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ParZero
import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLM
import Definitions.hex_97.hex_7b.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_PiInfUnitNe
import Theorems.hex_2d.hex_80.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_upq_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open FockH1Action (Mat Ix fockAct1 fockAct2 cPair)
open Formalism.BasicNotions.TH (upq Jm)
open PositivityTheory.KReal ReciprocityTheory.ChartRestriction.G.ThK.Real
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
namespace PositivityTheory.ThKG.CayleyTransformDarboux
theorem _root_.solution {ι V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ} (L : (ι → Mat r s) →ₗ[ℂ] Module.End ℂ V)
    (N N' : Submodule ℂ V) (h : ∀ Y, (∀ w, Y w ∈ upq r s) → ∀ x ∈ N, L Y x ∈ N') (Y) : ∀ x ∈ N, L Y x ∈ N' := by
  choose Y₁ h₁ Y₂ h₂ e using fun w => upq_split (Y w)
  intro x hx
  rw [show Y = Y₁ + Complex.I • Y₂ from funext e, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  exact add_mem (h _ h₁ x hx) (N'.smul_mem _ (h _ h₂ x hx))
end PositivityTheory.ThKG.CayleyTransformDarboux
