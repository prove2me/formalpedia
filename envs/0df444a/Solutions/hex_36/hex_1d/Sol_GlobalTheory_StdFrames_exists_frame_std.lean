-- Prove2me | solution 1 for GlobalTheory.StdFrames.exists_frame_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:25:32.76667+00:00
-- url     : https://prove2.me/submissions/c697e0ba-c672-491b-9e6d-17c4428282ff

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Theorems.hex_a4.hex_cd.Thm_GlobalTheory_StdFrames_crdLat_std
import Theorems.hex_aa.hex_06.Thm_GlobalTheory_StdFrames_exists_base
import Theorems.hex_b7.hex_35.Thm_GlobalTheory_StdFrames_isSD_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta GlobalTheory.NormSum.AdLattice Formalism.L2.Herm
variable {D : D7}
namespace GlobalTheory.StdFrames
theorem _root_.solution (V : HSp D) : ∃ β, IsSDFrame V β (crdLat V V.L0) 1 ∧ (IsStdSpace V → β = 1) := by
  by_cases h : IsStdSpace V
  · exact ⟨1, isSD_one (crdLat_std h), fun _ => rfl⟩
  · obtain ⟨β, hβ⟩ := exists_base V
    exact ⟨β, isSD_one hβ, fun h' => absurd h' h⟩
end GlobalTheory.StdFrames
