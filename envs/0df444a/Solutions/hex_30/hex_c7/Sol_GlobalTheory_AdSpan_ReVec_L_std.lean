-- Prove2me | solution 1 for GlobalTheory.AdSpan.ReVec.L_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:46:59.462583+00:00
-- url     : https://prove2.me/submissions/b8ea9437-f8c4-44bc-9831-21fa07f3b41a

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapAFrPMulFrPinv
import Definitions.hex_be.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticFormOnHomsReframeHomMatrixStatement
import Definitions.hex_92.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameAdjointMapReframedHermitianSpaceStatement
import Definitions.hex_8e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedLatticeReframeHomMatrixIffStatement
import Definitions.hex_27.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSmoothThetaFunctionReframeFunctionOnHomsStatement
import Definitions.hex_b3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacuumAtReframeFunctionOnHomsStatement
import Definitions.hex_4c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReframeFunctionOnHomsNormOneCovolumeOneStatement
import Definitions.hex_71.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaAtSplitPlaceReframeStatement
import Definitions.hex_9f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFrameFrameChangeInverseGLMulStatement
import Definitions.hex_3d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReframeVacuumAndLiftVector
import Theorems.hex_1f.hex_ff.Thm_P2M_GlobalTheory_AdSpan_ReVec_pi_eq_stdL__e154becd98d1
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e9.hex_f6.Thm_GlobalTheory_StdFrame_OrthFrame_mem_iff
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open GlobalTheory.AdSpan.ReVec
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.ReVec
namespace GlobalTheory.AdSpan.ReVec
theorem _root_.solution : ∀ (D : D7) (S : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V), StdFrame.OrthFrame (reS S b) → L0c D (reS S b) = (stdL D.host.E (reS S b).rank : Set (Fin (reS S b).rank → D.host.E)) := by
  intro D S b hO
  ext x
  rw [SetLike.mem_coe, ← pi_eq_stdL', Submodule.mem_pi]
  exact (hO.mem_iff x).trans ⟨fun k a _ => k a, fun k a => k a trivial⟩
end GlobalTheory.AdSpan.ReVec
