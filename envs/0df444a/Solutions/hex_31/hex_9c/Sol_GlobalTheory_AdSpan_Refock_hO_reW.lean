-- Prove2me | solution 1 for GlobalTheory.AdSpan.Refock.hO_reW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:15.151455+00:00
-- url     : https://prove2.me/submissions/8841e35e-a55b-43bf-81d5-e965aa8844d9

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_44.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorsReframeSource
import Theorems.hex_c7.hex_55.Thm_GlobalTheory_AdSpan_Refock_hO_trace
import Theorems.hex_69.hex_ef.Thm_GlobalTheory_AdSpan_Refock_gram_reS_inv
import Theorems.hex_3c.hex_d7.Thm_GlobalTheory_AdSpan_Refock_adelicMap_inv_conjTranspose_congruence
import Theorems.hex_ad.hex_ba.Thm_GlobalTheory_AdSpan_Refock_trace_inverseGram_conj_smul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.Refock
variable {D : D7} {S T : HSp D} (b : Module.Basis (Fin S.rank) D.host.E S.V)
namespace GlobalTheory.AdSpan.Refock
theorem _root_.solution (x y : WO (reS S b) T) : hO (reS S b) T x y = hO S T (reW S T b x) (reW S T b y) := by
  rw [hO_trace, hO_trace, adelicMap_inv_conjTranspose_congruence (gram_reS_inv b)]
  exact trace_inverseGram_conj_smul_eq (R := AE D) (cA D) (n := S.rank) (m := T.rank) _ _ _ _ _
end GlobalTheory.AdSpan.Refock
