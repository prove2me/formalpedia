-- Prove2me | solution 1 for GlobalTheory.AdSpan.Refock.adelicMap_inv_conjTranspose_congruence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:34:00.798078+00:00
-- url     : https://prove2.me/submissions/9cf0dace-f402-4523-ad18-993cf3dad442

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_44.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorsReframeSource
import Theorems.hex_ce.hex_cf.Thm_GlobalTheory_AdSpan_Refock_map_conjTranspose_incA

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
theorem _root_.solution {n : ℕ} {G' G Pinv : Matrix (Fin n) (Fin n) D.host.E} (h : G'⁻¹ = Pinv * G⁻¹ * Pinvᴴ) :
    G'⁻¹.map (incA D) = Pinv.map (incA D) * G⁻¹.map (incA D) * ((Pinv.map (incA D)).map (cA D))ᵀ := by
  rw [h, Matrix.map_mul, Matrix.map_mul, map_conjTranspose_incA]
end GlobalTheory.AdSpan.Refock
