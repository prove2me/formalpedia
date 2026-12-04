-- Prove2me | solution 1 for GlobalTheory.Mem.WeilTransport.map_mulGramInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:05:08.755646+00:00
-- url     : https://prove2.me/submissions/4961d507-a899-4227-9401-759fbdbb9880

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumEqTraceOriented
import Definitions.hex_b4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenKer
import Definitions.hex_90.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsWeilOnOfCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.WeilTransport
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Mem.WeilTransport
theorem _root_.solution {R : Type} [CommRing R] (φ : AE D →+* R) (S T : HSp D) (x : WO S T) :
    x.map φ = 0 ↔ (mulGramInv S T x).map φ = 0 := by
  constructor
  · intro h
    exact (Matrix.map_mul (f := φ)).trans (by rw [h, Matrix.zero_mul])
  · intro h
    rw [← (mulGramInv S T).symm_apply_apply x]
    exact (Matrix.map_mul (f := φ)).trans (by rw [h, Matrix.zero_mul])
end GlobalTheory.Mem.WeilTransport
