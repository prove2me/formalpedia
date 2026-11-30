-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.HermSplit.splitE_symm_fst_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:54:17.510436+00:00
-- url     : https://prove2.me/submissions/5604fec5-9b7d-4d12-a332-7d71113c3b0b

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_cb.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphTensorProductMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermSplit
namespace GlobalTheory.CompanionTheory.SW.HermSplit
theorem _root_.solution {R K : Type} {n : ℕ} (q : R × (Fin n → K) × Coords R K n) (i : Fin n) :
    ((splitE R K n).symm q).1 i.succ = q.2.2.1 i := rfl
end GlobalTheory.CompanionTheory.SW.HermSplit
