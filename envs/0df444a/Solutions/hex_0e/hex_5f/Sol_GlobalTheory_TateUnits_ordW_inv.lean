-- Prove2me | solution 1 for GlobalTheory.TateUnits.ordW_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:22:23.26367+00:00
-- url     : https://prove2.me/submissions/b59b857a-d640-4c5a-b927-e51e99ec4586

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_3e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedCompW
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_b7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitIffOrderZero
import Theorems.hex_38.hex_bc.Thm_GlobalTheory_BaseIdeleTriv_mem_aboveF
import Theorems.hex_3c.hex_a1.Thm_GlobalTheory_EtaProduct_mem_aboveF
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF
import Theorems.hex_c5.hex_3d.Thm_GlobalTheory_Mem_EtaExt_mem_aboveF
import Theorems.hex_09.hex_01.Thm_GlobalTheory_TateUnr_ordV_inv
import Theorems.hex_0f.hex_c4.Thm_GlobalTheory_ToricDistribution_mem_aboveF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateUnits
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory.TateUnr
open Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TateUnits
theorem _root_.solution {v : Pl F} (m : idelesAt E (evFin F v)) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.under (𝓞 F) = v) : ordW hw m⁻¹ = -ordW hw m :=
  congrFun (ordV_inv v m) ⟨w, mem_aboveF.2 hw⟩
end GlobalTheory.TateUnits
