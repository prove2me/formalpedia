-- Prove2me | solution 1 for GlobalTheory.T.local_ideal_mem_iff_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:25:12.810236+00:00
-- url     : https://prove2.me/submissions/ddd406c0-be0a-4b67-96c6-2683d0bb6c7d

import Mathlib
import Definitions.hex_54.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealMemIffOrder
import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_3e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedCompW
import Definitions.hex_d0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealMemIffOrderStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_98.hex_78.Thm_GlobalTheory_TateUnr_mem_locId_iff_count_le_ordV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory.TateUnr
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F)
    (𝔞 : FractionalIdeal (𝓞 E)⁰ E), 𝔞 ≠ 0 → ∀ l : idelesAt E (evFin F v),
    (compFin F E v (l.1 : AE F E) ∈ locId v 𝔞 ↔ ∀ w : aboveF (L := E) F v, FractionalIdeal.count E w.1 𝔞 ≤ ordV v l w) := by
  first | exact @GlobalTheory.TateUnr.mem_locId_iff_count_le_ordV | exact GlobalTheory.TateUnr.mem_locId_iff_count_le_ordV | (intros; apply GlobalTheory.TateUnr.mem_locId_iff_count_le_ordV <;> assumption)
end _root_.GlobalTheory.T
