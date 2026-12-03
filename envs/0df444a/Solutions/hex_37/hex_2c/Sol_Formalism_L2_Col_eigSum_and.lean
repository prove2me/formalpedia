-- Prove2me | solution 1 for Formalism.L2.Col.eigSum_and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:05:17.541741+00:00
-- url     : https://prove2.me/submissions/40cc7d1f-4c0c-4f1b-97f8-11104f6b0f2b

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_55.hex_df.Thm_Formalism_L2_Col_eigSum_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution [FiniteDimensional K V] (hc : PairComm op) (C C' : (I → K) → Prop) :
    eigSum op (fun x => C x ∧ C' x) = eigSum op C ⊓ eigSum op C' := by
  have e : eigSum op C = eigSum op (fun x => C x ∧ C' x) ⊔ eigSum op (fun x => C x ∧ ¬ C' x) := by
    rw [← eigSum_or]
    exact eigSum_congr fun x _ => by tauto
  have hd : Disjoint (eigSum op fun x => C x ∧ ¬ C' x) (eigSum op C') :=
    disjoint_eigSum hc fun x h h' => h.2 h'
  rw [e, sup_inf_assoc_of_le _ (eigSum_mono fun x h => h.2), hd.eq_bot, sup_bot_eq]
end Formalism.L2.Col
