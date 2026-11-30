-- Prove2me | solution 1 for GlobalTheory.uniSeq_exactAt_of_stableRangeLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:46:56.638655+00:00
-- url     : https://prove2.me/submissions/723f6447-6081-44e5-b8b5-8fed198bb203

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_c7.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtUnimodularSeqsOfLinkNilCoordSubspace
import Definitions.hex_46.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_LinksUnimodularSeqExactInStableRange
import Definitions.hex_3d.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainCycleBoundedByCone
import Definitions.hex_ca.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtUnimodularSeqsOfAddStableRankLe
import Theorems.hex_21.hex_a8.Thm_GlobalTheory_subsingleton_of_stableRangeLe_zero
import Theorems.hex_8d.hex_43.Thm_GlobalTheory_SeqCx_linkExact_of_stableRangeLe
import Theorems.hex_81.hex_75.Thm_GlobalTheory_T_exactAt_unimodularSeqs_of_link_nil_coordSubspace
import Theorems.hex_53.hex_ba.Thm_GlobalTheory_T_seqChain_cycle_bounded_by_cone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] (s : ℕ), StableRangeLe R s →
    ∀ m q : ℕ, q + s ≤ m → ExactAt (uniSeq R m) q := by
  intro R _ s h m q hq
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · haveI := subsingleton_of_stableRangeLe_zero R h
    have hall : ∀ l : List (Fin m → R), l ∈ uniSeq R m :=
      fun l => ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _⟩
    exact GlobalTheory.T.seqChain_cycle_bounded_by_cone (Fin m → R) (uniSeq R m) (uniSeq R m) 0 (fun l _ => hall _) q
  · have hL := (GlobalTheory.SeqCx.linkExact_of_stableRangeLe R s h hs m).1
    exact GlobalTheory.T.exactAt_unimodularSeqs_of_link_nil_coordSubspace R m q (hL [] ⟨fun _ => 0, fun i _ => i.elim0⟩ q (by simpa using hq))
end GlobalTheory
