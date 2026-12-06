-- Prove2me | solution 1 for ssc_ham_stream_answer
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:46:08.778785+00:00
-- url     : https://prove2.me/submissions/43866e2d-8d7a-4961-acdc-aeee2b12061c

import Definitions.hex_08.hex_a5.Def_SscHamOriginal
import Theorems.hex_63.hex_ec.Thm_ssc_ham_hierarchy_network
import Theorems.hex_74.hex_21.Thm_ssc_ham_stream_preserves_tour

open Ssc Ssc.TourSearch Ssc.HamOriginal
set_option maxHeartbeats 1000000
attribute [local irreducible] TourNative.success TourNative.chosen HamStream.family TourGate.network

private theorem sparse {n : ℕ} (E : Arcs (n+1)) :
    TourSearch.result (env E)=true ↔ Hamiltonian E := by
  let ctx := env E
  have outer := TourTrim.preserved E (TourPlan.delta (n+1))
  have eqW : TourPlan.guessWidth ctx=TourTuple.width (n+1) (TourTrim.heavy E (TourPlan.delta (n+1))).card := TourPlan.widthEq E
  have per (w : List Bool) : TourNative.result (TourPlan.child ctx w)=true ↔ Hamiltonian (TourTrim.trim E (TourPlan.delta (n+1)) w) := by
    let h := TourPlan.height (n+1)
    let F := TourPlan.graph E w
    let N := TourHierarchy.vertices h
    let z := CoverParameters.groups N
    have equivalence := ssc_ham_hierarchy_network F (CoverParameters.groupsPos N)
    change TourNative.result (TourPlan.child (TourPlan.env (n+1) (TourReach.word E)) w)=true ↔ _
    rw [TourPlan.childEq E w]
    change TourCall.anyAnswer (TourNative.bits (TourFields.key N h z (TourReach.word F) []))
      (fun u=>TourNative.success (TourNative.changeGuess (TourFields.key N h z (TourReach.word F) []) u))=true ↔ _
    rw [TourCall.answerIff]
    simp only [TourNative.bits,TourFields.nKey,TourFields.hKey,TourFields.zKey,TourNative.changeKey]
    exact equivalence.symm.trans (TourPlan.preserves E w)
  rw [TourSearch.result,TourCall.answerIff]
  change (∃j<2^TourPlan.guessWidth ctx,TourNative.result (TourPlan.child ctx (AssignmentTask.cursor (TourPlan.guessWidth ctx) j))=true) ↔ _
  simp_rw [per];rw [eqW];exact outer.symm

theorem solution {n : ℕ} (E : Arcs (n+1)) : HamOriginal.result E=true ↔ Hamiltonian E := by
  have keep := (ssc_ham_stream_preserves_tour (HamExternal.src (n+1)) (HamExternal.dst (n+1)) (HamExternal.labels E)).2.2
  rw [HamExternal.graph] at keep
  change (parts E).any (localAnswer E)=true ↔ _
  rw [List.any_eq_true,keep]
  exact exists_congr (fun C=>and_congr_right (fun _=>sparse (restricted E C)))
