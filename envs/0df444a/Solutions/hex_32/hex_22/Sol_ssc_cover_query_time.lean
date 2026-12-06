-- Prove2me | solution 1 for ssc_cover_query_time
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:43.750749+00:00
-- url     : https://prove2.me/submissions/0fa185f1-6e68-44d2-98a9-7683cbf1d6ec

import Definitions.hex_71.hex_e9.Def_SscCoverQuerySize
import Definitions.hex_3f.hex_08.Def_SscWordRequest
import Theorems.hex_33.hex_77.Thm_ssc_query_inclusion_exclusion
import Theorems.hex_a5.hex_92.Thm_ssc_tm_tape_task
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic

open Ssc Ssc.D1 Ssc.TapeTask Ssc.WordCode Ssc.WordCode.WordFunction Ssc.WordCode.WordRecords
open Ssc.CoverQueryTask Ssc.CoverCountTape

private theorem dimensions (a b c : List Bool) :
    a.length≤(rawWords a b c).length ∧ b.length≤(rawWords a b c).length ∧ c.length≤(rawWords a b c).length := by
  change _≤(framed a (framed b (framed c []))).length ∧ _≤(framed a (framed b (framed c []))).length ∧ _≤(framed a (framed b (framed c []))).length
  simp only [DirectoryBudget.frameLength,List.length_nil]; omega

theorem solution :
    ∃q,∃M : Machine q,∃d,∀{n m : ℕ} (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n))
      (J : Finset (Fin m)) (r : ℕ),
      let w := WordRequest.encode (context sets) (request W J r)
      let N := w.length+2
      ∃t≤N^d*2^W.card,HaltsUsing M w (fun b=>b=[decide (0<(solutions sets W J r).card)]) t (N^d) := by
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p (fun _=>[])
  obtain ⟨a,eval⟩ := ready alu
  obtain ⟨e,wrap⟩ := WordRequest.physical (program alu) a
  obtain ⟨q,M,d,compile⟩ := ssc_tm_tape_task (WordRequest.wrap (program alu)) e
  refine ⟨q,M,d,?_⟩
  intro n m sets W J r w N
  have size := WordRequest.wordBound (context sets) (request W J r)
  change w.length=_ at size
  have ⟨hn,hm,_⟩ := dimensions (natWord n) (natWord m) (CoverMasks.matrix sets)
  have hr := (dimensions (SetMask.write W) (SetMask.write J) (natWord r)).2.2
  change (natWord n).length≤(context sets).length at hn
  change (natWord m).length≤(context sets).length at hm
  change (natWord r).length≤(request W J r).length at hr
  rw [lengthNat] at hn hm hr
  have big : 2≤N := by dsimp [N]; omega
  have fits : w.length≤N := by dsimp [N]; omega
  have identity := ssc_query_inclusion_exclusion sets W J r
  have run := eval sets W J r N big (by omega) (by omega) (by omega) identity
  have adapter := wrap (context sets) (request W J r) [decide (0<(solutions sets W J r).card)] big fits (by simp; omega) run
  exact compile w N W.card _ big fits (WordRequest.clean (context sets) (request W J r)) adapter
