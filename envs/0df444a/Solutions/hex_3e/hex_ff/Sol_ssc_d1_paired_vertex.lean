-- Prove2me | solution 1 for ssc_d1_paired_vertex
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:50.463991+00:00
-- url     : https://prove2.me/submissions/5db147b4-faff-45c2-922a-a6c62bc367f7

import Theorems.hex_47.hex_82.Thm_ssc_d1_track_vertex
import Theorems.hex_1a.hex_95.Thm_ssc_tm_fill_track
import Theorems.hex_ec.hex_38.Thm_ssc_tm_filled_agreement
import Theorems.hex_c1.hex_15.Thm_ssc_tm_sequence
import Theorems.hex_e7.hex_2a.Thm_ssc_d1_query_format
namespace PairedVertexProof
private theorem widen {q t : ℕ} {M : Ssc.Machine q} {lo hi lo' hi' : ℤ} {x y : Ssc.Cfg q × ℤ}
    (run : Ssc.Segment M lo hi x t y) (left : lo'≤lo) (right : hi≤hi') : Ssc.Segment M lo' hi' x t y := by
  induction run with
  | stop z inside => exact .stop z ⟨left.trans inside.1,inside.2.trans right⟩
  | cons inside step tail ih => exact .cons ⟨left.trans inside.1,inside.2.trans right⟩ step ih
end PairedVertexProof

theorem solution {q : ℕ} (M : Ssc.Machine q) (A b : ℕ) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I)
    (positive : 0<I.s) (evaluation : Ssc.D1.Evaluates M A b I entry) (v : Ssc.D1.Vertex I)
    (args : List Bool) (arity : args.length=(Ssc.D1.ports I v).length) :
    let word := Ssc.D1.query I v args
    let n := word.length
    let N := I.s+(Ssc.D1.encode I).length+2
    let space := N^b
    let bits := I.ell*I.prec
    let lo := min (-1:ℤ) (1-2*(space:ℤ))
    let hi := max (2*(n:ℤ)+1) (1+2*((space:ℤ)+bits))
    let code := Ssc.sequenceTM Ssc.fillMachine (Ssc.trackMachine M)
    ∃ (steps : ℕ) (finish : Ssc.Cfg (27+(Ssc.trackStates q+1)) × ℤ),
      Ssc.Segment code lo hi (Turing.TM0.init (Ssc.queryTrack word),0) steps finish ∧
      Turing.TM0.step code finish.1=none ∧ Ssc.trackOutputAt finish.1 (Ssc.D1.record I (entry v args)) ∧
      (steps:ℝ)≤5*(n:ℝ)+4+2*((N:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ))) ∧
      ∀ j : ℤ, Ssc.cell finish (2*j)=Ssc.cell ((Turing.TM0.init word : Ssc.Cfg q),0) j := by
  let word := Ssc.D1.query I v args
  let n := word.length
  let N := I.s+(Ssc.D1.encode I).length+2
  let S := N^b
  let len := I.ell*I.prec
  let lo := min (-1:ℤ) (1-2*(S:ℤ))
  let hi := max (2*(n:ℤ)+1) (1+2*((S:ℤ)+len))
  let start := ((⟨Ssc.trackLive (0:Fin (q+1)),Ssc.filledTape word⟩ : Ssc.Cfg (Ssc.trackStates q)),(1:ℤ))
  obtain ⟨prepared,saved⟩ := ssc_tm_filled_agreement word q (-(S:ℤ)) ((S:ℤ)+len)
  obtain ⟨k,endSim,run,halt,out,bound,keep⟩ := ssc_d1_track_vertex M A b I entry evaluation v args arity 1 start prepared
  obtain ⟨fill,stopFill⟩ := ssc_tm_fill_track word (ssc_d1_query_format I v args positive).1
  have initRun := PairedVertexProof.widen fill (min_le_left _ (1-2*(S:ℤ))) (le_max_left _ (1+2*((S:ℤ)+len)))
  have evalRun := PairedVertexProof.widen run (min_le_right (-1:ℤ) _) (le_max_right (2*(n:ℤ)+1) _)
  obtain ⟨both,stops⟩ := ssc_tm_sequence Ssc.fillMachine (Ssc.trackMachine M) initRun stopFill evalRun
  let finish := Ssc.liftPos (Ssc.secondLabel 27) endSim
  refine ⟨5*n+3+1+k,finish,?_,stops halt,out,?_,?_⟩
  · exact both
  · let allowance := 2*((N:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ)))
    change (k:ℝ)≤allowance at bound
    change ((5*n+3+1+k:ℕ):ℝ)≤5*(n:ℝ)+4+allowance
    push_cast
    linarith only [bound]
  · intro j
    change Ssc.cell endSim (2*j)=_
    have same := keep (j-1)
    rw [show (1:ℤ)+2*(j-1)+1=2*j by ring] at same
    exact same.trans (saved j)
