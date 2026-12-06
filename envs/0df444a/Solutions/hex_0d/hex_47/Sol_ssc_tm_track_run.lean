-- Prove2me | solution 1 for ssc_tm_track_run
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:02.2194+00:00
-- url     : https://prove2.me/submissions/61446682-c3b9-4ad6-8d5a-bae3e8fd3af2

import Theorems.hex_d4.hex_bc.Thm_ssc_tm_track_step
namespace TrackRunProof

private theorem appendRun {q : ℕ} {M : Ssc.Machine q} {lo hi : ℤ} {t n : ℕ} {x y z : Ssc.Cfg q × ℤ}
    (first : Ssc.Segment M lo hi x t y) (rest : Ssc.Segment M lo hi y n z) :
    Ssc.Segment M lo hi x (t+n) z := by
  induction first with
  | stop _ _ => simpa using rest
  | cons inside step tail ih => simpa [Nat.succ_add] using Ssc.Segment.cons inside step (ih rest)

private theorem startBounds {q t : ℕ} {M : Ssc.Machine q} {lo hi : ℤ} {x y : Ssc.Cfg q × ℤ}
    (run : Ssc.Segment M lo hi x t y) : lo≤x.2 ∧ x.2≤hi := by cases run <;> assumption

private theorem halt {q : ℕ} {M : Ssc.Machine q} {base lo hi : ℤ}
    {x : Ssc.Cfg q × ℤ} {w : Ssc.Cfg (Ssc.trackStates q) × ℤ} (rel : Ssc.OnTrack base lo hi x w)
    (bound : lo≤x.2 ∧ x.2≤hi) (stop : Turing.TM0.step M x.1=none) :
    Turing.TM0.step (Ssc.trackMachine M) w.1=none := by
  have matchHead : w.1.Tape.head=x.1.Tape.head := by
    have align := rel.2.2 x.2 bound.1 bound.2
    simpa only [Ssc.cell,rel.2.1,sub_self,Turing.Tape.nth_zero] using align
  have noAction : M x.1.q x.1.Tape.head=none := by
    rcases x with ⟨⟨s,T⟩,z⟩
    cases act : M s T.head <;> simp_all [Turing.TM0.step]
  simp [Turing.TM0.step,rel.1,matchHead,noAction]

end TrackRunProof

theorem solution {q t : ℕ} (M : Ssc.Machine q) {base lo hi : ℤ} {x y : Ssc.Cfg q × ℤ}
    (run : Ssc.Segment M lo hi x t y) (start : Ssc.Cfg (Ssc.trackStates q) × ℤ)
    (prepared : Ssc.OnTrack base lo hi x start) :
    ∃ (n : ℕ) (finish : Ssc.Cfg (Ssc.trackStates q) × ℤ), t≤n ∧ n≤2*t ∧
      Ssc.Segment (Ssc.trackMachine M) (base+2*lo) (base+2*hi) start n finish ∧
      Ssc.OnTrack base lo hi y finish ∧
      (Turing.TM0.step M y.1=none → Turing.TM0.step (Ssc.trackMachine M) finish.1=none) ∧
      ∀ i : ℤ, Ssc.cell finish (base+2*i+1)=Ssc.cell start (base+2*i+1) := by
  induction run generalizing start with
  | stop x inside =>
    exact ⟨0,start,le_rfl,le_rfl,.stop _ (by rw [prepared.2.1]; omega),prepared,
      TrackRunProof.halt prepared inside,fun _ => rfl⟩
  | @cons x y z t inside action tail ih =>
    obtain ⟨n,next,positive,short,step,rel,keep⟩ := ssc_tm_track_step M start prepared inside action (TrackRunProof.startBounds tail)
    obtain ⟨k,finish,low,high,rest,last,stop,others⟩ := ih next rel
    exact ⟨n+k,finish,by omega,by omega,TrackRunProof.appendRun step rest,last,stop,fun i => (others i).trans (keep i)⟩
