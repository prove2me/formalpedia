-- Prove2me | solution 1 for SunflowerBehrendV2.nodup_append_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:54:34.903686+00:00
-- url     : https://prove2.me/submissions/7d676f4f-0abe-454a-94d1-f84467077fd8

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {A B : List Nat} (hA : NoDup A) (hB : NoDup B)
    (hdisj : ∀ x ∈ A, x ∉ B) : NoDup (A ++ B) := by
  induction A with
  | nil => simpa using hB
  | cons a rest ih =>
      simp only [List.cons_append, NoDup]
      refine ⟨?_, ih hA.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hA.1 h1
      · exact hdisj a (List.mem_cons_self ..) h2
