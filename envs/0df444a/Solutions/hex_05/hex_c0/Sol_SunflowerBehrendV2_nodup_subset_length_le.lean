-- Prove2me | solution 1 for SunflowerBehrendV2.nodup_subset_length_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:54:51.588577+00:00
-- url     : https://prove2.me/submissions/cfbf9dba-2bdb-486b-b0cf-07544ff4ce25

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {A B : List Nat} (hA : NoDup A) (hsub : ∀ x ∈ A, x ∈ B) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a rest ih =>
      have ha_B : a ∈ B := hsub a (List.mem_cons_self ..)
      -- Remove a from B via filter (x != a)
      let B' := B.filter (fun x => decide (x ≠ a))
      have hsub' : ∀ x ∈ rest, x ∈ B' := by
        intro x hx
        have hxa : x ≠ a := fun heq => hA.1 (heq ▸ hx)
        exact List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem a hx), decide_eq_true hxa⟩
      have hrec := ih hA.2 hsub'
      have hB'_lt : B'.length < B.length := by
        have hlen_lt : ∀ (L : List Nat), a ∈ L → (L.filter (fun x => decide (x ≠ a))).length < L.length := by
          intro L hmem
          induction L with
          | nil => cases hmem
          | cons y ys ihy =>
              simp only [List.filter_cons, List.length_cons]
              rcases List.mem_cons.mp hmem with rfl | hys
              · have hne_self : ¬ (a ≠ a) := fun h => h rfl
                simp only [decide_eq_false hne_self, Bool.false_eq_true, ite_false]
                have hle := List.length_filter_le (fun x => decide (x ≠ a)) ys
                omega
              · have hlt := ihy hys
                by_cases hy : y ≠ a
                · simp only [decide_eq_true hy, ite_true, List.length_cons]; omega
                · simp only [decide_eq_false hy, Bool.false_eq_true, ite_false]; omega
        exact hlen_lt B ha_B
      simp only [List.length_cons]
      omega
