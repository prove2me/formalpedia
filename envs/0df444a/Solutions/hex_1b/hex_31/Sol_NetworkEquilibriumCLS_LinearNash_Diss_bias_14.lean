-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Diss.bias_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:01:49.349418+00:00
-- url     : https://prove2.me/submissions/5f8ea9c9-8cd4-423a-a012-ab68bc1b0592

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors

namespace KGAux
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

def bF (c : ℕ → Bool) (v : ℕ) (g : Gadget) : List (Bool × ℕ) :=
  (g.outs.filter (fun rv => rv.2 == v)).map (fun rv =>
    (!(if (g.wires (g.inputs.map (BNet.blk c))).getD rv.1 false then c 0 else !c 0), g.scale))

theorem bF_nil (c : ℕ → Bool) (v : ℕ) (g : Gadget) (h : ∀ rv ∈ g.outs, rv.2 ≠ v) : bF c v g = [] := by
  unfold bF
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro rv hr
  simpa using h rv hr

theorem fam_nil (c : ℕ → Bool) (v s : ℕ) (F : List Gadget) (h : ∀ g ∈ F, ∀ rv ∈ g.outs, rv.2 ≠ v) :
    (withScale s F).flatMap (bF c v) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro g hg
  simp only [withScale, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  exact bF_nil c v _ (h g0 hg0)

theorem biasNbr_dissNet (D : NorCkt) (c : ℕ → Bool) (v : ℕ) :
    (dissNet D).biasNbr c v =
      (withScale (b8 D) (gad8 D)).flatMap (bF c v) ++ (withScale (b9 D) [gad9 D 0, gad9 D 1]).flatMap (bF c v) ++
      (withScale (b10 D) [gad10 D]).flatMap (bF c v) ++ (withScale (b12 D) (gad12 D)).flatMap (bF c v) ++
      (withScale (b13 D) (gad13 D)).flatMap (bF c v) ++ (withScale (b14 D) (gad14 D)).flatMap (bF c v) ++
      (withScale b15 (gad15 D)).flatMap (bF c v) := by
  simp only [BNet.biasNbr, dissNet, List.flatMap_append]
  rfl

theorem range_single {α : Type} (n t0 : ℕ) (f : ℕ → List α) (h0 : t0 < n)
    (h : ∀ t < n, t ≠ t0 → f t = []) : (List.range n).flatMap f = f t0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hn : t0 = n
    · subst hn
      have : (List.range t0).flatMap f = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro t ht
        rw [List.mem_range] at ht
        exact h t (by omega) (by omega)
      simp [this]
    · rw [ih (by omega) (fun t ht hne => h t (by omega) hne)]
      simp [h n (by omega) (Ne.symm hn)]

theorem tgt (c : ℕ → Bool) (h01 : c 0 ≠ c 1) (w : Bool) :
    (!(if w then c 0 else !c 0)) = rawCol c (!w) := by
  have : c 1 = !c 0 := by cases h : c 0 <;> cases h' : c 1 <;> simp_all
  cases w <;> simp [rawCol, this]

theorem blk_col (c : ℕ → Bool) (h01 : c 0 ≠ c 1) (u : ℕ) : rawCol c (BNet.blk c u) = c u := by
  have : c 1 = !c 0 := by cases h : c 0 <;> cases h' : c 1 <;> simp_all
  unfold rawCol BNet.blk
  cases h : c u <;> cases h' : c 0 <;> simp_all

theorem fam2 (c : ℕ → Bool) (v s n : ℕ) (G : ℕ → ℕ → Gadget) :
    (withScale s ([0, 1].flatMap fun κ => (List.range n).map (G κ))).flatMap (bF c v) =
      (List.range n).flatMap (fun t => bF c v {G 0 t with scale := s}) ++
      (List.range n).flatMap (fun t => bF c v {G 1 t with scale := s}) := by
  simp [withScale, List.flatMap_map, List.flatMap_append, Function.comp_def]

theorem outs8 (D : NorCkt) : ∀ g ∈ gad8 D, ∀ rv ∈ g.outs, ∃ κ < 2, ∃ t < D.n, rv.2 = vx D κ (t + 1) := by
  intro g hg rv hr
  simp only [gad8, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp [copyGad] at hr <;> subst hr
  · exact ⟨0, by omega, t, ht, rfl⟩
  · exact ⟨1, by omega, t, ht, rfl⟩

theorem outs15 (D : NorCkt) : ∀ g ∈ gad15 D, ∀ rv ∈ g.outs, ∃ κ < 2, ∃ t < D.N, rv.2 = vg D κ (t + 1) 0 := by
  intro g hg rv hr
  simp only [gad15, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp at hr <;> subst hr
  · exact ⟨0, by omega, t, ht, rfl⟩
  · exact ⟨1, by omega, t, ht, rfl⟩

theorem outs9 (D : NorCkt) : ∀ g ∈ [gad9 D 0, gad9 D 1], ∀ rv ∈ g.outs, ∃ κ < 2, ∃ j < 2 * D.N + 2,
    rv.2 = vy D κ j ∨ rv.2 = vz D κ j := by
  intro g hg rv hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp [gad9] at hr
  · rcases hr with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact ⟨0, by omega, j, hj, Or.inl rfl⟩
    · exact ⟨0, by omega, j, hj, Or.inr rfl⟩
  · rcases hr with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact ⟨1, by omega, j, hj, Or.inl rfl⟩
    · exact ⟨1, by omega, j, hj, Or.inr rfl⟩

theorem outs10 (D : NorCkt) : ∀ g ∈ [gad10 D], ∀ rv ∈ g.outs, rv.2 = vU 0 ∨ rv.2 = vU 1 := by
  intro g hg rv hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp [gad10] at hr
  rcases hr with rfl | rfl <;> simp

theorem outs12 (D : NorCkt) : ∀ g ∈ gad12 D, ∀ rv ∈ g.outs, ∃ κ < 2, ∃ t < D.N,
    ∃ s ∈ [1, 2, 6, 7, 5, 23, 24, 26, 3, 4, 8, 21, 22, 25, 27, 28], rv.2 = vg D κ (t + 1) s := by
  intro g hg rv hr
  simp only [gad12, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp only [copyGad, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  · refine ⟨0, by omega, t, ht, ?_⟩
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · refine ⟨1, by omega, t, ht, ?_⟩
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

theorem outs13 (D : NorCkt) : ∀ g ∈ gad13 D, ∀ rv ∈ g.outs, ∃ κ < 2, ∃ t < D.N,
    ∃ j, 1 ≤ j ∧ j ≤ 12 ∧ rv.2 = vg D κ (t + 1) (8 + j) := by
  intro g hg rv hr
  simp only [gad13, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  · refine ⟨0, by omega, t, ht, ?_⟩
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
    exacts [⟨1, by omega, by omega, rfl⟩, ⟨2, by omega, by omega, rfl⟩, ⟨3, by omega, by omega, rfl⟩,
      ⟨4, by omega, by omega, rfl⟩, ⟨5, by omega, by omega, rfl⟩, ⟨6, by omega, by omega, rfl⟩,
      ⟨7, by omega, by omega, rfl⟩, ⟨8, by omega, by omega, rfl⟩, ⟨9, by omega, by omega, rfl⟩,
      ⟨10, by omega, by omega, rfl⟩, ⟨11, by omega, by omega, rfl⟩, ⟨12, by omega, by omega, rfl⟩]
  · refine ⟨1, by omega, t, ht, ?_⟩
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
    exacts [⟨1, by omega, by omega, rfl⟩, ⟨2, by omega, by omega, rfl⟩, ⟨3, by omega, by omega, rfl⟩,
      ⟨4, by omega, by omega, rfl⟩, ⟨5, by omega, by omega, rfl⟩, ⟨6, by omega, by omega, rfl⟩,
      ⟨7, by omega, by omega, rfl⟩, ⟨8, by omega, by omega, rfl⟩, ⟨9, by omega, by omega, rfl⟩,
      ⟨10, by omega, by omega, rfl⟩, ⟨11, by omega, by omega, rfl⟩, ⟨12, by omega, by omega, rfl⟩]

theorem outs14 (D : NorCkt) : ∀ g ∈ gad14 D, ∀ rv ∈ g.outs, ∃ κ < 2, ∃ i, 1 ≤ i ∧ i ≤ D.m ∧
    ∃ j, 13 ≤ j ∧ j ≤ 16 ∧ rv.2 = vu D κ i j := by
  intro g hg rv hr
  simp only [gad14, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · refine ⟨0, by omega, ?_⟩
    split_ifs at hr with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [⟨t + 1, by omega, h, 14, by omega, by omega, rfl⟩, ⟨t + 1, by omega, h, 13, by omega, by omega, rfl⟩]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [⟨t + 1 - D.m, by omega, by omega, 15, by omega, by omega, rfl⟩,
        ⟨t + 1 - D.m, by omega, by omega, 16, by omega, by omega, rfl⟩]
  · refine ⟨1, by omega, ?_⟩
    split_ifs at hr with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [⟨t + 1, by omega, h, 14, by omega, by omega, rfl⟩, ⟨t + 1, by omega, h, 13, by omega, by omega, rfl⟩]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [⟨t + 1 - D.m, by omega, by omega, 15, by omega, by omega, rfl⟩,
        ⟨t + 1 - D.m, by omega, by omega, 16, by omega, by omega, rfl⟩]

theorem nil8 (D : NorCkt) (c : ℕ → Bool) (v s : ℕ) (h : ∀ κ < 2, ∀ t < D.n, vx D κ (t + 1) ≠ v) :
    (withScale s (gad8 D)).flatMap (bF c v) = [] :=
  fam_nil c v s _ (fun g hg rv hr => by
    obtain ⟨κ, hκ, t, ht, he⟩ := outs8 D g hg rv hr
    rw [he]; exact h κ hκ t ht)

theorem nil9 (D : NorCkt) (c : ℕ → Bool) (v s : ℕ) (h : ∀ κ < 2, ∀ j < 2 * D.N + 2, vy D κ j ≠ v ∧ vz D κ j ≠ v) :
    (withScale s [gad9 D 0, gad9 D 1]).flatMap (bF c v) = [] :=
  fam_nil c v s _ (fun g hg rv hr => by
    obtain ⟨κ, hκ, j, hj, he⟩ := outs9 D g hg rv hr
    rcases he with he | he <;> rw [he]
    exacts [(h κ hκ j hj).1, (h κ hκ j hj).2])

theorem nil10 (D : NorCkt) (c : ℕ → Bool) (v s : ℕ) (h : vU 0 ≠ v ∧ vU 1 ≠ v) :
    (withScale s [gad10 D]).flatMap (bF c v) = [] :=
  fam_nil c v s _ (fun g hg rv hr => by
    rcases outs10 D g hg rv hr with he | he <;> rw [he]
    exacts [h.1, h.2])

theorem nil12 (D : NorCkt) (c : ℕ → Bool) (v s : ℕ)
    (h : ∀ κ < 2, ∀ t < D.N, ∀ s ∈ [1, 2, 6, 7, 5, 23, 24, 26, 3, 4, 8, 21, 22, 25, 27, 28], vg D κ (t + 1) s ≠ v) :
    (withScale s (gad12 D)).flatMap (bF c v) = [] :=
  fam_nil c v s _ (fun g hg rv hr => by
    obtain ⟨κ, hκ, t, ht, s, hs, he⟩ := outs12 D g hg rv hr
    rw [he]; exact h κ hκ t ht s hs)

theorem nil13 (D : NorCkt) (c : ℕ → Bool) (v s : ℕ)
    (h : ∀ κ < 2, ∀ t < D.N, ∀ j, 1 ≤ j → j ≤ 12 → vg D κ (t + 1) (8 + j) ≠ v) :
    (withScale s (gad13 D)).flatMap (bF c v) = [] :=
  fam_nil c v s _ (fun g hg rv hr => by
    obtain ⟨κ, hκ, t, ht, j, hj1, hj2, he⟩ := outs13 D g hg rv hr
    rw [he]; exact h κ hκ t ht j hj1 hj2)

theorem nil14 (D : NorCkt) (c : ℕ → Bool) (v s : ℕ)
    (h : ∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.m → ∀ j, 13 ≤ j → j ≤ 16 → vu D κ i j ≠ v) :
    (withScale s (gad14 D)).flatMap (bF c v) = [] :=
  fam_nil c v s _ (fun g hg rv hr => by
    obtain ⟨κ, hκ, i, hi1, hi2, j, hj1, hj2, he⟩ := outs14 D g hg rv hr
    rw [he]; exact h κ hκ i hi1 hi2 j hj1 hj2)

theorem nil15 (D : NorCkt) (c : ℕ → Bool) (v s : ℕ) (h : ∀ κ < 2, ∀ t < D.N, vg D κ (t + 1) 0 ≠ v) :
    (withScale s (gad15 D)).flatMap (bF c v) = [] :=
  fam_nil c v s _ (fun g hg rv hr => by
    obtain ⟨κ, hκ, t, ht, he⟩ := outs15 D g hg rv hr
    rw [he]; exact h κ hκ t ht)

theorem two_cases (κ : ℕ) (h : κ < 2) : κ = 0 ∨ κ = 1 := by omega

theorem bF_copy (c : ℕ → Bool) (h01 : c 0 ≠ c 1) (v src : ℕ) (same opp : List ℕ) (s : ℕ) :
    bF c v {copyGad src same opp with scale := s} =
      (same.filter (· == v)).map (fun _ => (rawCol c (BNet.blk c src), s)) ++
      (opp.filter (· == v)).map (fun _ => (rawCol c (!BNet.blk c src), s)) := by
  have hw : ∀ (g : Gadget) (b : Bool), g.gates = [(0, 0), (1, 1)] → g.wires [b] = [b, !b, b] := by
    intro g b hg; unfold Gadget.wires; rw [hg]; cases b <;> rfl
  unfold bF
  simp only [copyGad, List.filter_append, List.map_append, List.filter_map, List.map_map, List.map_cons, List.map_nil]
  rw [hw _ _ rfl]
  congr 1
  · apply List.map_congr_left
    intro u _
    simp [tgt c h01]
  · apply List.map_congr_left
    intro u _
    simp [tgt c h01]

theorem copy_outs (src : ℕ) (same opp : List ℕ) (s : ℕ) (rv : ℕ × ℕ)
    (h : rv ∈ ({copyGad src same opp with scale := s} : Gadget).outs) : rv.2 ∈ same ∨ rv.2 ∈ opp := by
  simp only [copyGad, List.mem_append, List.mem_map] at h
  rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · exact Or.inl hu
  · exact Or.inr hu

theorem vg_beq (D : NorCkt) (κ i a b : ℕ) : (vg D κ i a == vg D κ i b) = (a == b) := by
  unfold vg
  by_cases h : a = b
  · subst h; simp
  · have : (base D κ + D.n + 29 * (i - 1) + a == base D κ + D.n + 29 * (i - 1) + b) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; omega
    rw [this]; simp [h]

theorem vg_ne (D : NorCkt) (κ κ' a b s t : ℕ) (hκ : κ < 2) (hκ' : κ' < 2) (ha : a < D.N) (hb : b < D.N)
    (hs : s < 29) (ht : t < 29) (h : κ ≠ κ' ∨ a ≠ b ∨ s ≠ t) : vg D κ (a + 1) s ≠ vg D κ' (b + 1) t := by
  rcases two_cases κ hκ with rfl | rfl <;> rcases two_cases κ' hκ' with rfl | rfl <;>
    simp only [vg, base, blkSize] <;> omega

theorem bF_unfold (c : ℕ → Bool) (v s : ℕ) (g : Gadget) :
    bF c v {g with scale := s} = (g.outs.filter (fun rv => rv.2 == v)).map (fun rv =>
      (!(if (g.wires (g.inputs.map (BNet.blk c))).getD rv.1 false then c 0 else !c 0), s)) := rfl

theorem filter_range_eq (n j0 : ℕ) (h : j0 < n) : (List.range n).filter (· == j0) = [j0] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hn : j0 = n
    · subst hn
      have : (List.range j0).filter (· == j0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        rw [List.mem_range] at ht
        simp only [beq_iff_eq]; omega
      rw [this]; simp
    · rw [ih (by omega)]
      have : (n == j0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
      simp [List.filter_cons, this]

end KGAux

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss KGAux

def KGAux.G14 (D : NorCkt) (κ t : ℕ) : Gadget :=
  let i := t + 1
  let ins := [vy D κ (2 * i - 1), vg D κ i 1, vg D κ i 2]
  if i ≤ D.m then
    ⟨ins, [(0, 0), (1, 1), (2, 2), (4, 5), (6, 6), (3, 7), (8, 8)],
      [(9, vu D κ i 14), (8, vu D κ i 13)], 1⟩
  else
    ⟨ins, [(0, 0), (1, 1), (2, 2), (4, 5), (6, 6), (3, 6), (8, 8)],
      [(9, vu D κ (i - D.m) 15), (8, vu D κ (i - D.m) 16)], 1⟩

theorem KGAux.outs14' (D : NorCkt) (κ t s : ℕ) (rv : ℕ × ℕ) (h : rv ∈ ({KGAux.G14 D κ t with scale := s} : Gadget).outs) :
    (t + 1 ≤ D.m ∧ (rv.2 = vu D κ (t + 1) 14 ∨ rv.2 = vu D κ (t + 1) 13)) ∨
    (¬ t + 1 ≤ D.m ∧ (rv.2 = vu D κ (t + 1 - D.m) 15 ∨ rv.2 = vu D κ (t + 1 - D.m) 16)) := by
  unfold KGAux.G14 at h
  dsimp only at h
  split_ifs at h with hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [hc]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [hc]

theorem KGAux.red14 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ : ℕ) (hκ : κ < 2) (i0 : ℕ) (hi : i0 < D.m)
    (j : ℕ) (hj1 : 13 ≤ j) (hj2 : j ≤ 16) (t0 : ℕ) (ht0 : (j ≤ 14 ∧ t0 = i0) ∨ (14 < j ∧ t0 = D.m + i0)) :
    (dissNet D).biasNbr c (vu D κ (i0 + 1) j) =
      bF c (vu D κ (i0 + 1) j) {KGAux.G14 D κ t0 with scale := b14 D} := by
  have hW1 := hW.1
  rw [biasNbr_dissNet,
    nil8 D c _ _ (by
      intro κ' hκ' t ht
      rcases two_cases κ hκ with rfl | rfl <;> rcases two_cases κ' hκ' with rfl | rfl <;>
        simp only [vx, vu, base, blkSize] <;> omega),
    nil9 D c _ _ (by
      intro κ' hκ' t ht
      rcases two_cases κ hκ with rfl | rfl <;> rcases two_cases κ' hκ' with rfl | rfl <;>
        simp only [vy, vz, vu, base, blkSize] <;> omega),
    nil10 D c _ _ (by
      rcases two_cases κ hκ with rfl | rfl <;> simp only [vU, vu, base, blkSize] <;> omega),
    nil12 D c _ _ (by
      intro κ' hκ' t ht s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      have hs29 : s < 29 := by omega
      rcases two_cases κ hκ with rfl | rfl <;> rcases two_cases κ' hκ' with rfl | rfl <;>
        simp only [vg, vu, base, blkSize] <;> omega),
    nil13 D c _ _ (by
      intro κ' hκ' t ht j hj1 hj2
      rcases two_cases κ hκ with rfl | rfl <;> rcases two_cases κ' hκ' with rfl | rfl <;>
        simp only [vg, vu, base, blkSize] <;> omega),
    nil15 D c _ _ (by
      intro κ' hκ' t ht
      rcases two_cases κ hκ with rfl | rfl <;> rcases two_cases κ' hκ' with rfl | rfl <;>
        simp only [vg, vu, base, blkSize] <;> omega)]
  simp only [List.nil_append, List.append_nil]
  rw [show gad14 D = [0, 1].flatMap (fun κ => (List.range (2 * D.m)).map (KGAux.G14 D κ)) from rfl, fam2]
  have other : ∀ κ' t', κ' < 2 → (κ' ≠ κ ∨ t' ≠ t0) → t' < 2 * D.m →
      bF c (vu D κ (i0 + 1) j) {KGAux.G14 D κ' t' with scale := b14 D} = [] := by
    intro κ' t' hκ' hne ht'
    apply bF_nil
    intro rv hr
    have h := KGAux.outs14' D κ' t' _ rv hr
    rcases two_cases κ hκ with rfl | rfl <;> rcases two_cases κ' hκ' with rfl | rfl <;>
      simp only [vu, base, blkSize] at h ⊢ <;> omega
  have ht0' : t0 < 2 * D.m := by omega
  rcases two_cases κ hκ with rfl | rfl
  · rw [range_single _ t0 _ ht0' (fun t' ht' hne => other 0 t' (by omega) (Or.inr hne) ht'),
      List.flatMap_eq_nil_iff.2 (fun t' ht' => other 1 t' (by omega) (Or.inl (by omega)) (List.mem_range.1 ht')),
      List.append_nil]
  · rw [List.flatMap_eq_nil_iff.2 (fun t' ht' => other 0 t' (by omega) (Or.inl (by omega)) (List.mem_range.1 ht')),
      range_single _ t0 _ ht0' (fun t' ht' hne => other 1 t' (by omega) (Or.inr hne) ht'), List.nil_append]

theorem KGAux.vu_beq (D : NorCkt) (κ i a b : ℕ) (ha : 13 ≤ a) (hb : 13 ≤ b) :
    (vu D κ i a == vu D κ i b) = (a == b) := by
  unfold vu
  by_cases h : a = b
  · subst h; simp
  · have : (base D κ + D.n + 29 * D.N + 4 * (i - 1) + (a - 13) ==
        base D κ + D.n + 29 * D.N + 4 * (i - 1) + (b - 13)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; omega
    rw [this]; simp [h]

theorem solution (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (h01 : c 0 ≠ c 1) :
    ∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.m →
      (dissNet D).biasNbr c (vu D κ i 14) =
        [(rawCol c (BNet.blk c (vy D κ (2 * i - 1)) && BNet.blk c (vg D κ i 1) && BNet.blk c (vg D κ i 2)), b14 D)] ∧
      (dissNet D).biasNbr c (vu D κ i 13) =
        [(rawCol c (!(BNet.blk c (vy D κ (2 * i - 1)) && BNet.blk c (vg D κ i 1) && BNet.blk c (vg D κ i 2))), b14 D)] ∧
      (dissNet D).biasNbr c (vu D κ i 15) =
        [(rawCol c (BNet.blk c (vy D κ (2 * (D.m + i) - 1)) &&
          !(BNet.blk c (vg D κ (D.m + i) 1) && BNet.blk c (vg D κ (D.m + i) 2))), b14 D)] ∧
      (dissNet D).biasNbr c (vu D κ i 16) =
        [(rawCol c (!(BNet.blk c (vy D κ (2 * (D.m + i) - 1)) &&
          !(BNet.blk c (vg D κ (D.m + i) 1) && BNet.blk c (vg D κ (D.m + i) 2)))), b14 D)] := by
  intro κ hκ i hi1 hi2
  obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
  have h1 : c 1 = !c 0 := by cases h : c 0 <;> cases h' : c 1 <;> simp_all
  have hA : KGAux.G14 D κ i0 = ⟨[vy D κ (2 * (i0 + 1) - 1), vg D κ (i0 + 1) 1, vg D κ (i0 + 1) 2],
      [(0, 0), (1, 1), (2, 2), (4, 5), (6, 6), (3, 7), (8, 8)],
      [(9, vu D κ (i0 + 1) 14), (8, vu D κ (i0 + 1) 13)], 1⟩ := by
    unfold KGAux.G14; dsimp only; rw [if_pos (by omega)]
  have hB : KGAux.G14 D κ (D.m + i0) = ⟨[vy D κ (2 * (D.m + (i0 + 1)) - 1), vg D κ (D.m + (i0 + 1)) 1,
      vg D κ (D.m + (i0 + 1)) 2],
      [(0, 0), (1, 1), (2, 2), (4, 5), (6, 6), (3, 6), (8, 8)],
      [(9, vu D κ (i0 + 1) 15), (8, vu D κ (i0 + 1) 16)], 1⟩ := by
    unfold KGAux.G14; dsimp only; rw [if_neg (by omega), show D.m + i0 + 1 - D.m = i0 + 1 by omega]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [KGAux.red14 D hW c κ hκ i0 (by omega) 14 (by omega) (by omega) i0 (Or.inl ⟨by omega, rfl⟩), hA]
    unfold bF
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, beq_self_eq_true,
      KGAux.vu_beq D κ (i0 + 1) 13 14 (by omega) (by omega), Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      rawCol, h1, List.cons.injEq, and_true, Prod.mk.injEq]
    generalize BNet.blk c (vy D κ (2 * (i0 + 1) - 1)) = Y
    generalize BNet.blk c (vg D κ (i0 + 1) 1) = A
    generalize BNet.blk c (vg D κ (i0 + 1) 2) = B
    cases Y <;> cases A <;> cases B <;> cases c 0 <;> rfl
  · rw [KGAux.red14 D hW c κ hκ i0 (by omega) 13 (by omega) (by omega) i0 (Or.inl ⟨by omega, rfl⟩), hA]
    unfold bF
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, beq_self_eq_true,
      KGAux.vu_beq D κ (i0 + 1) 14 13 (by omega) (by omega), Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      rawCol, h1, List.cons.injEq, and_true, Prod.mk.injEq]
    generalize BNet.blk c (vy D κ (2 * (i0 + 1) - 1)) = Y
    generalize BNet.blk c (vg D κ (i0 + 1) 1) = A
    generalize BNet.blk c (vg D κ (i0 + 1) 2) = B
    cases Y <;> cases A <;> cases B <;> cases c 0 <;> rfl
  · rw [KGAux.red14 D hW c κ hκ i0 (by omega) 15 (by omega) (by omega) (D.m + i0) (Or.inr ⟨by omega, rfl⟩), hB]
    unfold bF
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, beq_self_eq_true,
      KGAux.vu_beq D κ (i0 + 1) 16 15 (by omega) (by omega), Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      rawCol, h1, List.cons.injEq, and_true, Prod.mk.injEq]
    generalize BNet.blk c (vy D κ (2 * (D.m + (i0 + 1)) - 1)) = Y
    generalize BNet.blk c (vg D κ (D.m + (i0 + 1)) 1) = A
    generalize BNet.blk c (vg D κ (D.m + (i0 + 1)) 2) = B
    cases Y <;> cases A <;> cases B <;> cases c 0 <;> rfl
  · rw [KGAux.red14 D hW c κ hκ i0 (by omega) 16 (by omega) (by omega) (D.m + i0) (Or.inr ⟨by omega, rfl⟩), hB]
    unfold bF
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, beq_self_eq_true,
      KGAux.vu_beq D κ (i0 + 1) 15 16 (by omega) (by omega), Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      rawCol, h1, List.cons.injEq, and_true, Prod.mk.injEq]
    generalize BNet.blk c (vy D κ (2 * (D.m + (i0 + 1)) - 1)) = Y
    generalize BNet.blk c (vg D κ (D.m + (i0 + 1)) 1) = A
    generalize BNet.blk c (vg D κ (D.m + (i0 + 1)) 2) = B
    cases Y <;> cases A <;> cases B <;> cases c 0 <;> rfl
