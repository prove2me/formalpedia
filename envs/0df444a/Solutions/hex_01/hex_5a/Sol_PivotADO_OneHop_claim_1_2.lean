-- Prove2me | solution 1 for PivotADO.OneHop.claim_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:18:46.018689+00:00
-- url     : https://prove2.me/submissions/a2935cf9-0a47-4527-acb0-8e94aa14695b

import Definitions.hex_58.hex_a7.Def_PivotADO_OneHop_Charging

set_option autoImplicit false
open scoped Classical ENNReal

namespace PivotADO.OneHop.SolC12

open SimpleGraph PivotADO.OneHop

variable {V : Type*} {G : SimpleGraph V}

theorem detour {g : ℕ} (hcyc : ∀ (a : V) (w : G.Walk a a), w.IsCycle → g ≤ w.length)
    {x y : V} (hxy : G.Adj x y) (w : G.Walk x y) (hw : s(x, y) ∉ w.edges) :
    g ≤ w.length + 1 := by
  have hp := w.bypass_isPath
  have hc : (Walk.cons hxy.symm w.bypass).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hp, fun h => hw ?_⟩
    have := w.edges_bypass_subset_edges h
    rwa [Sym2.eq_swap] at this
  have h1 := hcyc _ _ hc
  simp only [Walk.length_cons] at h1
  have := w.length_bypass_le_length
  omega

theorem path_unique {g : ℕ} (hcyc : ∀ (a : V) (w : G.Walk a a), w.IsCycle → g ≤ w.length)
    {u v : V} (p q : G.Walk u v) (hp : p.IsPath) (hq : q.IsPath)
    (hlen : p.length + q.length < g) : p = q := by
  induction p with
  | nil => exact ((Walk.isPath_iff_eq_nil).1 hq).symm
  | @cons u a v h p' ih =>
    cases q with
    | nil => exact absurd ((Walk.isPath_iff_eq_nil).1 hp) (by simp)
    | @cons _ b _ h' q' =>
      by_cases hab : a = b
      · subst hab
        rw [ih q' hp.of_cons hq.of_cons (by simp only [Walk.length_cons] at hlen; omega)]
      · exfalso
        have hu1 : u ∉ p'.support := ((Walk.cons_isPath_iff h p').1 hp).2
        have hu2 : u ∉ q'.support := ((Walk.cons_isPath_iff h' q').1 hq).2
        have hd := detour hcyc h ((Walk.cons h' q').append p'.reverse) ?_
        · simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse] at hd hlen
          omega
        · intro hm
          simp only [Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, List.mem_append,
            List.mem_cons, List.mem_reverse] at hm
          rcases hm with (hm | hm) | hm
          · rcases Sym2.eq_iff.1 hm with ⟨_, h2⟩ | ⟨h1, h2⟩
            · exact hab h2
            · exact h.ne h2.symm
          · exact hu2 (q'.fst_mem_support_of_mem_edges hm)
          · exact hu1 (p'.fst_mem_support_of_mem_edges hm)

theorem trace {g : ℕ} (hcyc : ∀ (a : V) (w : G.Walk a a), w.IsCycle → g ≤ w.length)
    {x y : V} (π W : G.Walk x y) (hπ : π.IsPath)
    (hlen : π.length + W.length < g) : ∀ f ∈ π.edges, f ∈ W.edges := by
  induction π with
  | nil => simp
  | @cons x a y h π' ih =>
    intro f hf
    have hx : x ∉ π'.support := ((Walk.cons_isPath_iff h π').1 hπ).2
    have hπ' := hπ.of_cons
    simp only [Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · by_contra hW
      have hd := detour hcyc h (W.append π'.reverse) ?_
      · simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse] at hd hlen
        omega
      · intro hm
        simp only [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hm
        rcases hm with hm | hm
        · exact hW hm
        · exact hx (π'.fst_mem_support_of_mem_edges hm)
    · have := ih (Walk.cons h.symm W) hπ'
        (by simp only [Walk.length_cons] at hlen ⊢; omega) f hf
      simp only [Walk.edges_cons, List.mem_cons] at this
      rcases this with rfl | h2
      · exact absurd (π'.snd_mem_support_of_mem_edges hf) hx
      · exact h2

theorem path_isPath (P : PathSystem G) (x y : V) (h : G.Reachable x y) :
    (P.path x y h).IsPath := by
  apply Walk.isPath_of_length_eq_dist
  have := P.shortest x y h
  rw [← h.coe_dist_eq_edist] at this
  exact_mod_cast this

theorem aligned_of_mem {g : ℕ} (hcyc : ∀ (a : V) (w : G.Walk a a), w.IsCycle → g ≤ w.length)
    (P : PathSystem G) (t : ℕ) {x y p : V}
    (hxy : G.Reachable x y) (hxp : G.Reachable x p)
    (ht : t ≤ (P.path x y hxy).length)
    (hlen : (P.path x y hxy).length + (P.path x p hxp).length < g)
    {f : Sym2 V} (hf1 : f ∈ ((P.path x y hxy).drop t).edges)
    (hf2 : f ∈ (P.path x p hxp).edges) :
    Aligned P t x y p := by
  induction f using Sym2.ind with
  | _ a b =>
  have ha1 : a ∈ ((P.path x y hxy).drop t).support :=
    ((P.path x y hxy).drop t).fst_mem_support_of_mem_edges hf1
  have ha2 : a ∈ (P.path x p hxp).support := (P.path x p hxp).fst_mem_support_of_mem_edges hf2
  obtain ⟨m, hm, hml⟩ := Walk.mem_support_iff_exists_getVert.1 ha1
  rw [Walk.drop_getVert] at hm
  subst hm
  have hπp := path_isPath P x y hxy
  have hσp := path_isPath P x p hxp
  have hlt := (P.path x p hxp).length_takeUntil_le_length ha2
  have htl := (P.path x y hxy).take_length (t + m)
  have heq : (P.path x p hxp).takeUntil _ ha2 = (P.path x y hxy).take (t + m) :=
    path_unique hcyc _ _ (hσp.takeUntil _) (hπp.take _) (by rw [htl]; omega)
  have hlen2 : ((P.path x p hxp).takeUntil _ ha2).length = min (t + m) (P.path x y hxy).length := by
    rw [heq, htl]
  refine ⟨hxp, hxy, by omega, ht, ?_⟩
  have hs : (P.path x p hxp).support =
      ((P.path x y hxy).take (t + m)).support ++ ((P.path x p hxp).dropUntil _ ha2).support.tail := by
    rw [← heq, ← Walk.support_append, Walk.take_spec]
  rw [hs, Walk.support_take, List.take_append_of_le_length, List.take_take]
  · congr 1; omega
  · rw [List.length_take, Walk.length_support]; omega

end PivotADO.OneHop.SolC12

open PivotADO.OneHop PivotADO.OneHop.SolC12 SimpleGraph

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (d g r : ℕ) (k : ℝ)
    (hd : G.IsRegularOfDegree d) (hg : G.egirth = (g : ℕ∞)) (hd3 : 3 ≤ d)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (O : Oracle G r k) (P : PathSystem G)
    (hlarge : 2 * alignmentDepth d r + 1 ≤ pairDistance g k)
    (u v pu pv : V) (hna : NonAligned O P (pairDistance g k) (alignmentDepth d r) u v)
    (hrealizes : Realizes O u v pu pv) :
    ∃ (huv : G.Reachable u v) (hpp : G.Reachable pu pv),
      O.storage.graph.Adj pu pv ∧
      middleEdges P (pairDistance g k) (alignmentDepth d r) u v huv ≠ [] ∧
      ∀ e ∈ middleEdges P (pairDistance g k) (alignmentDepth d r) u v huv,
        e ∈ (P.path pu pv hpp).edges := by
  obtain ⟨huvne, hdist, hnu, hnv⟩ := hna
  obtain ⟨hpu, hpv, hwe⟩ := hrealizes
  generalize hcdef : pairDistance g k = c at *
  generalize htdef : alignmentDepth d r = t at *
  have hcyc : ∀ (a : V) (w : G.Walk a a), w.IsCycle → g ≤ w.length := fun a w hw => by
    have := SimpleGraph.egirth_le_length hw
    rw [hg] at this
    exact_mod_cast this
  have hdw : ∀ x y, distance G x y ≤ O.storage.weight x y := by
    intro x y
    unfold WeightedGraph.weight
    split_ifs with h1 h2
    · subst h1; simp [distance]
    · have := O.dominates x y h2
      unfold WeightedGraph.weight at this
      simpa [h1, h2] using this
    · exact le_top
  have hest : estimate O.storage O.pivots u v ≤ ENNReal.ofReal k * (c : ℝ≥0∞) := by
    have := (O.bounds u v).2
    rwa [distance, hdist, ENat.toENNReal_coe] at this
  have hwk : walkWeight O.storage u v pu pv ≤ ENNReal.ofReal k * (c : ℝ≥0∞) := hwe ▸ hest
  have hsum : distance G u pu + distance G pu pv + distance G pv v ≤
      ENNReal.ofReal k * (c : ℝ≥0∞) := by
    refine le_trans ?_ hwk
    unfold walkWeight
    gcongr <;> apply hdw
  have hfin : ENNReal.ofReal k * (c : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top c)
  have reach_of : ∀ x y, distance G x y ≠ ⊤ → G.Reachable x y := fun x y h => by
    rw [distance] at h
    exact edist_ne_top_iff_reachable.1 (ENat.toENNReal_ne_top.1 h)
  have hupu : G.Reachable u pu := reach_of _ _
    (ne_top_of_le_ne_top hfin (le_trans (le_self_add.trans le_self_add) hsum))
  have hpp : G.Reachable pu pv := reach_of _ _
    (ne_top_of_le_ne_top hfin (le_trans (le_add_self.trans le_self_add) hsum))
  have hpvv : G.Reachable pv v := reach_of _ _
    (ne_top_of_le_ne_top hfin (le_trans le_add_self hsum))
  have huv : G.Reachable u v := edist_ne_top_iff_reachable.1 (by rw [hdist]; exact ENat.natCast_ne_top c)
  have hdl : ∀ x y (h : G.Reachable x y), distance G x y = ((P.path x y h).length : ℝ≥0∞) := by
    intro x y h
    rw [distance, ← P.shortest x y h, ENat.toENNReal_coe]
  have hπlen : (P.path u v huv).length = c := by
    have := P.shortest u v huv
    rw [hdist] at this
    exact_mod_cast this
  rw [hdl u pu hupu, hdl pu pv hpp, hdl pv v hpvv] at hsum
  have hreal : ((P.path u pu hupu).length + (P.path pu pv hpp).length +
      (P.path pv v hpvv).length : ℝ) ≤ k * c := by
    have h2 := ENNReal.toReal_mono hfin hsum
    rw [← Nat.cast_add, ← Nat.cast_add, ENNReal.toReal_natCast] at h2
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ k),
      ENNReal.toReal_natCast] at h2
    exact_mod_cast h2
  have hc1 : 1 ≤ c := by omega
  have hfl : ⌊(g : ℝ) / (k + 1)⌋₊ = c + 1 := by
    rw [← hcdef] at hc1 ⊢
    unfold pairDistance at hc1 ⊢
    omega
  have hgc : ((c : ℝ) + 1) * (k + 1) ≤ g := by
    have h1 : ((c + 1 : ℕ) : ℝ) ≤ (g : ℝ) / (k + 1) := by
      rw [← hfl]
      exact Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (by linarith))
    push_cast at h1
    rwa [le_div_iff₀ (by linarith)] at h1
  have hlenR : ((P.path u pu hupu).length + (P.path pu pv hpp).length +
      (P.path pv v hpvv).length + c : ℝ) < g := by nlinarith
  have hlen : (P.path u pu hupu).length + (P.path pu pv hpp).length +
      (P.path pv v hpvv).length + c < g := by exact_mod_cast hlenR
  -- tracing
  have htr := trace hcyc (P.path u v huv)
    (((P.path u pu hupu).append (P.path pu pv hpp)).append (P.path pv v hpvv))
    (path_isPath P u v huv) (by simp only [Walk.length_append]; omega)
  have hmem : ∀ f ∈ middleEdges P c t u v huv, f ∈ (P.path pu pv hpp).edges := by
    intro f hf
    unfold middleEdges at hf
    have hfd : f ∈ ((P.path u v huv).drop t).edges := by
      rw [Walk.edges_drop]; exact List.mem_of_mem_take hf
    have hft : f ∈ (P.path u v huv).edges.take (c - t) := by
      have : c - 2 * t = (c - t) - t := by omega
      rw [this, ← List.drop_take] at hf
      exact List.mem_of_mem_drop hf
    have hfe : f ∈ (P.path u v huv).edges := List.mem_of_mem_take hft
    have hW := htr f hfe
    simp only [Walk.edges_append, List.mem_append] at hW
    rcases hW with (h1 | h2) | h3
    · exact absurd (aligned_of_mem hcyc P t huv hupu (by omega) (by omega) hfd h1)
        (hnu pu hpu)
    · exact h2
    · exfalso
      have hrev1 := P.reverse u v huv
      have hrev2 := P.reverse pv v hpvv
      have hfd' : f ∈ ((P.path v u huv.symm).drop t).edges := by
        rw [Walk.edges_drop, hrev1, Walk.edges_reverse, List.drop_reverse, Walk.length_edges,
          List.mem_reverse, hπlen]
        exact hft
      have hf3 : f ∈ (P.path v pv hpvv.symm).edges := by
        rw [hrev2, Walk.edges_reverse, List.mem_reverse]; exact h3
      have hl1 : (P.path v u huv.symm).length = c := by
        rw [hrev1, Walk.length_reverse, hπlen]
      have hl2 : (P.path v pv hpvv.symm).length = (P.path pv v hpvv).length := by
        rw [hrev2, Walk.length_reverse]
      exact hnv pv hpv (aligned_of_mem hcyc P t huv.symm hpvv.symm (by omega) (by omega) hfd' hf3)
  have hne : middleEdges P c t u v huv ≠ [] := by
    intro h
    have := congrArg List.length h
    unfold middleEdges at this
    simp only [List.length_take, List.length_drop, Walk.length_edges, hπlen,
      List.length_nil] at this
    omega
  refine ⟨huv, hpp, ?_, hne, hmem⟩
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hne
  have hfm := hmem f hf
  have hneq : pu ≠ pv := by
    rintro rfl
    have hl : (P.path pu pu hpp).length = 0 := by
      have := P.shortest pu pu hpp
      rw [SimpleGraph.edist_self] at this
      exact_mod_cast this
    have := List.length_pos_of_mem hfm
    rw [Walk.length_edges, hl] at this
    omega
  have hwfin : O.storage.weight pu pv ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin (le_trans ?_ hwk)
    unfold walkWeight
    exact le_add_self.trans le_self_add
  unfold WeightedGraph.weight at hwfin
  split_ifs at hwfin with h1 h2
  · exact absurd h1 hneq
  · exact h2
  · exact absurd rfl hwfin
