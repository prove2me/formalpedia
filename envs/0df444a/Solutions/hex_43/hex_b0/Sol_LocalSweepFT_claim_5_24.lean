-- Prove2me | solution 1 for LocalSweepFT.claim_5_24
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T07:53:44.939688+00:00
-- url     : https://prove2.me/submissions/05353bd1-5a78-492f-a720-231faa5a59f3

import Mathlib
import Definitions.hex_01.hex_33.Def_LocalSweepFT_SpaceTimeGraph

set_option autoImplicit false

namespace LS524
open LocalSweepFT

variable {V : Type} (G : SpaceTimeGraph V)

lemma reach_closed {W : Type} {H : SimpleGraph W} (P : W → Prop)
    (hs : ∀ x y, H.Adj x y → P x → P y) {x y : W} (h : H.Reachable x y) (hx : P x) : P y := by
  obtain ⟨p⟩ := h
  revert hx
  induction p with
  | nil => exact id
  | cons h p ih => exact fun hx => ih (hs _ _ h hx)

lemma mem_hist_self (a : V) : a ∈ G.hist a := ⟨le_refl _, SimpleGraph.Reachable.refl _⟩

lemma hist_mono {a b : V} (ha : a ∈ G.hist b) : G.hist a ⊆ G.hist b := by
  intro x hxa
  obtain ⟨hx, r⟩ := hxa
  obtain ⟨haT, ra⟩ := ha
  refine ⟨hx.trans haT, ?_⟩
  have hle : {y | G.T y ≤ G.T a} ≤ {y | G.T y ≤ G.T b} := fun y hy => le_trans hy haT
  exact (r.map (SimpleGraph.induceHomOfLE G.A hle).toHom).trans ra

lemma hist_step {a x y : V} (hx : x ∈ G.hist a) (hadj : G.A.Adj x y) (hy : G.T y ≤ G.T a) :
    y ∈ G.hist a := by
  obtain ⟨hx', r⟩ := hx
  refine ⟨hy, ?_⟩
  have h : (G.A.induce {z | G.T z ≤ G.T a}).Adj ⟨y, hy⟩ ⟨x, hx'⟩ := hadj.symm
  exact h.reachable.trans r

lemma hist_eq' (t : ℕ) (u : V) (hu : G.T u = t) :
    G.hist u = {x | ∃ hx : G.T x ≤ t,
      (G.A.induce {y | G.T y ≤ t}).Reachable ⟨x, hx⟩ ⟨u, hu.le⟩} := by
  subst hu; rfl

lemma hist_eq_of_mem {x a : V} (hx : x ∈ G.hist a) (ht : G.T x = G.T a) :
    G.hist x = G.hist a := by
  apply Set.Subset.antisymm (hist_mono G hx)
  apply hist_mono
  obtain ⟨hx', r⟩ := hx
  rw [hist_eq' G (G.T a) x ht]
  exact ⟨le_refl _, r.symm⟩

lemma mem_slice_self (a : V) : a ∈ G.slice a := rfl

lemma slice_sub_hist {a v : V} (hv : v ∈ G.slice a) : v ∈ G.hist a := by
  have : G.hist v = G.hist a := hv
  rw [← this]; exact mem_hist_self G v

lemma time_eq {a v : V} (hv : v ∈ G.slice a) : G.T v = G.T a := by
  have h1 := (slice_sub_hist G hv).1
  have h2 : a ∈ G.hist v := by
    have : G.hist v = G.hist a := hv
    rw [this]; exact mem_hist_self G a
  exact le_antisymm h1 h2.1

def mkV (u a : V) (ha : a ∈ G.hist u) (hT : G.T a + 1 = G.T u) : G.SliceGraphVert u :=
  ⟨G.slice a, ⟨a, rfl⟩, fun v hv => hist_mono G ha (slice_sub_hist G hv),
    fun v hv => by rw [time_eq G hv]; exact hT⟩

lemma mkV_eq (u a b : V) (ha : a ∈ G.hist u) (hTa : G.T a + 1 = G.T u)
    (hb : b ∈ G.hist u) (hTb : G.T b + 1 = G.T u) (h : G.hist a = G.hist b) :
    mkV G u a ha hTa = mkV G u b hb hTb := by
  apply Subtype.ext
  show G.slice a = G.slice b
  unfold SpaceTimeGraph.slice; rw [h]

lemma mkV_reach (u a b : V) (ha : a ∈ G.hist u) (hTa : G.T a + 1 = G.T u)
    (hb : b ∈ G.hist u) (hTb : G.T b + 1 = G.T u) (hF : G.F.Adj a b) :
    (G.sliceGraph u).Reachable (mkV G u a ha hTa) (mkV G u b hb hTb) := by
  by_cases h : G.hist a = G.hist b
  · rw [mkV_eq G u a b ha hTa hb hTb h]
  · apply SimpleGraph.Adj.reachable
    unfold SpaceTimeGraph.sliceGraph
    rw [SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl ⟨a, mem_slice_self G a, b, mem_slice_self G b, hF⟩⟩
    intro e
    have e' : G.slice a = G.slice b := congrArg Subtype.val e
    have hb' : b ∈ G.slice a := by rw [e']; exact mem_slice_self G b
    exact h hb'.symm

def Inv (u : V) (K1 : G.SliceGraphVert u) (x : V) : Prop :=
  x ∈ G.hist u ∧ ∃ a, ∃ (ha : a ∈ G.hist u) (hT : G.T a + 1 = G.T u),
    (G.sliceGraph u).Reachable K1 (mkV G u a ha hT) ∧
    (G.T x = G.T u → G.A.Adj a x) ∧ (G.T x < G.T u → x ∈ G.hist a)

lemma inv_step (u : V) (K1 : G.SliceGraphVert u) (x y : V) (hadj : G.A.Adj x y)
    (hyt : G.T y ≤ G.T u) (hx : Inv G u K1 x) : Inv G u K1 y := by
  obtain ⟨hxu, a, ha, hT, hr, h1, h2⟩ := hx
  have hyu : y ∈ G.hist u := hist_step G hxu hadj hyt
  have harr := G.arrow_time x y hadj
  refine ⟨hyu, ?_⟩
  rcases lt_or_eq_of_le hxu.1 with hlt | heq
  · have hxa := h2 hlt
    rcases lt_or_eq_of_le hyt with hylt | hyeq
    · refine ⟨a, ha, hT, hr, fun e => absurd e (ne_of_lt hylt), fun _ => ?_⟩
      exact hist_step G hxa hadj (by omega)
    · have hxT : G.T x = G.T a := by omega
      have hh := hist_eq_of_mem G hxa hxT
      have hTx : G.T x + 1 = G.T u := by omega
      refine ⟨x, hxu, hTx, ?_, fun _ => hadj, fun e => absurd hyeq (ne_of_lt e)⟩
      rw [mkV_eq G u x a hxu hTx ha hT hh]; exact hr
  · have hadx := h1 heq
    have hTy : G.T y + 1 = G.T u := by omega
    by_cases hya : y = a
    · subst hya
      exact ⟨y, ha, hT, hr, fun e => by omega, fun _ => mem_hist_self G y⟩
    · have hF : G.F.Adj a y := by
        rw [G.fork_iff]
        exact ⟨Ne.symm hya, x, hadx, hadj.symm, by omega, by omega⟩
      exact ⟨y, hyu, hTy, hr.trans (mkV_reach G u a y ha hT hyu hTy hF),
        fun e => by omega, fun _ => mem_hist_self G y⟩

lemma vert_eq (u : V) (K : G.SliceGraphVert u) :
    ∃ a, ∃ (ha : a ∈ G.hist u) (hT : G.T a + 1 = G.T u), K = mkV G u a ha hT := by
  obtain ⟨K, ⟨a, rfl⟩, hsub, htime⟩ := K
  exact ⟨a, hsub (mem_slice_self G a), htime a (mem_slice_self G a), rfl⟩

theorem main (u : V) :
    (G.sliceGraph u).Preconnected ∧ (G.slice u ≠ G.hist u → (G.sliceGraph u).Connected) := by
  have hpre : (G.sliceGraph u).Preconnected := by
    intro K1 K2
    obtain ⟨a1, ha1, hT1, rfl⟩ := vert_eq G u K1
    obtain ⟨a2, ha2, hT2, rfl⟩ := vert_eq G u K2
    have hreach := ha1.2.trans ha2.2.symm
    have hinv : Inv G u (mkV G u a1 ha1 hT1) a2 := reach_closed (H := G.A.induce {y | G.T y ≤ G.T u})
      (fun z => Inv G u (mkV G u a1 ha1 hT1) z.1)
      (fun x y hxy hx => inv_step G u _ x.1 y.1 hxy y.2 hx) hreach
      (show Inv G u (mkV G u a1 ha1 hT1) a1 from
        ⟨ha1, a1, ha1, hT1, SimpleGraph.Reachable.refl _, fun e => by omega,
        fun _ => mem_hist_self G a1⟩)
    obtain ⟨_, a, ha, hT, hr, _, h2⟩ := hinv
    have hxa := h2 (by omega)
    have hh := hist_eq_of_mem G hxa (by omega)
    rw [mkV_eq G u a2 a ha2 hT2 ha hT hh]; exact hr
  refine ⟨hpre, fun hne => ?_⟩
  have hx : ∃ x ∈ G.hist u, x ∉ G.slice u := by
    by_contra hc
    push Not at hc
    exact hne (Set.Subset.antisymm (fun v hv => slice_sub_hist G hv) hc)
  obtain ⟨x, hxu, hxs⟩ := hx
  have hxlt : G.T x < G.T u := by
    rcases lt_or_eq_of_le hxu.1 with h | h
    · exact h
    · exact absurd (hist_eq_of_mem G hxu h) hxs
  have hP := reach_closed (H := G.A.induce {y | G.T y ≤ G.T u})
    (fun z => (z.1 ∈ G.hist u ∧ G.T z.1 < G.T u) ∨ ∃ w, w ∈ G.hist u ∧ G.T w + 1 = G.T u)
    (fun x y hxy hx => by
      rcases hx with ⟨hxu, hxl⟩ | hw
      · have hyu := hist_step G hxu hxy y.2
        rcases lt_or_eq_of_le (show G.T y.1 ≤ G.T u from y.2) with h | h
        · exact Or.inl ⟨hyu, h⟩
        · refine Or.inr ⟨x.1, hxu, ?_⟩
          have := G.arrow_time x.1 y.1 hxy
          have h' : G.T y.1 = G.T u := h
          omega
      · exact Or.inr hw) hxu.2 (Or.inl ⟨hxu, hxlt⟩)
  rcases hP with ⟨_, h⟩ | ⟨w, hw, hTw⟩
  · exact absurd h (lt_irrefl _)
  · have : Nonempty (G.SliceGraphVert u) := ⟨mkV G u w hw hTw⟩
    exact ⟨hpre⟩

end LS524

open LocalSweepFT in
theorem solution {V : Type} (G : SpaceTimeGraph V) (u : V) :
    (G.sliceGraph u).Preconnected ∧ (G.slice u ≠ G.hist u → (G.sliceGraph u).Connected) :=
  LS524.main G u

#print axioms solution
