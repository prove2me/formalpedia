-- Prove2me | solution 1 for GirthBethe.Sharp.closed_nonbacktracking_walk_length_ge_girth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:57:44.281407+00:00
-- url     : https://prove2.me/submissions/41c37122-a227-467b-bd31-fd0208df847e

import Mathlib

namespace GBx_P46

variable {V : Type*} {G : SimpleGraph V}

/-- non-backtracking walk -/
def NB {u v : V} (w : G.Walk u v) : Prop :=
  ∀ i, i + 2 ≤ w.length → w.getVert (i + 2) ≠ w.getVert i

lemma NB_tail {u v w : V} (h : G.Adj u v) (p : G.Walk v w) (hp : NB (SimpleGraph.Walk.cons h p)) :
    NB p := by
  intro i hi
  have := hp (i + 1) (by simp; omega)
  simpa [SimpleGraph.Walk.getVert_cons_succ] using this

lemma NB_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) (hp : NB p)
    (h1 : p.length = 0 ∨ p.getVert 1 ≠ u) : NB (SimpleGraph.Walk.cons h p) := by
  intro i hi
  rcases i with _ | i
  · rcases h1 with h1 | h1
    · simp at hi; omega
    · simpa [SimpleGraph.Walk.getVert_cons_succ] using h1
  · have := hp i (by simp at hi; omega)
    simpa [SimpleGraph.Walk.getVert_cons_succ] using this

lemma edge_in_path {u v : V} (q : G.Walk v u) (hq : q.IsPath) (he : s(u, v) ∈ q.edges) :
    q.length = 1 := by
  cases q with
  | nil => simp at he
  | cons h' q' =>
    rename_i x
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact absurd q'.start_mem_support hq.2
      · have := SimpleGraph.Walk.isPath_iff_eq_nil.mp hq.1
        subst this; simp
    · exact absurd (q'.snd_mem_support_of_mem_edges he) hq.2

lemma path_of_NB [DecidableEq V] (g : ℕ) (hg : (g : ℕ∞) ≤ G.egirth) :
    ∀ {u v : V} (w : G.Walk u v), NB w → w.length < g → w.IsPath := by
  intro u v w
  induction w with
  | nil => intros; exact SimpleGraph.Walk.IsPath.nil
  | cons h p ih =>
    rename_i a b c
    intro hnb hlen
    have hp : p.IsPath := ih (NB_tail h p hnb) (by simp at hlen; omega)
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨hp, fun hu => ?_⟩
    set q := p.takeUntil a hu with hqdef
    have hqp : q.IsPath := hp.takeUntil hu
    have hql : q.length ≤ p.length := p.length_takeUntil_le_length hu
    have hspec : q.append (p.dropUntil a hu) = p := p.take_spec hu
    rcases Nat.lt_or_ge q.length 2 with h2 | h2
    · interval_cases hq : q.length
      · exact h.ne (SimpleGraph.Walk.eq_of_length_eq_zero hq).symm
      · have h1 : p.getVert 1 = a := by
          rw [← hspec, SimpleGraph.Walk.getVert_append', if_pos (by omega)]
          have := q.getVert_length; rwa [hq] at this
        have := hnb 0 (by simp; omega)
        simp [SimpleGraph.Walk.getVert_cons_succ] at this
        exact this h1
    · have hcyc : (SimpleGraph.Walk.cons h q).IsCycle := by
        rw [SimpleGraph.Walk.cons_isCycle_iff]
        exact ⟨hqp, fun he => by have := edge_in_path q hqp he; omega⟩
      have := SimpleGraph.egirth_le_length hcyc
      have h3 : ((SimpleGraph.Walk.cons h q).length : ℕ∞) < g := by
        simp at hlen ⊢; exact_mod_cast (by omega : q.length + 1 < g)
      exact absurd (lt_of_le_of_lt (hg.trans this) h3) (lt_irrefl _)

lemma closed_NB_long [DecidableEq V] (g : ℕ) (hg : (g : ℕ∞) ≤ G.egirth) {u : V} (w : G.Walk u u) (hw : NB w)
    (h1 : 1 ≤ w.length) : g ≤ w.length := by
  by_contra hlt
  have := SimpleGraph.Walk.isPath_iff_eq_nil.mp (path_of_NB g hg w hw (by omega))
  subst this; simp at h1

end GBx_P46

theorem solution {V : Type*} {G : SimpleGraph V} (g : ℕ)
    (hg : (g : ℕ∞) ≤ G.egirth) {u : V} (w : G.Walk u u)
    (hnb : ∀ i, i + 2 ≤ w.length → w.getVert (i + 2) ≠ w.getVert i)
    (hw : 1 ≤ w.length) : g ≤ w.length := by
  classical
  exact GBx_P46.closed_NB_long g hg w hnb hw
