-- Prove2me | solution 1 for ParSparseBlossom.proposition_S2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:14:51.507829+00:00
-- url     : https://prove2.me/submissions/c6891f83-9f36-43ef-add1-b7abab7fd419

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open scoped ENNReal NNReal
open Filter

open ParSparseBlossom
open WGraph

namespace PSBPropS2

variable {V : Type*} (W : WGraph V)

lemma walkLength_reverse {u v : V} (p : W.G.Walk u v) :
    W.walkLength p.reverse = W.walkLength p := by
  simp [WGraph.walkLength, SimpleGraph.Walk.edges_reverse, List.map_reverse, List.sum_reverse]

lemma walkLength_append {u v x : V} (p : W.G.Walk u v) (q : W.G.Walk v x) :
    W.walkLength (p.append q) = W.walkLength p + W.walkLength q := by
  simp [WGraph.walkLength, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]

lemma vdist_comm (u v : V) : W.vdist u v = W.vdist v u := by
  apply le_antisymm
  · refine le_iInf fun p => ?_
    exact (iInf_le _ p.reverse).trans_eq (by rw [walkLength_reverse])
  · refine le_iInf fun p => ?_
    exact (iInf_le _ p.reverse).trans_eq (by rw [walkLength_reverse])

lemma vdist_triangle (u v x : V) : W.vdist u x ≤ W.vdist u v + W.vdist v x := by
  unfold WGraph.vdist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => ?_
  calc (⨅ r : W.G.Walk u x, ENNReal.ofReal (W.walkLength r))
      ≤ ENNReal.ofReal (W.walkLength (p.append q)) := iInf_le _ _
    _ = ENNReal.ofReal (W.walkLength p + W.walkLength q) := by rw [walkLength_append]
    _ ≤ ENNReal.ofReal (W.walkLength p) + ENNReal.ofReal (W.walkLength q) := ENNReal.ofReal_add_le

lemma vdist_self (u : V) : W.vdist u u = 0 := by
  apply le_antisymm _ bot_le
  calc W.vdist u u ≤ ENNReal.ofReal (W.walkLength (SimpleGraph.Walk.nil : W.G.Walk u u)) :=
        iInf_le _ _
    _ = 0 := by simp [WGraph.walkLength]

lemma vdist_le_edge (e : W.G.edgeSet) {u u' : V} (hu : u ∈ (e : Sym2 V))
    (hu' : u' ∈ (e : Sym2 V)) : W.vdist u u' ≤ ENNReal.ofReal (W.w e) := by
  by_cases h : u = u'
  · subst h; rw [vdist_self]; exact bot_le
  · have he : (e : Sym2 V) = s(u, u') := (Sym2.mem_and_mem_iff h).mp ⟨hu, hu'⟩
    have hadj : W.G.Adj u u' := by
      have h2 := e.2
      rw [he] at h2
      exact h2
    calc W.vdist u u'
        ≤ ENNReal.ofReal (W.walkLength (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)) :=
          iInf_le _ _
      _ = ENNReal.ofReal (W.w e) := by simp [WGraph.walkLength, he]

end PSBPropS2

open PSBPropS2 in
/-- Proposition S2 (arXiv:2609.12262v1, p. 19), metric property of the edge distance: for a
weighted graph with positive weights, the edge distance `d_E` of Definition S1 is an (extended)
metric on `E`: `d_E(e, e') = 0` iff `e = e'`, it is symmetric, and it satisfies the triangle
inequality. Values lie in `[0, ∞]` (`∞` between edges in different components). -/
theorem solution {V : Type*} (W : WGraph V) (hpos : W.PosWeights) :
    (∀ e e' : W.G.edgeSet, W.edist e e' = 0 ↔ e = e') ∧
    (∀ e e' : W.G.edgeSet, W.edist e e' = W.edist e' e) ∧
    (∀ e e' e'' : W.G.edgeSet, W.edist e e'' ≤ W.edist e e' + W.edist e' e'') := by
  have hself : ∀ e : W.G.edgeSet, W.edist e e = 0 := by
    intro e; unfold WGraph.edist; rw [if_pos rfl]
  refine ⟨?_, ?_, ?_⟩
  · intro e e'
    by_cases h : e = e'
    · subst h; simp [hself]
    · simp only [h, iff_false]
      unfold WGraph.edist
      rw [if_neg h]
      intro h0
      have h3 := (add_eq_zero.mp h0).2
      rw [ENNReal.ofReal_eq_zero] at h3
      have h1 := hpos e e.2
      have h2 := hpos e' e'.2
      linarith
  · intro e e'
    by_cases h : e = e'
    · subst h; rfl
    · unfold WGraph.edist
      rw [if_neg h, if_neg (Ne.symm h)]
      congr 1
      · apply le_antisymm
        · refine le_iInf₂ fun v hv => le_iInf₂ fun v' hv' => ?_
          exact (iInf₂_le v' hv').trans ((iInf₂_le v hv).trans_eq (vdist_comm W _ _))
        · refine le_iInf₂ fun v hv => le_iInf₂ fun v' hv' => ?_
          exact (iInf₂_le v' hv').trans ((iInf₂_le v hv).trans_eq (vdist_comm W _ _))
      · rw [add_comm (W.w e)]
  · intro e e' e''
    by_cases h1 : e = e''
    · subst h1; rw [hself]; exact bot_le
    by_cases h2 : e = e'
    · subst h2; rw [hself, zero_add]
    by_cases h3 : e' = e''
    · subst h3; rw [hself, add_zero]
    unfold WGraph.edist
    rw [if_neg h1, if_neg h2, if_neg h3]
    set c : ℝ≥0∞ := ENNReal.ofReal (W.w e') with hc
    set m13 := ⨅ (v : V) (_ : v ∈ (e : Sym2 V)) (v' : V) (_ : v' ∈ (e'' : Sym2 V)), W.vdist v v'
      with hm13
    set m23 := ⨅ (v : V) (_ : v ∈ (e' : Sym2 V)) (v' : V) (_ : v' ∈ (e'' : Sym2 V)), W.vdist v v'
      with hm23
    have key : ∀ v ∈ (e : Sym2 V), ∀ u ∈ (e' : Sym2 V), ∀ u' ∈ (e' : Sym2 V),
        ∀ v'' ∈ (e'' : Sym2 V), m13 ≤ W.vdist v u + c + W.vdist u' v'' := by
      intro v hv u hu u' hu' v'' hv''
      calc m13 ≤ W.vdist v v'' := (iInf₂_le v hv).trans (iInf₂_le v'' hv'')
        _ ≤ W.vdist v u + W.vdist u v'' := vdist_triangle W _ _ _
        _ ≤ W.vdist v u + (W.vdist u u' + W.vdist u' v'') := by
            gcongr; exact vdist_triangle W _ _ _
        _ ≤ W.vdist v u + (c + W.vdist u' v'') := by
            gcongr; exact vdist_le_edge W e' hu hu'
        _ = W.vdist v u + c + W.vdist u' v'' := by rw [add_assoc]
    have stepA : ∀ v ∈ (e : Sym2 V), ∀ u ∈ (e' : Sym2 V), m13 ≤ W.vdist v u + c + m23 := by
      intro v hv u hu
      rw [hm23, ENNReal.add_iInf]
      refine le_iInf fun u' => ?_
      rw [ENNReal.add_iInf]
      refine le_iInf fun hu' => ?_
      rw [ENNReal.add_iInf]
      refine le_iInf fun v'' => ?_
      rw [ENNReal.add_iInf]
      refine le_iInf fun hv'' => ?_
      exact key v hv u hu u' hu' v'' hv''
    have hm : m13 ≤ (⨅ (v : V) (_ : v ∈ (e : Sym2 V)) (v' : V) (_ : v' ∈ (e' : Sym2 V)),
        W.vdist v v') + c + m23 := by
      rw [add_assoc, ENNReal.iInf_add]
      refine le_iInf fun v => ?_
      rw [ENNReal.iInf_add]
      refine le_iInf fun hv => ?_
      rw [ENNReal.iInf_add]
      refine le_iInf fun u => ?_
      rw [ENNReal.iInf_add]
      refine le_iInf fun hu => ?_
      rw [← add_assoc]
      exact stepA v hv u hu
    have hwe := hpos e e.2
    have hwe' := hpos e' e'.2
    have hwe'' := hpos e'' e''.2
    have hw : c + ENNReal.ofReal ((W.w e + W.w e'') / 2) =
        ENNReal.ofReal ((W.w e + W.w e') / 2) + ENNReal.ofReal ((W.w e' + W.w e'') / 2) := by
      rw [hc, ← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    calc m13 + ENNReal.ofReal ((W.w e + W.w e'') / 2)
        ≤ ((⨅ (v : V) (_ : v ∈ (e : Sym2 V)) (v' : V) (_ : v' ∈ (e' : Sym2 V)),
            W.vdist v v') + c + m23) + ENNReal.ofReal ((W.w e + W.w e'') / 2) := by
          gcongr
      _ = (⨅ (v : V) (_ : v ∈ (e : Sym2 V)) (v' : V) (_ : v' ∈ (e' : Sym2 V)),
            W.vdist v v') + m23 + (c + ENNReal.ofReal ((W.w e + W.w e'') / 2)) := by ring
      _ = (⨅ (v : V) (_ : v ∈ (e : Sym2 V)) (v' : V) (_ : v' ∈ (e' : Sym2 V)),
            W.vdist v v') + m23 + (ENNReal.ofReal ((W.w e + W.w e') / 2) +
              ENNReal.ofReal ((W.w e' + W.w e'') / 2)) := by rw [hw]
      _ = ((⨅ (v : V) (_ : v ∈ (e : Sym2 V)) (v' : V) (_ : v' ∈ (e' : Sym2 V)),
            W.vdist v v') + ENNReal.ofReal ((W.w e + W.w e') / 2)) +
            (m23 + ENNReal.ofReal ((W.w e' + W.w e'') / 2)) := by ring
