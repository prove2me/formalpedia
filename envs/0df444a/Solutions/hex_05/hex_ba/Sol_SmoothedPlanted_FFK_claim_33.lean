-- Prove2me | solution 1 for SmoothedPlanted.FFK.claim_33
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T21:13:22.081376+00:00
-- url     : https://prove2.me/submissions/d3308d58-2901-4815-8889-f647a2b267bc

import Definitions.hex_1c.hex_63.Def_SmoothedPlanted_FFK_Consistent
import Definitions.hex_a6.hex_8c.Def_SmoothedPlanted_FFK_Incompatibility

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

open SmoothedPlanted.FFK

lemma allows_symm {V : Type} [LinearOrder V] {q : ℕ} (Y : CSP V q) (i j : V) (a b : Fin q) :
    allows Y i j a b = allows Y j i b a := by
  unfold allows
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dif_pos h, dif_neg (not_lt.mpr h.le), dif_pos h]
  · simp
  · rw [dif_neg (not_lt.mpr h.le), dif_pos h, dif_pos h]

lemma allows_restrict {n q : ℕ} (Y : CSP (Fin n) q) (S : Finset (Fin n)) (s t : S) (h : s < t)
    (a b : Fin q) : allows (restrictCSP Y S) s t a b = allows Y s.val t.val a b := by
  unfold allows
  rw [dif_pos h, dif_pos (show s.val < t.val from h)]
  rfl

theorem solution {n q : ℕ} (Y : CSP (Fin n) q) (S : Finset (Fin n))
    (σ : S → Fin q) (Δ : ℝ) :
    Consistent Y S σ Δ ↔
      (spannedEdges (incompatibility Y) (literalSet S σ) : ℝ) ≤ Δ := by
  classical
  unfold Consistent
  suffices hc : (violations Y S σ).card = spannedEdges (incompatibility Y) (literalSet S σ) by
    rw [hc]
  unfold violations spannedEdges literalSet
  have hadj : ∀ s t : S, s < t → ((incompatibility Y).Adj (s.val, σ s) (t.val, σ t) ↔
      allows (restrictCSP Y S) s t (σ s) (σ t) = false) := by
    intro s t hst
    have hne : s.val ≠ t.val := ne_of_lt (show s.val < t.val from hst)
    unfold incompatibility
    rw [SimpleGraph.fromRel_adj, allows_restrict Y S s t hst]
    constructor
    · rintro ⟨_, h | h⟩
      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hne
        · exact h2
      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1.symm hne
        · rw [allows_symm]; exact h2
    · intro h
      refine ⟨fun h' => hne (congrArg Prod.fst h'), Or.inl (Or.inr ⟨hne, h⟩)⟩
  refine Finset.card_bij (fun e _ => s((e.val.1.val, σ e.val.1), (e.val.2.val, σ e.val.2))) ?_ ?_ ?_
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Finset.mk_mem_sym2_iff]
    refine ⟨(hadj _ _ e.property).mpr he', ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨e.val.1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨e.val.2, Finset.mem_univ _, rfl⟩
  · intro e _ e' _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a1 : e.val.1 = e'.val.1 := Subtype.ext (congrArg Prod.fst h1)
      have a2 : e.val.2 = e'.val.2 := Subtype.ext (congrArg Prod.fst h2)
      exact Subtype.ext (Prod.ext a1 a2)
    · have a1 : e.val.1 = e'.val.2 := Subtype.ext (congrArg Prod.fst h1)
      have a2 : e.val.2 = e'.val.1 := Subtype.ext (congrArg Prod.fst h2)
      have := e.property; have := e'.property
      exfalso
      have : e.val.1 < e.val.1 := by
        calc e.val.1 < e.val.2 := e.property
          _ = e'.val.1 := a2
          _ < e'.val.2 := e'.property
          _ = e.val.1 := a1.symm
      exact lt_irrefl _ this
  · intro z hz
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hz
    obtain ⟨hzE, hzL⟩ := hz
    induction z using Sym2.ind with
    | h a b =>
      rw [Finset.mk_mem_sym2_iff] at hzL
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hzL.1
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hzL.2
      rw [SimpleGraph.mem_edgeSet] at hzE
      rcases lt_trichotomy s t with hst | rfl | hst
      · refine ⟨⟨(s, t), hst⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj s t hst).mp hzE⟩
      · exact absurd hzE (SimpleGraph.irrefl _)
      · refine ⟨⟨(t, s), hst⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj t s hst).mp hzE.symm⟩
        · exact Sym2.eq_swap
