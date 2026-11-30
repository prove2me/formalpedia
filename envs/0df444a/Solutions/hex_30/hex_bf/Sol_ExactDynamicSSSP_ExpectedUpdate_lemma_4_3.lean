-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:18:09.69276+00:00
-- url     : https://prove2.me/submissions/1366625f-2168-4128-821c-b2d6e63a84f9

import Mathlib
import Definitions.hex_9f.hex_e5.Def_ExactDynamicSSSP_ExpectedUpdate_Algorithm
import Theorems.hex_43.hex_45.Thm_ExactDynamicSSSP_ExpectedUpdate_reachable_inv
import Theorems.hex_47.hex_e8.Thm_ExactDynamicSSSP_ExpectedUpdate_update_engine

open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GL

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem runUpdates_append (ds : DS n) :
    ∀ (us : List (Update n)) (u : Update n),
      runUpdates ds (us ++ [u]) = (applyUpdate (runUpdates ds us) u).ds
  | [], u => rfl
  | v :: us, u => by
    show runUpdates (applyUpdate ds v).ds (us ++ [u]) = _
    rw [runUpdates_append _ us u]; rfl

theorem reachable_step {G : WDigraph n} {s : Fin n} {ds : DS n} (h : IsReachableState G s ds)
    (upd : Update n) :
    IsReachableState (applyUpdate ds upd).ds.graph s (applyUpdate ds upd).ds := by
  obtain ⟨G₀, us, rfl, -⟩ := h
  exact ⟨G₀, us ++ [upd], by rw [runUpdates_append], rfl⟩

/-- Walks of a graph whose arcs only got heavier or disappeared are walks of the old graph, with
no larger old weight. -/
theorem walk_mono {G G' : WDigraph n}
    (hle : ∀ x y w', G'.wt x y = some w' → ∃ w, G.wt x y = some w ∧ w ≤ w') :
    ∀ l : List (Fin n), G'.IsWalk l → G.IsWalk l ∧ G.walkWeight l ≤ G'.walkWeight l := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h.1
  | cons a l ih =>
    intro h
    cases l with
    | nil => exact ⟨⟨by simp, by simp⟩, by simp [WDigraph.walkWeight]⟩
    | cons b l =>
      have hab : G'.Adj a b := (List.isChain_cons_cons.1 h.2).1
      have hrest : G'.IsWalk (b :: l) := ⟨by simp, (List.isChain_cons_cons.1 h.2).2⟩
      obtain ⟨h1, h2⟩ := ih hrest
      obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 hab
      obtain ⟨w, hw, hww⟩ := hle a b w' hw'
      refine ⟨⟨by simp, List.isChain_cons_cons.2 ⟨by show (G.wt a b).isSome; rw [hw]; rfl, h1.2⟩⟩, ?_⟩
      rw [WDigraph.walkWeight, WDigraph.walkWeight]
      refine add_le_add ?_ h2
      simp only [WDigraph.ewt, hw, hw']
      exact_mod_cast hww

theorem dist_mono {G G' : WDigraph n}
    (hle : ∀ x y w', G'.wt x y = some w' → ∃ w, G.wt x y = some w ∧ w ≤ w') (a b : Fin n) :
    G.dist a b ≤ G'.dist a b := by
  unfold WDigraph.dist
  refine le_iInf₂ fun l hl => ?_
  obtain ⟨h1, h2⟩ := walk_mono hle l hl.1
  exact iInf₂_le_of_le l ⟨h1, hl.2⟩ h2

theorem walkWeight_snoc (G : WDigraph n) :
    ∀ (l : List (Fin n)) (y x : Fin n),
      G.walkWeight (l ++ [y, x]) = G.walkWeight (l ++ [y]) + G.ewt y x
  | [], y, x => by simp [WDigraph.walkWeight]
  | [a], y, x => by simp [WDigraph.walkWeight]
  | a :: b :: l, y, x => by
    have := walkWeight_snoc G (b :: l) y x
    simp only [List.cons_append] at this ⊢
    rw [WDigraph.walkWeight, WDigraph.walkWeight, this, add_assoc]

/-- Triangle inequality along an arc. -/
theorem dist_le_arc (G : WDigraph n) (a y x : Fin n) (w : ℝ≥0) (hw : G.wt y x = some w) :
    G.dist a x ≤ G.dist a y + w := by
  unfold WDigraph.dist
  rw [ENNReal.iInf_add]
  refine le_iInf fun l => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hl => ?_
  have hne : l ≠ [] := hl.1.1
  obtain ⟨L, hL⟩ : ∃ L, l = L ++ [y] := by
    refine ⟨l.dropLast, ?_⟩
    have h1 := List.dropLast_append_getLast hne
    have h2 := hl.2.2
    rw [List.getLast?_eq_some_getLast hne] at h2
    have h3 : l.getLast hne = y := Option.some.inj h2
    rw [h3] at h1; exact h1.symm
  refine iInf₂_le_of_le (L ++ [y, x]) ?_ ?_
  · refine ⟨⟨by simp, ?_⟩, ?_, by simp⟩
    · have hc := hl.1.2
      rw [hL] at hc
      rw [show L ++ [y, x] = (L ++ [y]) ++ [x] by simp, List.isChain_append]
      refine ⟨hc, by simp, ?_⟩
      intro c hc' d hd
      simp at hc' hd; subst hc'; subst hd
      show (G.wt y x).isSome; rw [hw]; rfl
    · have := hl.2.1
      rw [hL] at this
      rw [show L ++ [y, x] = (L ++ [y]) ++ [x] by simp, List.head?_append, this]; rfl
  · rw [walkWeight_snoc, ← hL]
    simp [WDigraph.ewt, hw]

end ExactDynamicSSSP.ExpectedUpdate.GL


open scoped ENNReal NNReal

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.GL in
theorem solution {n : ℕ} (G : WDigraph n) (s : Fin n) (ds : DS n)
    (hds : IsReachableState G s ds) (upd : Update n) (hdec : upd.IsDecreasing G) :
    (∀ x, (applyUpdate ds upd).ds.d x = (upd.applyTo G).dist s x) ∧
    (applyUpdate ds upd).processed =
      Finset.univ.filter (fun x => (upd.applyTo G).dist s x < G.dist s x) := by
  obtain ⟨K, -, he⟩ := update_engine
  have hbr : (∃ u v w, upd = .insert u v w ∧ u ≠ v ∧ G.wt u v = none) ∨
      (∃ u v w w0, upd = .reweight u v w ∧ G.wt u v = some w0 ∧ w ≤ w0) := by
    cases upd with
    | insert u v w => exact Or.inl ⟨u, v, w, rfl, hdec.1, hdec.2⟩
    | delete u v => exact absurd hdec id
    | reweight u v w =>
      obtain ⟨w₀, h1, h2⟩ := hdec
      exact Or.inr ⟨u, v, w, w₀, rfl, h1, h2.le⟩
  obtain ⟨hg, hp, -⟩ := (he n G s ds hds upd).2.1 hbr
  obtain ⟨-, hd', -, -⟩ := reachable_inv _ s _ (reachable_step hds upd)
  exact ⟨fun x => by rw [hd' x, hg], hp⟩
