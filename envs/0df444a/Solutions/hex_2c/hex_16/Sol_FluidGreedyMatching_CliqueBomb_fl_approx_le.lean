-- Prove2me | solution 1 for FluidGreedyMatching.CliqueBomb.fl_approx_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:54:18.277766+00:00
-- url     : https://prove2.me/submissions/69ee6585-4173-4e47-82f6-3fdab2c4dcdc

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FLHelp_approx
open FluidGreedyMatching.CliqueBomb

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def rl (e : V ≃ W) (S : RunState V) : RunState W :=
  (S.1.map e.toEmbedding, S.2.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩)

lemma unif_map (e : V ≃ W) (s : Finset V) (h : s.Nonempty)
    (h' : (s.map e.toEmbedding).Nonempty) :
    PMF.uniformOfFinset (s.map e.toEmbedding) h' = (PMF.uniformOfFinset s h).map e := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [PMF.uniformOfFinset_apply, Finset.mem_map_equiv]
  · intro a ha
    have : b ≠ e a := by intro hb; apply ha; simp [hb]
    simp [this]

lemma activeNeighbors_map {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (hadj : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b) (U : Finset V) (v : V) :
    activeNeighbors H (U.map e.toEmbedding) (e v) =
      (activeNeighbors G U v).map e.toEmbedding := by
  ext w
  obtain ⟨x, rfl⟩ := e.surjective w
  have hx : e x = e.toEmbedding x := rfl
  rw [hx]
  simp only [activeNeighbors, Finset.mem_filter, Finset.mem_map']
  rw [← hx, hadj]

lemma step_map' {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (hadj : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b) (S : RunState V) :
    stepLaw H none (rl e S) = (stepLaw G none S).map (rl e) := by
  unfold stepLaw
  simp only [rl]
  by_cases hU : S.1.Nonempty
  · have hU' : (S.1.map e.toEmbedding).Nonempty := hU.map
    simp only [hU', hU, ↓reduceDIte]
    rw [unif_map e S.1 hU hU', PMF.bind_map, PMF.map_bind]
    congr 1
    funext v
    simp only [Function.comp, activeNeighbors_map e hadj S.1 v]
    by_cases hN : (activeNeighbors G S.1 v).Nonempty
    · have hN' : ((activeNeighbors G S.1 v).map e.toEmbedding).Nonempty := hN.map
      simp only [hN', hN, ↓reduceDIte]
      rw [unif_map e _ hN hN', PMF.map_comp, PMF.map_comp]
      congr 1
      funext w
      simp only [Function.comp]
      have h1 : e v = e.toEmbedding v := rfl
      have h2 : e w = e.toEmbedding w := rfl
      rw [h1, h2, ← Finset.map_erase, ← Finset.map_erase]
      simp only [rl, Finset.map_insert]
      rfl
    · have hN' : ¬ ((activeNeighbors G S.1 v).map e.toEmbedding).Nonempty := by
        simpa using hN
      simp only [hN', hN, ↓reduceDIte, PMF.pure_map]
      have h1 : e v = e.toEmbedding v := rfl
      rw [h1, ← Finset.map_erase]
      rfl
  · have hU' : ¬ (S.1.map e.toEmbedding).Nonempty := by simpa using hU
    simp only [hU', hU, ↓reduceDIte, PMF.pure_map]
    rfl

lemma step_map {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (S : RunState V) :
    stepLaw H none (rl φ.toEquiv S) = (stepLaw G none S).map (rl φ.toEquiv) :=
  step_map' φ.toEquiv (fun _ _ => φ.map_adj_iff) S

lemma runLaw_map {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (t : ℕ) :
    runLaw H none t = (runLaw G none t).map (rl φ.toEquiv) := by
  induction t with
  | zero =>
    simp only [runLaw, PMF.pure_map]
    congr 1
    simp [rl]
  | succ t ih =>
    simp only [runLaw]
    rw [ih, PMF.bind_map, PMF.map_bind]
    congr 1
    funext S
    exact step_map φ S

lemma expectedSize_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    expectedSize H = expectedSize G := by
  rw [expectedSize_eq_pexp, expectedSize_eq_pexp, Fintype.card_congr φ.toEquiv,
    runLaw_map φ, pexp_map]
  simp [rl]

lemma matchingNumber_le_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    matchingNumber G ≤ matchingNumber H := by
  classical
  unfold matchingNumber
  apply Finset.sup_le
  intro M hM
  rw [Finset.mem_filter] at hM
  have hm : (M.map φ.toHom).IsMatching := hM.2.map φ.toHom φ.injective
  have hcard : M.edgeSet.ncard = (M.map φ.toHom).edgeSet.ncard := by
    rw [SimpleGraph.Subgraph.edgeSet_map,
      Set.ncard_image_of_injective _ (Sym2.map.injective (f := ⇑φ.toHom) φ.injective)]
  rw [hcard]
  exact Finset.le_sup (f := fun M : H.Subgraph => M.edgeSet.ncard)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)

lemma matchingNumber_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    matchingNumber H = matchingNumber G :=
  le_antisymm (matchingNumber_le_iso φ.symm) (matchingNumber_le_iso φ)

lemma expectedRatio_nonneg (G : SimpleGraph V) : 0 ≤ expectedRatio G := by
  unfold expectedRatio expectedSize
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg (fun M _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))

end FLHelp_approx

open FluidGreedyMatching.CliqueBomb FLHelp_approx

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : 0 < matchingNumber G) : approximationRatio ≤ expectedRatio G := by
  let e := Fintype.equivFin V
  let φ : G ≃g G.map e := SimpleGraph.Iso.map e G
  have h1 : expectedRatio (G.map e) = expectedRatio G := by
    unfold expectedRatio
    rw [expectedSize_iso φ, matchingNumber_iso φ]
  have h2 : 0 < matchingNumber (G.map e) := by rw [matchingNumber_iso φ]; exact hG
  unfold approximationRatio
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨N, G', _, rfl⟩
    exact expectedRatio_nonneg G'
  · exact ⟨Fintype.card V, G.map e, h2, h1.symm⟩
