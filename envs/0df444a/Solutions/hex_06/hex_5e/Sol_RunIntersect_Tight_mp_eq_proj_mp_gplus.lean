-- Prove2me | solution 1 for RunIntersect.Tight.mp_eq_proj_mp_gplus
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:28:37.698925+00:00
-- url     : https://prove2.me/submissions/df4b83b5-ab12-42bb-9850-119fe166b3ee

import Mathlib
import Definitions.hex_6f.hex_83.Def_RunIntersect_Tight_Setting
set_option autoImplicit false
set_option maxHeartbeats 4000000
open RunIntersect.Tight
local notation "Hypergraph" => RunIntersect.Tight.Hypergraph

private theorem projection_add_edge {α : Type*} [Fintype α] [DecidableEq α]
    (G : Hypergraph α) (p : Finset α) (hp : p ∉ G.E) :
    MP G = (fun z => Function.update z (Sum.inr p) 0) '' MP (addEdges G {p}) := by
  classical
  let H := addEdges G {p}
  have hsub : G.E ⊆ H.E := by
    intro e he
    exact Finset.mem_union_left _ he
  have hext : ∀ e ∈ H.E, e = p ∨ e ∈ G.E := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact Or.inr he
    · exact Or.inl (Finset.mem_singleton.mp (Finset.mem_filter.mp he).1)
  let L : (α ⊕ Finset α → ℝ) →ₗ[ℝ] (α ⊕ Finset α → ℝ) :=
    { toFun := fun z => Function.update z (Sum.inr p) 0
      map_add' := by
        intro x y
        ext q
        by_cases hq : q = Sum.inr p <;> simp [Function.update_apply, hq]
      map_smul' := by
        intro a z
        ext q
        by_cases hq : q = Sum.inr p <;> simp [Function.update_apply, hq] }
  have hpoints : multilinearSet G = L '' multilinearSet H := by
    apply Set.Subset.antisymm
    · intro z hz
      let w : α ⊕ Finset α → ℝ := fun q => match q with
        | Sum.inl v => z (Sum.inl v)
        | Sum.inr e => if e ∈ H.E then ∏ v ∈ e, z (Sum.inl v) else 0
      have hw : w ∈ multilinearSet H := by
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          exact hz.1 v hv
        · intro e he
          simp [w, he]
        · intro q hq
          cases q with
          | inl v =>
            have hq' : Sum.inl v ∉ G.coords := by
              simpa [Hypergraph.coords, H, addEdges] using hq
            exact hz.2.2 _ hq'
          | inr e =>
            have he : e ∉ H.E := by simpa [Hypergraph.coords] using hq
            simp [w, he]
      refine ⟨w, hw, ?_⟩
      funext q
      cases q with
      | inl v => simp [L, w]
      | inr e =>
        by_cases hep : e = p
        · subst e
          have hz0 : z (Sum.inr p) = 0 :=
            hz.2.2 _ (by simpa [Hypergraph.coords] using hp)
          simp [L, hz0]
        · by_cases he : e ∈ H.E
          · have heG : e ∈ G.E := (hext e he).resolve_left hep
            simpa [L, w, hep, he] using (hz.2.1 e heG).symm
          · have heG : e ∉ G.E := fun heG => he (hsub heG)
            have hz0 : z (Sum.inr e) = 0 :=
              hz.2.2 _ (by simpa [Hypergraph.coords] using heG)
            simp [L, w, hep, he, hz0]
    · rintro z ⟨w, hw, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro v hv
        simpa [L] using hw.1 v hv
      · intro e he
        have hep : e ≠ p := fun hep => hp (hep ▸ he)
        simpa [L, hep] using hw.2.1 e (hsub he)
      · intro q hq
        cases q with
        | inl v =>
          have hq' : Sum.inl v ∉ H.coords := by
            simpa [Hypergraph.coords, H, addEdges] using hq
          simpa [L] using hw.2.2 _ hq'
        | inr e =>
          by_cases hep : e = p
          · simp [L, hep]
          · have heG : e ∉ G.E := by simpa [Hypergraph.coords] using hq
            have heH : e ∉ H.E := by
              intro heH
              exact heG ((hext e heH).resolve_left hep)
            have hw0 : w (Sum.inr e) = 0 :=
              hw.2.2 _ (by simpa [Hypergraph.coords] using heH)
            simp [L, hep, hw0]
  change convexHull ℝ (multilinearSet G) = L '' convexHull ℝ (multilinearSet H)
  rw [L.image_convexHull, ← hpoints]

theorem solution {α : Type*} [Fintype α] [DecidableEq α]
    (G : Hypergraph α) (hkite : IsKiteFree G) (hβ : IsBetaAcyclic G)
    (O : List (Finset α)) (hOnd : O.Nodup) (hO : O.toFinset = maxEdges G) (hOri : IsRIOrder O)
    (hκ : 2 ≤ O.length)
    (hp : 2 ≤ (pbar O).card) (hpE : pbar O ∉ G.E) :
    MP G = (fun z => Function.update z (Sum.inr (pbar O)) 0) '' MP (GplusLast G O) := by
  exact projection_add_edge G (pbar O) hpE

#print axioms solution
