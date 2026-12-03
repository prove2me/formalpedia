-- Prove2me | solution 1 for WaitFreeTasks.Characterization.initial_sperner
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:13:16.295341+00:00
-- url     : https://prove2.me/submissions/2b2492ae-5585-474b-b87c-e22db9c7fbbb

import Definitions.hex_12.hex_92.Def_WaitFreeTasks_Characterization_Refinement

set_option autoImplicit false
open Classical WaitFreeTasks.Characterization

private theorem scout_exists_carrier {V : Type} (K : Cx V) (S : Set (V → ℝ))
    (hne : S.Nonempty) (hcover : ∃ σ ∈ K.faces, S ⊆ face σ) :
    ∃ ρ, IsCarrierOf K.faces S ρ := by
  classical
  obtain ⟨σ, hσ, hσS⟩ := hcover
  let ρ := σ.filter fun v => ∃ x ∈ S, x v ≠ 0
  have hρS : S ⊆ face ρ := by
    intro x hx
    obtain ⟨hxnon, hxsupp, hxsum⟩ := hσS hx
    refine ⟨hxnon, ?_, ?_⟩
    · intro v hv
      by_cases hvσ : v ∈ σ
      · by_contra hvx
        exact hv (Finset.mem_filter.mpr ⟨hvσ, x, hx, hvx⟩)
      · exact hxsupp v hvσ
    · calc
        ∑ v ∈ ρ, x v = ∑ v ∈ σ, x v := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro v hvσ hvρ
          by_contra hvx
          exact hvρ (Finset.mem_filter.mpr ⟨hvσ, x, hx, hvx⟩)
        _ = 1 := hxsum
  have hρne : ρ.Nonempty := by
    by_contra hnot
    have hρempty : ρ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    obtain ⟨x, hx⟩ := hne
    have hsum := (hρS hx).2.2
    simp [hρempty] at hsum
  refine ⟨ρ, K.down_closed σ hσ ρ hρne (Finset.filter_subset _ _), hρS, ?_⟩
  intro τ hτ hτS v hv
  obtain ⟨hvσ, x, hx, hxv⟩ := Finset.mem_filter.mp hv
  by_contra hnot
  exact hxv ((hτS hx).2.1 v hnot)

private theorem scout_carrier_spec {V : Type} (K : Cx V) (S : Set (V → ℝ))
    (hne : S.Nonempty) (hcover : ∃ σ ∈ K.faces, S ⊆ face σ) :
    IsCarrierOf K.faces S (carrOf K.faces S) := by
  classical
  have hex := scout_exists_carrier K S hne hcover
  rw [carrOf, dif_pos hex]
  exact hex.choose_spec

private theorem scout_initColor_mem {n : ℕ} {VI VO : Type} (hn : 0 < n)
    (T : Task n VI VO) (f : (VI → ℝ) → (VO → ℝ)) (hcar : IsCarried T f)
    (σ : Finset VI) (hσ : σ ∈ T.I.faces) (x : VI → ℝ) (hx : x ∈ face σ) :
    initColor hn T f x ∈ σ.image T.idI := by
  classical
  have hout := hcar σ hσ x hx
  obtain ⟨τ, hout⟩ := Set.mem_iUnion.mp hout
  obtain ⟨hτ, hfx⟩ := Set.mem_iUnion.mp hout
  have hτO : τ ∈ T.O.faces := T.sub σ hσ hτ
  have hsingleton : ({f x} : Set (VO → ℝ)) ⊆ face τ :=
    Set.singleton_subset_iff.mpr hfx
  have hspec := scout_carrier_spec T.O {f x} (Set.singleton_nonempty _)
    ⟨τ, hτO, hsingleton⟩
  have hsub := hspec.2.2 τ hτO hsingleton
  have hne : ((carrOf T.O.faces {f x}).image T.idO).Nonempty :=
    (T.O.nonempty _ hspec.1).image T.idO
  unfold initColor
  rw [dif_pos hne]
  apply T.colors σ hσ τ hτ
  exact (Finset.image_subset_image hsub) (Finset.min'_mem _ hne)

theorem solution {n : ℕ} {VI VO : Type} (hn : 2 ≤ n) (T : Task n VI VO)
    (f : (VI → ℝ) → (VO → ℝ)) (hPL : IsPL T.I.real f)
    (hfin : FiniteToOne T.I.real T.O.real f) (hcar : IsCarried T f)
    (D : GCx (VI → ℝ)) (hD : IsSubdivOf D T.I) (hDf : IsAdapted T f D) :
    IsSperner T D.faces (initColor (by omega) T f) := by
  classical
  intro σ hσ c hc
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
  have hne : (gs σ).Nonempty := by
    obtain ⟨y, hy⟩ := D.nonempty σ hσ
    exact ⟨y, (subset_convexHull ℝ (σ : Set (VI → ℝ))) hy⟩
  have hspec := scout_carrier_spec T.I (gs σ) hne (hD.1 σ hσ)
  apply scout_initColor_mem (by omega) T f hcar _ hspec.1 x
  exact hspec.2.1 ((subset_convexHull ℝ (σ : Set (VI → ℝ))) hx)
