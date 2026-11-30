-- Prove2me | solution 1 for WeylPolyhedra.Polyhedron.Supplement.satz7
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:26:12.281339+00:00
-- url     : https://prove2.me/submissions/cdd35f28-2c0c-4fde-b587-848065edf18b

import Mathlib
import Definitions.hex_3c.hex_c5.Def_WeylPolyhedra_Shared_NonDegenerate
import Definitions.hex_c6.hex_fe.Def_WeylPolyhedra_Polyhedron_Duality

open WeylPolyhedra
open WeylPolyhedra.Polyhedron

/-- Weyl (1935), §3 I, p. 297, Satz 7 (the "dual" of Satz 6): let `S ⊆ ℝⁿ` be a finite
non-degenerate system of inequalities `a ⬝ᵥ ξ ≥ 0` (non-degeneracy is the hypothesis of Satz 4,
from which Satz 5–7 are derived). Then `π` lies in `(S)` if and only if `x ⬝ᵥ π ≥ 0` for every
`x` in the region `(Σ)` of the dual system. -/
theorem solution {n : ℕ} (S : Finset (Fin n → ℝ)) (hS : Shared.NonDegenerate S) (π : Fin n → ℝ) :
    π ∈ solutionRegion S ↔ ∀ x ∈ dualRegion S, 0 ≤ x ⬝ᵥ π := by
      classical
      constructor
      swap
      · intro h a ha
        exact h a (fun α hα => by rw [dotProduct_comm]; exact hα.1 a ha)
      have key : ∀ k : ℕ, ∀ p : Fin n → ℝ, p ∈ solutionRegion S →
          (S.filter (fun a => a ⬝ᵥ p ≠ 0)).card = k → ∀ x ∈ dualRegion S, 0 ≤ x ⬝ᵥ p := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
        intro p hp hk x hx
        by_cases hp0 : p = 0
        · simp [hp0]
        obtain ⟨b, hbS, hb⟩ : ∃ b ∈ S, b ⬝ᵥ p ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hp0 (hS p (fun s hs => by rw [dotProduct_comm]; exact hcon s hs))
        by_cases hv : ∃ v : Fin n → ℝ, v ≠ 0 ∧ b ⬝ᵥ v = 0 ∧ ∀ a ∈ S, a ⬝ᵥ p = 0 → a ⬝ᵥ v = 0
        · obtain ⟨v, hv0, hbv, hTv⟩ := hv
          have step : ∀ w : Fin n → ℝ, b ⬝ᵥ w = 0 → (∀ a ∈ S, a ⬝ᵥ p = 0 → a ⬝ᵥ w = 0) →
              ∃ c : ℝ, 0 ≤ c ∧ (c • p + w) ∈ solutionRegion S ∧ 0 ≤ x ⬝ᵥ (c • p + w) := by
            intro w hbw hTw
            have hne : (S.filter (fun a => a ⬝ᵥ p ≠ 0)).Nonempty :=
              ⟨b, Finset.mem_filter.2 ⟨hbS, hb⟩⟩
            obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (S.filter (fun a => a ⬝ᵥ p ≠ 0))
              (fun a => -(a ⬝ᵥ w) / (a ⬝ᵥ p)) hne
            have hm' := Finset.mem_filter.1 hm
            have hc : 0 ≤ -(m ⬝ᵥ w) / (m ⬝ᵥ p) := by
              have := hmax b (Finset.mem_filter.2 ⟨hbS, hb⟩)
              simpa [hbw] using this
            have hreg : ((-(m ⬝ᵥ w) / (m ⬝ᵥ p)) • p + w) ∈ solutionRegion S := by
              intro a ha
              rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
              by_cases hap : a ⬝ᵥ p = 0
              · simp [hap, hTw a ha hap]
              · have hpos : 0 < a ⬝ᵥ p := lt_of_le_of_ne (hp a ha) (Ne.symm hap)
                have h1 := hmax a (Finset.mem_filter.2 ⟨ha, hap⟩)
                have h2 := (div_le_iff₀ hpos).1 h1
                linarith
            refine ⟨_, hc, hreg, ?_⟩
            refine ih _ ?_ _ hreg rfl x hx
            rw [← hk]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨m, hm, ?_⟩
              intro h
              apply (Finset.mem_filter.1 h).2
              rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hm'.2]
              ring
            · intro a ha
              have ha' := Finset.mem_filter.1 ha
              refine Finset.mem_filter.2 ⟨ha'.1, fun hap => ha'.2 ?_⟩
              rw [dotProduct_add, dotProduct_smul, hap, hTw a ha'.1 hap]
              simp
          obtain ⟨c, hc, hcr, hcx⟩ := step v hbv hTv
          obtain ⟨d, hd, hdr, hdx⟩ := step (-v) (by simp [hbv])
            (fun a ha hap => by simp [hTv a ha hap])
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hcx hdx
          rw [dotProduct_neg] at hdx
          have hsum : 0 ≤ (c + d) * (x ⬝ᵥ p) := by linarith
          rcases (add_nonneg hc hd).lt_or_eq with hpos | hzero
          · exact nonneg_of_mul_nonneg_right hsum hpos
          · exfalso
            have hc0 : c = 0 := by linarith
            have hd0 : d = 0 := by linarith
            subst hc0 hd0
            apply hv0
            apply hS
            intro s hs
            have h1 := hcr s hs
            have h2 := hdr s hs
            simp at h1 h2
            rw [dotProduct_comm]
            linarith
        · -- `p` is extreme
          have hext : IsExtremeSolution S p := by
            refine ⟨hp, hp0, ?_⟩
            obtain ⟨B, hBT, hBspan, hBli⟩ := exists_linearIndependent ℝ
              ((S.filter (fun a => a ⬝ᵥ p = 0) : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))
            have hBfin : B.Finite := (Finset.finite_toSet _).subset hBT
            have htop : Submodule.span ℝ (insert b B) = ⊤ := by
              by_contra hne
              obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
              have hfd : ∀ y : Fin n → ℝ, f y = y ⬝ᵥ (fun i => f (Pi.single i 1)) := by
                intro y
                conv_lhs => rw [← Finset.univ_sum_single y]
                rw [map_sum]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                have : (Pi.single i (y i) : Fin n → ℝ) = y i • Pi.single i 1 := by
                  rw [← Pi.single_smul]; simp
                rw [this, map_smul, smul_eq_mul]
              apply hv
              refine ⟨fun i => f (Pi.single i 1), ?_, ?_, ?_⟩
              · intro h0
                apply hf0
                refine LinearMap.ext (fun y => ?_)
                rw [hfd y, h0, dotProduct_zero, LinearMap.zero_apply]
              · rw [← hfd]
                exact hf (Submodule.subset_span (Set.mem_insert _ _))
              · intro a ha hap
                rw [← hfd]
                have hmem : a ∈ Submodule.span ℝ B := by
                  rw [hBspan]
                  exact Submodule.subset_span (by simp [ha, hap])
                exact hf (Submodule.span_mono (Set.subset_insert _ _) hmem)
            have hcard : n - 1 ≤ hBfin.toFinset.card := by
              have h1 := finrank_span_finset_le_card (R := ℝ) (insert b hBfin.toFinset)
              have h2 : ((insert b hBfin.toFinset : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))
                  = insert b B := by simp
              rw [Set.finrank, h2, htop, finrank_top, Module.finrank_fin_fun] at h1
              have h3 := Finset.card_insert_le b hBfin.toFinset
              omega
            obtain ⟨T, hTB, hTc⟩ := Finset.exists_subset_card_eq hcard
            have hTB' : ∀ t ∈ T, t ∈ B := fun t ht => by simpa using hTB ht
            have hT : ∀ t ∈ T, t ∈ S ∧ t ⬝ᵥ p = 0 := fun t ht => by
              simpa using hBT (hTB' t ht)
            refine ⟨T, fun t ht => (hT t ht).1, hTc, ?_, fun a ha => (hT a ha).2⟩
            exact hBli.comp (fun t : T => (⟨t.1, hTB' t.1 t.2⟩ : B))
              (fun s t hst => Subtype.ext (by simpa using hst))
          rw [dotProduct_comm]
          exact hx p hext
      intro hπ x hx
      exact key _ π hπ rfl x hx
