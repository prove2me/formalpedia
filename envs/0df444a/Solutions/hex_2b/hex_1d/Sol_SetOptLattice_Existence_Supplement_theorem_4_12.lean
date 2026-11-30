-- Prove2me | solution 1 for SetOptLattice.Existence.Supplement.theorem_4_12
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:18:17.720795+00:00
-- url     : https://prove2.me/submissions/45c1d663-916f-4d89-b66e-0959e30fa328

import Mathlib
import Definitions.hex_79.hex_ae.Def_SetOptLattice_Existence_Supplement_WellPosedness

open SetOptLattice
open SetOptLattice.Existence
open SetOptLattice.Existence.Supplement

open Set Filter Topology
open scoped Pointwise

/-- Theorem 4.12, pp. 27–28. Both iff statements retain the entire three-condition
characterization. The announced variant changes only the positive-tolerance family
in condition (3), keeping exact solutions and ordinary well-posedness everywhere else. -/
theorem solution {X Z : Type*} [Preorder Z]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [T2Space X]
    (Ψ : Set (Z → EReal)) (hΨ : ∀ ψ ∈ Ψ, Monotone ψ)
    (f : X → Set Z) (hf : ∀ x, IsPsiClosed Ψ (f x)) :
    (IsWellPosed Ψ f ↔
      ((MinSet Ψ f 0).Nonempty ∧ MinSet Ψ f 0 ∈ Sol Ψ f 0) ∧
      HausdorffNetCompact (Sol Ψ f 0) ∧
      (∀ U ∈ 𝓝 (0 : X), ∃ ε : ℝ, 0 < ε ∧
        ∀ M ∈ Sol Ψ f ε, ∃ N ∈ Sol Ψ f 0, M ⊆ N + U ∧ N ⊆ M + U)) ∧
    (IsWellPosed Ψ f ↔
      ((MinSet Ψ f 0).Nonempty ∧ MinSet Ψ f 0 ∈ Sol Ψ f 0) ∧
      HausdorffNetCompact (Sol Ψ f 0) ∧
      (∀ U ∈ 𝓝 (0 : X), ∃ ε : ℝ, 0 < ε ∧
        ∀ M ∈ SolPlus Ψ f ε, ∃ N ∈ Sol Ψ f 0, M ⊆ N + U ∧ N ⊆ M + U)) := by
          -- monotonicity of epsBound
          have hEB : ∀ (a : EReal) (ε ε' : ℝ), 0 ≤ ε → ε ≤ ε' → epsBound a ε ≤ epsBound a ε' := by
            intro a ε ε' h0 hle
            unfold epsBound
            by_cases ha : a = ⊥
            · simp only [ha, if_true]
              by_cases he : ε = 0
              · simp [he]
              · have hε : 0 < ε := lt_of_le_of_ne h0 (Ne.symm he)
                have he' : ε' ≠ 0 := by linarith
                simp only [he, he', if_false]
                rw [EReal.coe_le_coe_iff]
                have := one_div_le_one_div_of_le hε hle
                rw [neg_div, neg_div]
                linarith
            · simp only [ha, if_false]
              exact add_le_add le_rfl (EReal.coe_le_coe_iff.2 hle)
          have hSolMono : ∀ ε ε' : ℝ, 0 ≤ ε → ε ≤ ε' → Sol Ψ f ε ⊆ Sol Ψ f ε' := by
            intro ε ε' h0 hle M hM
            obtain ⟨⟨hne, hinf⟩, hmin⟩ := hM
            refine ⟨⟨hne, fun ψ hψ => (hinf ψ hψ).trans (hEB _ _ _ h0 hle)⟩, ?_⟩
            intro x hx
            obtain ⟨ψ, hψ, h⟩ := hmin hx
            exact ⟨ψ, hψ, h.trans (hEB _ _ _ h0 hle)⟩
          have hSolPlus : ∀ ε : ℝ, 0 ≤ ε → Sol Ψ f ε ⊆ SolPlus Ψ f ε := by
            intro ε h0 M hM
            refine ⟨hM.1, ?_⟩
            intro x hx δ hδ
            obtain ⟨ψ, hψ, h⟩ := hM.2 hx
            exact ⟨ψ, hψ, h.trans (hEB _ _ _ h0 (by linarith))⟩
          have hPlusSol : ∀ ε : ℝ, 0 < ε → SolPlus Ψ f ε ⊆ Sol Ψ f (ε + ε) := by
            intro ε h0 M hM
            obtain ⟨⟨hne, hinf⟩, hmin⟩ := hM
            refine ⟨⟨hne, fun ψ hψ => (hinf ψ hψ).trans (hEB _ _ _ h0.le (by linarith))⟩, ?_⟩
            intro x hx
            exact hmin hx ε h0
          have tri : ∀ {A B C V U : Set X}, (∀ v ∈ V, ∀ w ∈ V, v + w ∈ U) →
              A ⊆ B + V → B ⊆ C + V → A ⊆ C + U := by
            intro A B C V U hVU hAB hBC x hx
            obtain ⟨b, hb, v, hv, rfl⟩ := hAB hx
            obtain ⟨c, hc, w, hw, rfl⟩ := hBC hb
            exact ⟨c, hc, w + v, hVU w hw v hv, (add_assoc c w v).symm⟩
          have key : IsWellPosed Ψ f ↔
              ((MinSet Ψ f 0).Nonempty ∧ MinSet Ψ f 0 ∈ Sol Ψ f 0) ∧
              HausdorffNetCompact (Sol Ψ f 0) ∧
              (∀ U ∈ 𝓝 (0 : X), ∃ ε : ℝ, 0 < ε ∧
                ∀ M ∈ Sol Ψ f ε, ∃ N ∈ Sol Ψ f 0, M ⊆ N + U ∧ N ⊆ M + U) := by
            constructor
            · rintro ⟨⟨M₀, hM₀⟩, hwp⟩
              refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
              · obtain ⟨x, hx⟩ := hM₀.1.1
                exact ⟨x, hM₀.2 hx⟩
              · obtain ⟨⟨hne, hinf⟩, hmin⟩ := hM₀
                refine ⟨⟨hne.mono hmin, fun ψ hψ => le_trans ?_ (hinf ψ hψ)⟩, subset_rfl⟩
                unfold infImage latInf infExt
                apply iInf₂_mono'
                intro z hz
                refine ⟨z, ?_, le_rfl⟩
                intro φ hφ
                have hsub : ⋃₀ (f '' M₀) ⊆ ⋃₀ (f '' MinSet Ψ f 0) :=
                  sUnion_mono (image_mono hmin)
                exact le_trans (iInf₂_mono' fun y hy => ⟨y, hsub hy, le_rfl⟩) (hz φ hφ)
              · intro F hF hS
                apply hwp F hF
                intro ε hε
                exact mem_of_superset hS (hSolMono 0 ε le_rfl hε.le)
              · by_contra hcon
                push Not at hcon
                obtain ⟨U, hU, hbad⟩ := hcon
                choose M hM hM' using fun n : ℕ => hbad (1 / ((n : ℝ) + 1)) (by positivity)
                have hmin : IsMinimizingFilter Ψ f (Filter.map M atTop) := by
                  intro ε hε
                  rw [Filter.mem_map, Filter.mem_atTop_sets]
                  obtain ⟨a, ha⟩ := exists_nat_one_div_lt hε
                  refine ⟨a, fun b hb => ?_⟩
                  exact hSolMono _ _ (by positivity)
                    ((Nat.one_div_le_one_div hb).trans ha.le) (hM b)
                obtain ⟨N, hN, G, hGne, hGF, hconv⟩ := hwp (Filter.map M atTop) inferInstance hmin
                have hr : range M ∈ G := hGF (Filter.mem_map.2 (by simp))
                obtain ⟨A, ⟨n, rfl⟩, h1, h2⟩ := (hGne.nonempty_of_mem (inter_mem hr (hconv U hU)))
                exact hM' n N hN h1 h2
            · rintro ⟨⟨hne, hmem⟩, hcomp, hC⟩
              refine ⟨⟨_, hmem⟩, ?_⟩
              intro F hF hmin
              let ι := {p : Set (Set X) × Set X // p.1 ∈ F ∧ p.2 ∈ 𝓝 (0:X)}
              have hι : Nonempty ι := ⟨⟨(univ, univ), univ_mem, univ_mem⟩⟩
              let T : ι → Set (Set X) := fun i =>
                {N | N ∈ Sol Ψ f 0 ∧ ∃ M ∈ i.1.1, M ⊆ N + i.1.2 ∧ N ⊆ M + i.1.2}
              have hTne : ∀ i : ι, (T i).Nonempty := by
                rintro ⟨⟨A, U⟩, hA, hU⟩
                obtain ⟨ε, hε, hεC⟩ := hC U hU
                obtain ⟨M, hMA, hMS⟩ := hF.nonempty_of_mem (inter_mem hA (hmin ε hε))
                obtain ⟨N, hN, h1, h2⟩ := hεC M hMS
                exact ⟨N, hN, M, hMA, h1, h2⟩
              have hHne : (⨅ i : ι, 𝓟 (T i)).NeBot := by
                apply Filter.iInf_neBot_of_directed'
                · rintro ⟨⟨A, U⟩, hA, hU⟩ ⟨⟨A', U'⟩, hA', hU'⟩
                  refine ⟨⟨(A ∩ A', U ∩ U'), inter_mem hA hA', inter_mem hU hU'⟩, ?_, ?_⟩
                  · simp only [ge_iff_le, principal_mono]
                    rintro N ⟨hN, M, hM, h1, h2⟩
                    exact ⟨hN, M, hM.1, h1.trans (add_subset_add_left inter_subset_left),
                      h2.trans (add_subset_add_left inter_subset_left)⟩
                  · simp only [ge_iff_le, principal_mono]
                    rintro N ⟨hN, M, hM, h1, h2⟩
                    exact ⟨hN, M, hM.2, h1.trans (add_subset_add_left inter_subset_right),
                      h2.trans (add_subset_add_left inter_subset_right)⟩
                · intro i; exact principal_neBot_iff.2 (hTne i)
              have hSolH : Sol Ψ f 0 ∈ ⨅ i : ι, 𝓟 (T i) :=
                mem_iInf_of_mem ⟨(univ, univ), univ_mem, univ_mem⟩ (mem_principal.2 (fun N hN => hN.1))
              obtain ⟨N₀, hN₀, G', hG'ne, hG'H, hG'conv⟩ := hcomp _ hHne hSolH
              let T2 : ι → Set (Set X) := fun i =>
                i.1.1 ∩ {M | M ⊆ N₀ + i.1.2 ∧ N₀ ⊆ M + i.1.2}
              have hT2ne : ∀ i, (T2 i).Nonempty := by
                rintro ⟨⟨A, U⟩, hA, hU⟩
                obtain ⟨V, hV, hVU⟩ := exists_nhds_zero_half hU
                have h1 : T ⟨(A, V), hA, hV⟩ ∈ G' :=
                  hG'H (mem_iInf_of_mem ⟨(A, V), hA, hV⟩ (mem_principal_self _))
                obtain ⟨N', ⟨hN'S, M, hMA, hMN', hN'M⟩, hN'N₀, hN₀N'⟩ :=
                  hG'ne.nonempty_of_mem (inter_mem h1 (hG'conv V hV))
                exact ⟨M, hMA, tri hVU hMN' hN'N₀, tri hVU hN₀N' hN'M⟩
              refine ⟨N₀, hN₀, ⨅ i : ι, 𝓟 (T2 i), ?_, ?_, ?_⟩
              · apply Filter.iInf_neBot_of_directed'
                · rintro ⟨⟨A, U⟩, hA, hU⟩ ⟨⟨A', U'⟩, hA', hU'⟩
                  refine ⟨⟨(A ∩ A', U ∩ U'), inter_mem hA hA', inter_mem hU hU'⟩, ?_, ?_⟩
                  · simp only [ge_iff_le, principal_mono]
                    rintro M ⟨hM, h1, h2⟩
                    exact ⟨hM.1, h1.trans (add_subset_add_left inter_subset_left),
                      h2.trans (add_subset_add_left inter_subset_left)⟩
                  · simp only [ge_iff_le, principal_mono]
                    rintro M ⟨hM, h1, h2⟩
                    exact ⟨hM.2, h1.trans (add_subset_add_left inter_subset_right),
                      h2.trans (add_subset_add_left inter_subset_right)⟩
                · intro i; exact principal_neBot_iff.2 (hT2ne i)
              · rw [Filter.le_def]
                intro A hA
                exact mem_iInf_of_mem ⟨(A, univ), hA, univ_mem⟩ (mem_principal.2 inter_subset_left)
              · intro U hU
                have hm : T2 ⟨(univ, U), univ_mem, hU⟩ ∈ ⨅ i : ι, 𝓟 (T2 i) :=
                  mem_iInf_of_mem _ (mem_principal_self _)
                exact mem_of_superset hm (fun M hM => hM.2)
          have hCeq : (∀ U ∈ 𝓝 (0 : X), ∃ ε : ℝ, 0 < ε ∧
                ∀ M ∈ Sol Ψ f ε, ∃ N ∈ Sol Ψ f 0, M ⊆ N + U ∧ N ⊆ M + U) ↔
              (∀ U ∈ 𝓝 (0 : X), ∃ ε : ℝ, 0 < ε ∧
                ∀ M ∈ SolPlus Ψ f ε, ∃ N ∈ Sol Ψ f 0, M ⊆ N + U ∧ N ⊆ M + U) := by
            constructor
            · intro h U hU
              obtain ⟨ε, hε, hh⟩ := h U hU
              refine ⟨ε / 2, by positivity, fun M hM => hh M ?_⟩
              have := hPlusSol (ε / 2) (by positivity) hM
              rwa [add_halves] at this
            · intro h U hU
              obtain ⟨ε, hε, hh⟩ := h U hU
              exact ⟨ε, hε, fun M hM => hh M (hSolPlus ε hε.le hM)⟩
          exact ⟨key, key.trans (and_congr_right fun _ => and_congr_right fun _ => hCeq)⟩
