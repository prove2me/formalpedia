-- Prove2me | solution 1 for DualityStability.StrongDuality.Supplement.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:26:14.499071+00:00
-- url     : https://prove2.me/submissions/bef2c028-5df3-4483-8349-bdb5e36b7e9d

import Definitions.hex_08.hex_07.Def_DualityStability_StrongDuality_Supplement_Normal

open DualityStability
open DualityStability.StrongDuality
open DualityStability.StrongDuality.Supplement

open DualityStability.StrongDuality

variable {E E' F F' : Type*}
  [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [TopologicalSpace E'] [AddCommGroup E'] [Module ℝ E']
  [IsTopologicalAddGroup E'] [ContinuousSMul ℝ E'] [LocallyConvexSpace ℝ E'] [T2Space E']
  [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [TopologicalSpace F'] [AddCommGroup F'] [Module ℝ F']
  [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F'] [LocallyConvexSpace ℝ F'] [T2Space F']

/-- Theorem 7, p. 181: (P) is normal with `inf (P)` finite iff (P*) is normal with
`sup (P*)` finite; in that case `inf (P) = sup (P*)`; conversely `inf (P) = sup (P*)`
implies that (P) and (P*) are both normal. -/
theorem solution (p : Program E E' F F') :
    ((PrimalNormal p ∧ p.h 0 ≠ ⊤ ∧ p.h 0 ≠ ⊥) ↔
        (DualNormal p ∧ p.dualValue ≠ ⊤ ∧ p.dualValue ≠ ⊥)) ∧
      ((PrimalNormal p ∧ p.h 0 ≠ ⊤ ∧ p.h 0 ≠ ⊥) → p.h 0 = p.dualValue) ∧
      (p.h 0 = p.dualValue → PrimalNormal p ∧ DualNormal p) := by
        have L_F : ∀ (π : F →ₗ[ℝ] F' →ₗ[ℝ] ℝ), (∀ l : F →L[ℝ] ℝ, ∃ x' : F', ∀ x, l x = π x x') →
          ∀ (φ : F → EReal), EpiConvex φ → ∀ (x0 : F) (r r' : ℝ), r < r' →
          (∀ᶠ x in nhds x0, (r' : EReal) < φ x) →
          ((∃ c : ℝ, ∃ᶠ x in nhds x0, φ x ≤ c) ∨ ∃ x1' : F', ∃ b1 : ℝ, ∀ x, ((π x x1' + b1 : ℝ) : EReal) ≤ φ x) →
          ∃ x' : F', ∃ b : ℝ, (∀ x, ((π x x' + b : ℝ) : EReal) ≤ φ x) ∧ r < π x0 x' + b := by
          intro π hrep
          intro φ hφ x0 r r' hrr' hev hdisj
          have hSc : Convex ℝ (closure {q : F × ℝ | φ q.1 ≤ (q.2 : EReal)}) := hφ.closure
          have hnot : ((x0, r) : F × ℝ) ∉ closure {q : F × ℝ | φ q.1 ≤ (q.2 : EReal)} := by
            rw [mem_closure_iff_nhds]; push_neg
            refine ⟨{x | (r' : EReal) < φ x} ×ˢ Set.Iio r', prod_mem_nhds hev (Iio_mem_nhds hrr'), ?_⟩
            ext ⟨x, s⟩
            simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_setOf_eq, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_and]
            rintro ⟨h1, h2⟩ h3
            have : (r' : EReal) < s := lt_of_lt_of_le h1 h3
            exact absurd (EReal.coe_lt_coe_iff.mp this) (not_lt.mpr h2.le)
          obtain ⟨Lf, u, hLu, hS⟩ := geometric_hahn_banach_point_closed hSc isClosed_closure hnot
          have hepi : ∀ x (t : ℝ), φ x ≤ t → u < Lf (x, t) := fun x t h => hS _ (subset_closure h)
          have hLf : ∀ (x : F) (t : ℝ), Lf (x, t) = Lf (x, 0) + t * Lf (0, 1) := by
            intro x t
            have : ((x, t) : F × ℝ) = (x, 0) + t • ((0 : F), (1 : ℝ)) := by ext <;> simp
            rw [this, map_add, map_smul, smul_eq_mul]
          set β := Lf (0, 1) with hβdef
          set l : F →L[ℝ] ℝ := Lf.comp (ContinuousLinearMap.inl ℝ F ℝ) with hl
          have hlx : ∀ x, l x = Lf (x, 0) := fun x => by simp [hl]
          rw [hLf] at hLu
          by_cases hβ : 0 < β
          · obtain ⟨x', hx'⟩ := hrep ((-β⁻¹) • l)
            refine ⟨x', u / β, ?_, ?_⟩
            · intro x
              by_contra hlt
              push_neg at hlt
              have h1 := hepi x (π x x' + u / β) hlt.le
              rw [hLf, ← hx', ContinuousLinearMap.smul_apply, hlx, smul_eq_mul] at h1
              have : Lf (x, 0) + (-β⁻¹ * Lf (x, 0) + u / β) * β = u := by field_simp; ring
              linarith
            · rw [← hx', ContinuousLinearMap.smul_apply, hlx, smul_eq_mul]
              have : r < (u - Lf (x0, 0)) / β := by rw [lt_div_iff₀ hβ]; linarith
              have e : -β⁻¹ * Lf (x0, 0) + u / β = (u - Lf (x0, 0)) / β := by field_simp; ring
              linarith
          · push_neg at hβ
            rcases hdisj with ⟨c, hc⟩ | ⟨x1', b1, hmin⟩
            · exfalso
              have hcont : Continuous (fun x : F => Lf (x, c)) := Lf.continuous.comp (Continuous.prodMk_left c)
              have hrc : r' < c := by
                obtain ⟨x, hx1, hx2⟩ := (hc.and_eventually hev).exists
                exact EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le hx2 hx1)
              have hge : u ≤ Lf (x0, c) := by
                by_contra hlt; push_neg at hlt
                have hev2 : ∀ᶠ x in nhds x0, Lf (x, c) < u := hcont.continuousAt.eventually (gt_mem_nhds hlt)
                obtain ⟨x, hx1, hx2⟩ := (hc.and_eventually hev2).exists
                exact absurd (hepi x c hx1) (not_lt.mpr hx2.le)
              rw [hLf] at hge
              nlinarith
            · by_cases hdom : ∃ xw, φ xw ≠ ⊤
              · obtain ⟨xw, hxw⟩ := hdom
                obtain ⟨t0, ht0, -⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hxw)
                have hβ0 : β = 0 := by
                  by_contra hne
                  have hneg : β < 0 := lt_of_le_of_ne hβ hne
                  set s := (Lf (xw, 0) + t0 * β - u) / (-β)
                  have hs : 0 ≤ s := by
                    apply div_nonneg _ (by linarith)
                    have := hepi xw t0 ht0.le; rw [hLf] at this; linarith
                  have := hepi xw (t0 + s) (ht0.le.trans (by exact_mod_cast (by linarith : t0 ≤ t0 + s)))
                  rw [hLf] at this
                  have e : Lf (xw, 0) + (t0 + s) * β = u := by
                    simp only [s]; field_simp; ring
                  linarith
                have hdomu : ∀ x, φ x ≠ ⊤ → u < Lf (x, 0) := by
                  intro x hx
                  obtain ⟨t, ht, -⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hx)
                  have := hepi x t ht.le; rw [hLf, hβ0] at this; linarith
                rw [hβ0] at hLu
                have hd : 0 < u - Lf (x0, 0) := by linarith
                set lam := max 0 ((r + 1 - π x0 x1' - b1) / (u - Lf (x0, 0)))
                have hlam0 : 0 ≤ lam := le_max_left _ _
                have hlam1 : r + 1 - π x0 x1' - b1 ≤ lam * (u - Lf (x0, 0)) := by
                  rw [← div_le_iff₀ hd]; exact le_max_right _ _
                obtain ⟨x2', hx2'⟩ := hrep ((-lam) • l)
                refine ⟨x1' + x2', b1 + lam * u, ?_, ?_⟩
                · intro x
                  by_cases hx : φ x = ⊤
                  · rw [hx]; exact le_top
                  · refine le_trans ?_ (hmin x)
                    have := hdomu x hx
                    have h2 := hx2' x
                    rw [ContinuousLinearMap.smul_apply, hlx, smul_eq_mul] at h2
                    rw [map_add, ← h2]
                    exact_mod_cast (by nlinarith : π x x1' + -lam * Lf (x, 0) + (b1 + lam * u) ≤ π x x1' + b1)
                · have h2 := hx2' x0
                  rw [ContinuousLinearMap.smul_apply, hlx, smul_eq_mul] at h2
                  rw [map_add, ← h2]
                  nlinarith
              · push_neg at hdom
                refine ⟨x1', r + 1 - π x0 x1', fun x => by rw [hdom x]; exact le_top, by linarith⟩
        have L_E : ∀ (π : E →ₗ[ℝ] E' →ₗ[ℝ] ℝ), (∀ l : E →L[ℝ] ℝ, ∃ x' : E', ∀ x, l x = π x x') →
          ∀ (φ : E → EReal), EpiConvex φ → ∀ (x0 : E) (r r' : ℝ), r < r' →
          (∀ᶠ x in nhds x0, (r' : EReal) < φ x) →
          ((∃ c : ℝ, ∃ᶠ x in nhds x0, φ x ≤ c) ∨ ∃ x1' : E', ∃ b1 : ℝ, ∀ x, ((π x x1' + b1 : ℝ) : EReal) ≤ φ x) →
          ∃ x' : E', ∃ b : ℝ, (∀ x, ((π x x' + b : ℝ) : EReal) ≤ φ x) ∧ r < π x0 x' + b := by
          intro π hrep
          intro φ hφ x0 r r' hrr' hev hdisj
          have hSc : Convex ℝ (closure {q : E × ℝ | φ q.1 ≤ (q.2 : EReal)}) := hφ.closure
          have hnot : ((x0, r) : E × ℝ) ∉ closure {q : E × ℝ | φ q.1 ≤ (q.2 : EReal)} := by
            rw [mem_closure_iff_nhds]; push_neg
            refine ⟨{x | (r' : EReal) < φ x} ×ˢ Set.Iio r', prod_mem_nhds hev (Iio_mem_nhds hrr'), ?_⟩
            ext ⟨x, s⟩
            simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_setOf_eq, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_and]
            rintro ⟨h1, h2⟩ h3
            have : (r' : EReal) < s := lt_of_lt_of_le h1 h3
            exact absurd (EReal.coe_lt_coe_iff.mp this) (not_lt.mpr h2.le)
          obtain ⟨Lf, u, hLu, hS⟩ := geometric_hahn_banach_point_closed hSc isClosed_closure hnot
          have hepi : ∀ x (t : ℝ), φ x ≤ t → u < Lf (x, t) := fun x t h => hS _ (subset_closure h)
          have hLf : ∀ (x : E) (t : ℝ), Lf (x, t) = Lf (x, 0) + t * Lf (0, 1) := by
            intro x t
            have : ((x, t) : E × ℝ) = (x, 0) + t • ((0 : E), (1 : ℝ)) := by ext <;> simp
            rw [this, map_add, map_smul, smul_eq_mul]
          set β := Lf (0, 1) with hβdef
          set l : E →L[ℝ] ℝ := Lf.comp (ContinuousLinearMap.inl ℝ E ℝ) with hl
          have hlx : ∀ x, l x = Lf (x, 0) := fun x => by simp [hl]
          rw [hLf] at hLu
          by_cases hβ : 0 < β
          · obtain ⟨x', hx'⟩ := hrep ((-β⁻¹) • l)
            refine ⟨x', u / β, ?_, ?_⟩
            · intro x
              by_contra hlt
              push_neg at hlt
              have h1 := hepi x (π x x' + u / β) hlt.le
              rw [hLf, ← hx', ContinuousLinearMap.smul_apply, hlx, smul_eq_mul] at h1
              have : Lf (x, 0) + (-β⁻¹ * Lf (x, 0) + u / β) * β = u := by field_simp; ring
              linarith
            · rw [← hx', ContinuousLinearMap.smul_apply, hlx, smul_eq_mul]
              have : r < (u - Lf (x0, 0)) / β := by rw [lt_div_iff₀ hβ]; linarith
              have e : -β⁻¹ * Lf (x0, 0) + u / β = (u - Lf (x0, 0)) / β := by field_simp; ring
              linarith
          · push_neg at hβ
            rcases hdisj with ⟨c, hc⟩ | ⟨x1', b1, hmin⟩
            · exfalso
              have hcont : Continuous (fun x : E => Lf (x, c)) := Lf.continuous.comp (Continuous.prodMk_left c)
              have hrc : r' < c := by
                obtain ⟨x, hx1, hx2⟩ := (hc.and_eventually hev).exists
                exact EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le hx2 hx1)
              have hge : u ≤ Lf (x0, c) := by
                by_contra hlt; push_neg at hlt
                have hev2 : ∀ᶠ x in nhds x0, Lf (x, c) < u := hcont.continuousAt.eventually (gt_mem_nhds hlt)
                obtain ⟨x, hx1, hx2⟩ := (hc.and_eventually hev2).exists
                exact absurd (hepi x c hx1) (not_lt.mpr hx2.le)
              rw [hLf] at hge
              nlinarith
            · by_cases hdom : ∃ xw, φ xw ≠ ⊤
              · obtain ⟨xw, hxw⟩ := hdom
                obtain ⟨t0, ht0, -⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hxw)
                have hβ0 : β = 0 := by
                  by_contra hne
                  have hneg : β < 0 := lt_of_le_of_ne hβ hne
                  set s := (Lf (xw, 0) + t0 * β - u) / (-β)
                  have hs : 0 ≤ s := by
                    apply div_nonneg _ (by linarith)
                    have := hepi xw t0 ht0.le; rw [hLf] at this; linarith
                  have := hepi xw (t0 + s) (ht0.le.trans (by exact_mod_cast (by linarith : t0 ≤ t0 + s)))
                  rw [hLf] at this
                  have e : Lf (xw, 0) + (t0 + s) * β = u := by
                    simp only [s]; field_simp; ring
                  linarith
                have hdomu : ∀ x, φ x ≠ ⊤ → u < Lf (x, 0) := by
                  intro x hx
                  obtain ⟨t, ht, -⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hx)
                  have := hepi x t ht.le; rw [hLf, hβ0] at this; linarith
                rw [hβ0] at hLu
                have hd : 0 < u - Lf (x0, 0) := by linarith
                set lam := max 0 ((r + 1 - π x0 x1' - b1) / (u - Lf (x0, 0)))
                have hlam0 : 0 ≤ lam := le_max_left _ _
                have hlam1 : r + 1 - π x0 x1' - b1 ≤ lam * (u - Lf (x0, 0)) := by
                  rw [← div_le_iff₀ hd]; exact le_max_right _ _
                obtain ⟨x2', hx2'⟩ := hrep ((-lam) • l)
                refine ⟨x1' + x2', b1 + lam * u, ?_, ?_⟩
                · intro x
                  by_cases hx : φ x = ⊤
                  · rw [hx]; exact le_top
                  · refine le_trans ?_ (hmin x)
                    have := hdomu x hx
                    have h2 := hx2' x
                    rw [ContinuousLinearMap.smul_apply, hlx, smul_eq_mul] at h2
                    rw [map_add, ← h2]
                    exact_mod_cast (by nlinarith : π x x1' + -lam * Lf (x, 0) + (b1 + lam * u) ≤ π x x1' + b1)
                · have h2 := hx2' x0
                  rw [ContinuousLinearMap.smul_apply, hlx, smul_eq_mul] at h2
                  rw [map_add, ← h2]
                  nlinarith
              · push_neg at hdom
                refine ⟨x1', r + 1 - π x0 x1', fun x => by rw [hdom x]; exact le_top, by linarith⟩
        have L_E' : ∀ (π : E' →ₗ[ℝ] E →ₗ[ℝ] ℝ), (∀ l : E' →L[ℝ] ℝ, ∃ x' : E, ∀ x, l x = π x x') →
          ∀ (φ : E' → EReal), EpiConvex φ → ∀ (x0 : E') (r r' : ℝ), r < r' →
          (∀ᶠ x in nhds x0, (r' : EReal) < φ x) →
          ((∃ c : ℝ, ∃ᶠ x in nhds x0, φ x ≤ c) ∨ ∃ x1' : E, ∃ b1 : ℝ, ∀ x, ((π x x1' + b1 : ℝ) : EReal) ≤ φ x) →
          ∃ x' : E, ∃ b : ℝ, (∀ x, ((π x x' + b : ℝ) : EReal) ≤ φ x) ∧ r < π x0 x' + b := by
          intro π hrep
          intro φ hφ x0 r r' hrr' hev hdisj
          have hSc : Convex ℝ (closure {q : E' × ℝ | φ q.1 ≤ (q.2 : EReal)}) := hφ.closure
          have hnot : ((x0, r) : E' × ℝ) ∉ closure {q : E' × ℝ | φ q.1 ≤ (q.2 : EReal)} := by
            rw [mem_closure_iff_nhds]; push_neg
            refine ⟨{x | (r' : EReal) < φ x} ×ˢ Set.Iio r', prod_mem_nhds hev (Iio_mem_nhds hrr'), ?_⟩
            ext ⟨x, s⟩
            simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_setOf_eq, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_and]
            rintro ⟨h1, h2⟩ h3
            have : (r' : EReal) < s := lt_of_lt_of_le h1 h3
            exact absurd (EReal.coe_lt_coe_iff.mp this) (not_lt.mpr h2.le)
          obtain ⟨Lf, u, hLu, hS⟩ := geometric_hahn_banach_point_closed hSc isClosed_closure hnot
          have hepi : ∀ x (t : ℝ), φ x ≤ t → u < Lf (x, t) := fun x t h => hS _ (subset_closure h)
          have hLf : ∀ (x : E') (t : ℝ), Lf (x, t) = Lf (x, 0) + t * Lf (0, 1) := by
            intro x t
            have : ((x, t) : E' × ℝ) = (x, 0) + t • ((0 : E'), (1 : ℝ)) := by ext <;> simp
            rw [this, map_add, map_smul, smul_eq_mul]
          set β := Lf (0, 1) with hβdef
          set l : E' →L[ℝ] ℝ := Lf.comp (ContinuousLinearMap.inl ℝ E' ℝ) with hl
          have hlx : ∀ x, l x = Lf (x, 0) := fun x => by simp [hl]
          rw [hLf] at hLu
          by_cases hβ : 0 < β
          · obtain ⟨x', hx'⟩ := hrep ((-β⁻¹) • l)
            refine ⟨x', u / β, ?_, ?_⟩
            · intro x
              by_contra hlt
              push_neg at hlt
              have h1 := hepi x (π x x' + u / β) hlt.le
              rw [hLf, ← hx', ContinuousLinearMap.smul_apply, hlx, smul_eq_mul] at h1
              have : Lf (x, 0) + (-β⁻¹ * Lf (x, 0) + u / β) * β = u := by field_simp; ring
              linarith
            · rw [← hx', ContinuousLinearMap.smul_apply, hlx, smul_eq_mul]
              have : r < (u - Lf (x0, 0)) / β := by rw [lt_div_iff₀ hβ]; linarith
              have e : -β⁻¹ * Lf (x0, 0) + u / β = (u - Lf (x0, 0)) / β := by field_simp; ring
              linarith
          · push_neg at hβ
            rcases hdisj with ⟨c, hc⟩ | ⟨x1', b1, hmin⟩
            · exfalso
              have hcont : Continuous (fun x : E' => Lf (x, c)) := Lf.continuous.comp (Continuous.prodMk_left c)
              have hrc : r' < c := by
                obtain ⟨x, hx1, hx2⟩ := (hc.and_eventually hev).exists
                exact EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le hx2 hx1)
              have hge : u ≤ Lf (x0, c) := by
                by_contra hlt; push_neg at hlt
                have hev2 : ∀ᶠ x in nhds x0, Lf (x, c) < u := hcont.continuousAt.eventually (gt_mem_nhds hlt)
                obtain ⟨x, hx1, hx2⟩ := (hc.and_eventually hev2).exists
                exact absurd (hepi x c hx1) (not_lt.mpr hx2.le)
              rw [hLf] at hge
              nlinarith
            · by_cases hdom : ∃ xw, φ xw ≠ ⊤
              · obtain ⟨xw, hxw⟩ := hdom
                obtain ⟨t0, ht0, -⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hxw)
                have hβ0 : β = 0 := by
                  by_contra hne
                  have hneg : β < 0 := lt_of_le_of_ne hβ hne
                  set s := (Lf (xw, 0) + t0 * β - u) / (-β)
                  have hs : 0 ≤ s := by
                    apply div_nonneg _ (by linarith)
                    have := hepi xw t0 ht0.le; rw [hLf] at this; linarith
                  have := hepi xw (t0 + s) (ht0.le.trans (by exact_mod_cast (by linarith : t0 ≤ t0 + s)))
                  rw [hLf] at this
                  have e : Lf (xw, 0) + (t0 + s) * β = u := by
                    simp only [s]; field_simp; ring
                  linarith
                have hdomu : ∀ x, φ x ≠ ⊤ → u < Lf (x, 0) := by
                  intro x hx
                  obtain ⟨t, ht, -⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hx)
                  have := hepi x t ht.le; rw [hLf, hβ0] at this; linarith
                rw [hβ0] at hLu
                have hd : 0 < u - Lf (x0, 0) := by linarith
                set lam := max 0 ((r + 1 - π x0 x1' - b1) / (u - Lf (x0, 0)))
                have hlam0 : 0 ≤ lam := le_max_left _ _
                have hlam1 : r + 1 - π x0 x1' - b1 ≤ lam * (u - Lf (x0, 0)) := by
                  rw [← div_le_iff₀ hd]; exact le_max_right _ _
                obtain ⟨x2', hx2'⟩ := hrep ((-lam) • l)
                refine ⟨x1' + x2', b1 + lam * u, ?_, ?_⟩
                · intro x
                  by_cases hx : φ x = ⊤
                  · rw [hx]; exact le_top
                  · refine le_trans ?_ (hmin x)
                    have := hdomu x hx
                    have h2 := hx2' x
                    rw [ContinuousLinearMap.smul_apply, hlx, smul_eq_mul] at h2
                    rw [map_add, ← h2]
                    exact_mod_cast (by nlinarith : π x x1' + -lam * Lf (x, 0) + (b1 + lam * u) ≤ π x x1' + b1)
                · have h2 := hx2' x0
                  rw [ContinuousLinearMap.smul_apply, hlx, smul_eq_mul] at h2
                  rw [map_add, ← h2]
                  nlinarith
              · push_neg at hdom
                refine ⟨x1', r + 1 - π x0 x1', fun x => by rw [hdom x]; exact le_top, by linarith⟩
        have hreal : ∀ e : EReal, e ≠ ⊤ → e ≠ ⊥ → ∃ a : ℝ, e = a :=
          fun e h1 h2 => ⟨e.toReal, (EReal.coe_toReal h1 h2).symm⟩
        have hgstar : ∀ y', p.gstar y' ≠ ⊤ := by
          intro y'
          obtain ⟨y1, hy1⟩ := p.g_some_finite
          obtain ⟨c, hc⟩ := hreal _ (p.g_no_pos_inf y1) hy1
          refine ne_top_of_le_ne_top ?_ (iInf_le _ y1)
          rw [hc, ← EReal.coe_sub]; exact EReal.coe_ne_top _
        have hfstar : ∀ x', p.fstar x' ≠ ⊥ := by
          intro x'
          obtain ⟨x1, hx1⟩ := p.f_some_finite
          obtain ⟨c, hc⟩ := hreal _ hx1 (p.f_no_neg_inf x1)
          refine ne_bot_of_le_ne_bot ?_ (le_iSup (fun x => (p.ePair.pair x x' : EReal) - p.f x) x1)
          rw [hc, ← EReal.coe_sub]; exact EReal.coe_ne_bot _
        have hterm : ∀ y' z', -p.gstar y' - -p.fstar (p.Astar y' - z') = -p.gstar y' + p.fstar (p.Astar y' - z') := by
          intro y' z'; rw [sub_eq_add_neg, neg_neg]
        have hF2 : p.dualH 0 = -p.dualValue := by
          have hneg : ∀ y', -p.dualAt y' = -p.gstar y' - -p.fstar (p.Astar y' - 0) := by
            intro y'
            rw [hterm, sub_zero, Program.dualAt, EReal.neg_sub (Or.inr (hfstar _)) (Or.inl (hgstar _))]
          apply le_antisymm
          · rw [EReal.le_neg]
            apply iSup_le; intro y'
            rw [EReal.le_neg, hneg]
            exact iInf_le (fun y' => -p.gstar y' - -p.fstar (p.Astar y' - 0)) y'
          · apply le_iInf; intro y'
            rw [← hneg]; exact EReal.neg_le_neg_iff.mpr (le_iSup (fun y' => p.dualAt y') y')
        -- liminf of a constant plus a continuous real function
        have hlimF : ∀ (e : EReal) (ψf : F → ℝ), Continuous ψf → ψf 0 = 0 → ∀ (φ : F → EReal),
            (∀ z, e + (ψf z : EReal) ≤ φ z) → e ≤ Filter.liminf φ (nhds 0) := by
          intro e ψf hc h0 φ hle
          have ht : Filter.Tendsto (fun z => e + (ψf z : EReal)) (nhds 0) (nhds (e + 0)) := by
            have h1 : Filter.Tendsto (fun z => (ψf z : EReal)) (nhds 0) (nhds ((0:ℝ) : EReal)) := by
              rw [← h0]; exact (continuous_coe_real_ereal.comp hc).tendsto 0
            exact (EReal.continuousAt_add (Or.inr (by simp)) (Or.inr (by simp))).tendsto.comp
              (tendsto_const_nhds.prodMk_nhds h1)
          rw [← add_zero e, ← ht.liminf_eq]
          exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hle)
        have hlimE' : ∀ (e : EReal) (ψf : E' → ℝ), Continuous ψf → ψf 0 = 0 → ∀ (φ : E' → EReal),
            (∀ z, e + (ψf z : EReal) ≤ φ z) → e ≤ Filter.liminf φ (nhds 0) := by
          intro e ψf hc h0 φ hle
          have ht : Filter.Tendsto (fun z => e + (ψf z : EReal)) (nhds 0) (nhds (e + 0)) := by
            have h1 : Filter.Tendsto (fun z => (ψf z : EReal)) (nhds 0) (nhds ((0:ℝ) : EReal)) := by
              rw [← h0]; exact (continuous_coe_real_ereal.comp hc).tendsto 0
            exact (EReal.continuousAt_add (Or.inr (by simp)) (Or.inr (by simp))).tendsto.comp
              (tendsto_const_nhds.prodMk_nhds h1)
          rw [← add_zero e, ← ht.liminf_eq]
          exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hle)
        have hF3 : p.dualValue ≤ Filter.liminf p.h (nhds 0) := by
          apply iSup_le; intro y'
          apply hlimF (p.dualAt y') (fun z => p.fPair.pair z y') (p.fPair.continuous_left y') (by simp)
          intro z
          apply le_iInf; intro x
          show p.dualAt y' + _ ≤ p.f x - p.g (p.A x - z)
          by_cases hf : p.f x = ⊤
          · rw [hf, EReal.top_sub (p.g_no_pos_inf _)]; exact le_top
          by_cases hg : p.g (p.A x - z) = ⊥
          · rw [hg, EReal.sub_bot (p.f_no_neg_inf _)]; exact le_top
          obtain ⟨a, ha⟩ := hreal _ hf (p.f_no_neg_inf x)
          obtain ⟨c, hc⟩ := hreal _ (p.g_no_pos_inf _) hg
          have h1 : p.gstar y' ≤ ((p.fPair.pair (p.A x - z) y' - c : ℝ) : EReal) := by
            rw [EReal.coe_sub, ← hc]; exact iInf_le (fun y => (p.fPair.pair y y' : EReal) - p.g y) _
          have h2 : ((p.ePair.pair x (p.Astar y') - a : ℝ) : EReal) ≤ p.fstar (p.Astar y') := by
            rw [EReal.coe_sub, ← ha]; exact le_iSup (fun x => (p.ePair.pair x (p.Astar y') : EReal) - p.f x) x
          have h3 := add_le_add (EReal.sub_le_sub h1 h2) (le_refl ((p.fPair.pair z y' : ℝ) : EReal))
          refine le_trans h3 (le_of_eq ?_)
          rw [ha, hc, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
          congr 1
          rw [← p.adjoint]; simp only [map_sub, LinearMap.sub_apply]; ring
        have hF7 : -p.h 0 ≤ Filter.liminf p.dualH (nhds 0) := by
          rw [EReal.neg_le]
          apply le_iInf; intro x
          rw [← EReal.neg_le]
          apply hlimE' (-p.primalAt 0 x) (fun z' => -p.ePair.pair x z')
            ((p.ePair.continuous_right x).neg) (by simp)
          intro z'
          apply le_iInf; intro y'
          rw [hterm]
          show -(p.f x - p.g (p.A x - 0)) + _ ≤ _
          rw [sub_zero]
          by_cases hf : p.f x = ⊤
          · rw [hf, EReal.top_sub (p.g_no_pos_inf _)]; simp
          by_cases hg : p.g (p.A x) = ⊥
          · rw [hg, EReal.sub_bot (p.f_no_neg_inf _)]; simp
          obtain ⟨a, ha⟩ := hreal _ hf (p.f_no_neg_inf x)
          obtain ⟨c, hc⟩ := hreal _ (p.g_no_pos_inf _) hg
          have h1 : p.gstar y' ≤ ((p.fPair.pair (p.A x) y' - c : ℝ) : EReal) := by
            rw [EReal.coe_sub, ← hc]; exact iInf_le (fun y => (p.fPair.pair y y' : EReal) - p.g y) _
          have h2 : ((p.ePair.pair x (p.Astar y' - z') - a : ℝ) : EReal) ≤ p.fstar (p.Astar y' - z') := by
            rw [EReal.coe_sub, ← ha]; exact le_iSup (fun x => (p.ePair.pair x (p.Astar y' - z') : EReal) - p.f x) x
          refine le_trans (le_of_eq ?_) (add_le_add (EReal.neg_le_neg_iff.mpr h1) h2)
          rw [ha, hc, ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add]
          congr 1
          rw [p.adjoint]; simp only [map_sub, LinearMap.sub_apply]; ring
        have hconvh : EpiConvex p.h := by
          intro q1 hq1 q2 hq2 a b ha hb hab
          obtain ⟨z1, t1⟩ := q1
          obtain ⟨z2, t2⟩ := q2
          simp only [Set.mem_setOf_eq] at hq1 hq2
          show p.h (a • z1 + b • z2) ≤ ((a * t1 + b * t2 : ℝ) : EReal)
          rw [← EReal.le_of_forall_lt_iff_le]
          intro w hw
          have hw' : a * t1 + b * t2 < w := EReal.coe_lt_coe_iff.mp hw
          set ε := w - (a * t1 + b * t2)
          have hε : 0 < ε := by simp only [ε]; linarith
          have hx : ∀ (z : F) (t : ℝ), p.h z ≤ t → ∃ (x : E) (α c : ℝ), p.f x = (α : EReal) ∧ p.g (p.A x - z) = (c : EReal) ∧ α - c < t + ε := by
            intro z t hzt
            have : p.h z < ((t + ε : ℝ) : EReal) := lt_of_le_of_lt hzt (EReal.coe_lt_coe_iff.mpr (by linarith))
            obtain ⟨x, hx⟩ := iInf_lt_iff.mp this
            have hf : p.f x ≠ ⊤ := by
              intro h; simp only [Program.primalAt, h, EReal.top_sub (p.g_no_pos_inf _)] at hx; exact absurd hx (not_lt.mpr le_top)
            have hg : p.g (p.A x - z) ≠ ⊥ := by
              intro h; simp only [Program.primalAt, h, EReal.sub_bot (p.f_no_neg_inf _)] at hx; exact absurd hx (not_lt.mpr le_top)
            obtain ⟨α, hα⟩ := hreal _ hf (p.f_no_neg_inf x)
            obtain ⟨c, hc⟩ := hreal _ (p.g_no_pos_inf _) hg
            refine ⟨x, α, c, hα, hc, ?_⟩
            simp only [Program.primalAt, hα, hc, ← EReal.coe_sub] at hx
            exact EReal.coe_lt_coe_iff.mp hx
          obtain ⟨x1, α1, c1, hα1, hc1, h1⟩ := hx z1 t1 hq1
          obtain ⟨x2, α2, c2, hα2, hc2, h2⟩ := hx z2 t2 hq2
          have hfc : p.f (a • x1 + b • x2) ≤ ((a * α1 + b * α2 : ℝ) : EReal) := by
            have := p.f_convex (x := (x1, α1)) (y := (x2, α2)) (by simp [hα1]) (by simp [hα2]) ha hb hab
            simpa using this
          have hgc : -p.g (a • (p.A x1 - z1) + b • (p.A x2 - z2)) ≤ ((a * (-c1) + b * (-c2) : ℝ) : EReal) := by
            have := p.g_concave (x := (p.A x1 - z1, -c1)) (y := (p.A x2 - z2, -c2)) (by simp [hc1]) (by simp [hc2]) ha hb hab
            simpa using this
          have harg : p.A (a • x1 + b • x2) - (a • z1 + b • z2) = a • (p.A x1 - z1) + b • (p.A x2 - z2) := by
            simp only [map_add, map_smul, smul_sub]; abel
          refine le_trans (iInf_le _ (a • x1 + b • x2)) ?_
          show p.f _ - p.g _ ≤ _
          rw [harg, sub_eq_add_neg]
          refine le_trans (add_le_add hfc hgc) ?_
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]
          nlinarith
        have hconvψ : EpiConvex p.dualH := by
          intro q1 hq1 q2 hq2 a b ha hb hab
          obtain ⟨z1, t1⟩ := q1
          obtain ⟨z2, t2⟩ := q2
          simp only [Set.mem_setOf_eq] at hq1 hq2
          show p.dualH (a • z1 + b • z2) ≤ ((a * t1 + b * t2 : ℝ) : EReal)
          rw [← EReal.le_of_forall_lt_iff_le]
          intro w hw
          have hw' : a * t1 + b * t2 < w := EReal.coe_lt_coe_iff.mp hw
          set ε := w - (a * t1 + b * t2)
          have hε : 0 < ε := by simp only [ε]; linarith
          have hx : ∀ (z : E') (t : ℝ), p.dualH z ≤ t → ∃ (y' : F') (G S : ℝ), p.gstar y' = (G : EReal) ∧ p.fstar (p.Astar y' - z) = (S : EReal) ∧ -G + S < t + ε := by
            intro z t hzt
            have : p.dualH z < ((t + ε : ℝ) : EReal) := lt_of_le_of_lt hzt (EReal.coe_lt_coe_iff.mpr (by linarith))
            obtain ⟨y', hy⟩ := iInf_lt_iff.mp this
            rw [hterm] at hy
            have hf : p.fstar (p.Astar y' - z) ≠ ⊤ := by
              intro h; rw [h, EReal.add_top_of_ne_bot (by simpa using hgstar y')] at hy; exact absurd hy (not_lt.mpr le_top)
            have hg : p.gstar y' ≠ ⊥ := by
              intro h; rw [h, EReal.neg_bot, EReal.top_add_of_ne_bot (hfstar _)] at hy; exact absurd hy (not_lt.mpr le_top)
            obtain ⟨S, hS⟩ := hreal _ hf (hfstar _)
            obtain ⟨G, hG⟩ := hreal _ (hgstar _) hg
            refine ⟨y', G, S, hG, hS, ?_⟩
            rw [hG, hS, ← EReal.coe_neg, ← EReal.coe_add] at hy
            exact EReal.coe_lt_coe_iff.mp hy
          obtain ⟨y1, G1, S1, hG1, hS1, h1⟩ := hx z1 t1 hq1
          obtain ⟨y2, G2, S2, hG2, hS2, h2⟩ := hx z2 t2 hq2
          have hgc : ((a * G1 + b * G2 : ℝ) : EReal) ≤ p.gstar (a • y1 + b • y2) := by
            apply le_iInf; intro y
            by_cases hgy : p.g y = ⊥
            · rw [hgy, EReal.sub_bot (EReal.coe_ne_bot _)]; exact le_top
            obtain ⟨c, hc⟩ := hreal _ (p.g_no_pos_inf _) hgy
            have e1 : p.gstar y1 ≤ ((p.fPair.pair y y1 - c : ℝ) : EReal) := by
              rw [EReal.coe_sub, ← hc]; exact iInf_le (fun y0 => (p.fPair.pair y0 y1 : EReal) - p.g y0) y
            have e2 : p.gstar y2 ≤ ((p.fPair.pair y y2 - c : ℝ) : EReal) := by
              rw [EReal.coe_sub, ← hc]; exact iInf_le (fun y0 => (p.fPair.pair y0 y2 : EReal) - p.g y0) y
            rw [hG1, EReal.coe_le_coe_iff] at e1
            rw [hG2, EReal.coe_le_coe_iff] at e2
            rw [hc, ← EReal.coe_sub, EReal.coe_le_coe_iff]
            simp only [map_add, map_smul, smul_eq_mul]
            have := mul_le_mul_of_nonneg_left e1 ha
            have := mul_le_mul_of_nonneg_left e2 hb
            have hb' : b = 1 - a := by linarith
            subst hb'
            linarith
          have hfc : p.fstar (p.Astar (a • y1 + b • y2) - (a • z1 + b • z2)) ≤ ((a * S1 + b * S2 : ℝ) : EReal) := by
            apply iSup_le; intro x
            by_cases hfx : p.f x = ⊤
            · rw [hfx, EReal.sub_top]; exact bot_le
            obtain ⟨α, hα⟩ := hreal _ hfx (p.f_no_neg_inf _)
            have e1 : ((p.ePair.pair x (p.Astar y1 - z1) - α : ℝ) : EReal) ≤ p.fstar (p.Astar y1 - z1) := by
              rw [EReal.coe_sub, ← hα]; exact le_iSup (fun x => (p.ePair.pair x (p.Astar y1 - z1) : EReal) - p.f x) x
            have e2 : ((p.ePair.pair x (p.Astar y2 - z2) - α : ℝ) : EReal) ≤ p.fstar (p.Astar y2 - z2) := by
              rw [EReal.coe_sub, ← hα]; exact le_iSup (fun x => (p.ePair.pair x (p.Astar y2 - z2) : EReal) - p.f x) x
            rw [hS1, EReal.coe_le_coe_iff] at e1
            rw [hS2, EReal.coe_le_coe_iff] at e2
            rw [hα, ← EReal.coe_sub, EReal.coe_le_coe_iff]
            have m1 := mul_le_mul_of_nonneg_left e1 ha
            have m2 := mul_le_mul_of_nonneg_left e2 hb
            simp only [map_add, map_smul, map_sub, smul_eq_mul] at m1 m2 ⊢
            have hb' : b = 1 - a := by linarith
            subst hb'
            linarith
          refine le_trans (iInf_le _ (a • y1 + b • y2)) ?_
          rw [hterm]
          refine le_trans (add_le_add (EReal.neg_le_neg_iff.mpr hgc) hfc) ?_
          rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
          nlinarith
        have hrepF : ∀ l : F →L[ℝ] ℝ, ∃ y' : F', ∀ y, l y = p.fPair.pair y y' :=
          fun l => (p.fPair.represents_left l).exists
        have hrepE : ∀ l : E →L[ℝ] ℝ, ∃ x' : E', ∀ x, l x = p.ePair.pair x x' :=
          fun l => (p.ePair.represents_left l).exists
        have hrepE' : ∀ l : E' →L[ℝ] ℝ, ∃ x : E, ∀ z', l z' = p.ePair.pair.flip z' x := by
          intro l
          obtain ⟨x, hx, -⟩ := p.ePair.represents_right l
          exact ⟨x, fun z' => by rw [LinearMap.flip_apply]; exact hx z'⟩
        have hF4 : Filter.liminf p.h (nhds 0) ≠ ⊤ → Filter.liminf p.h (nhds 0) ≠ ⊥ →
            Filter.liminf p.h (nhds 0) ≤ p.dualValue := by
          intro h1 h2
          obtain ⟨cv, hcv⟩ := hreal _ h1 h2
          apply le_of_forall_lt; intro c hc
          obtain ⟨r, hcr, hr⟩ := EReal.lt_iff_exists_real_btwn.mp hc
          obtain ⟨r', hrr', hr'⟩ := EReal.lt_iff_exists_real_btwn.mp hr
          have hev := Filter.eventually_lt_of_lt_liminf hr'
          have hfreq : ∃ c : ℝ, ∃ᶠ z in nhds (0:F), p.h z ≤ c :=
            ⟨cv + 1, (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) (by rw [hcv]; exact EReal.coe_lt_coe_iff.mpr (by linarith))).mono
              fun z hz => hz.le⟩
          obtain ⟨y'', b, hmin, hb⟩ := L_F p.fPair.pair hrepF p.h hconvh 0 r r'
            (EReal.coe_lt_coe_iff.mp hrr') hev (Or.inl hfreq)
          simp only [map_zero, LinearMap.zero_apply, zero_add] at hb
          refine lt_of_lt_of_le hcr (le_trans ?_ (le_iSup (fun y' => p.dualAt y') y''))
          show (r : EReal) ≤ p.gstar y'' - p.fstar (p.Astar y'')
          have key : ∀ x y, (p.ePair.pair x (p.Astar y'') : EReal) - p.f x + b ≤ (p.fPair.pair y y'' : EReal) - p.g y := by
            intro x y
            by_cases hf : p.f x = ⊤
            · rw [hf, EReal.sub_top, EReal.bot_add]; exact bot_le
            by_cases hg : p.g y = ⊥
            · rw [hg, EReal.sub_bot (EReal.coe_ne_bot _)]; exact le_top
            obtain ⟨a, ha⟩ := hreal _ hf (p.f_no_neg_inf x)
            obtain ⟨c, hc⟩ := hreal _ (p.g_no_pos_inf _) hg
            have hm := le_trans (hmin (p.A x - y)) (iInf_le _ x)
            simp only [Program.primalAt, sub_sub_cancel, ha, hc, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hm
            rw [ha, hc, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
            rw [← p.adjoint]; simp only [map_sub, LinearMap.sub_apply] at hm; linarith
          have hle : p.fstar (p.Astar y'') ≤ p.gstar y'' - b := by
            apply iSup_le; intro x
            rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
            exact le_iInf fun y => key x y
          have hne : p.fstar (p.Astar y'') ≠ ⊤ := by
            intro h
            rw [h, top_le_iff, sub_eq_add_neg, ← EReal.coe_neg] at hle
            exact (EReal.add_lt_top (hgstar _) (EReal.coe_ne_top _)).ne hle
          obtain ⟨s, hs⟩ := hreal _ hne (hfstar _)
          rw [hs, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))] at hle
          rw [hs, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
          refine le_trans ?_ hle
          rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
        have FMf : ∀ (v : E) (α : ℝ), (α : EReal) < p.f v → ∃ (w' : E') (c1 : ℝ),
            (∀ v', ((p.ePair.pair v' w' + c1 : ℝ) : EReal) ≤ p.f v') ∧ α < p.ePair.pair v w' + c1 := by
          obtain ⟨x1, hx1⟩ := p.f_some_finite
          obtain ⟨a1, ha1⟩ := hreal _ hx1 (p.f_no_neg_inf x1)
          obtain ⟨w1, b1, hmin1, -⟩ := L_E p.ePair.pair hrepE p.f p.f_convex x1 (a1 - 1) (a1 - 1/2) (by linarith)
            (p.f_lsc x1 _ (show ((a1 - 1/2 : ℝ) : EReal) < p.f x1 by rw [ha1]; exact EReal.coe_lt_coe_iff.mpr (by linarith)))
            (Or.inl ⟨a1, Filter.frequently_iff.mpr fun hU => ⟨x1, mem_of_mem_nhds hU, ha1.le⟩⟩)
          intro v α hα
          obtain ⟨r', h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hα
          exact L_E p.ePair.pair hrepE p.f p.f_convex v α r' (EReal.coe_lt_coe_iff.mp h1) (p.f_lsc v r' h2)
            (Or.inr ⟨w1, b1, hmin1⟩)
        have FMg : ∀ (y : F) (γ : ℝ), (γ : EReal) < -p.g y → ∃ (y'' : F') (c2 : ℝ),
            (∀ y0, ((p.fPair.pair y0 y'' + c2 : ℝ) : EReal) ≤ -p.g y0) ∧ γ < p.fPair.pair y y'' + c2 := by
          obtain ⟨x1, hx1⟩ := p.g_some_finite
          obtain ⟨a1', ha1'⟩ := hreal _ (p.g_no_pos_inf x1) hx1
          have ha1 : -p.g x1 = ((-a1' : ℝ) : EReal) := by rw [ha1', EReal.coe_neg]
          obtain ⟨w1, b1, hmin1, -⟩ := L_F p.fPair.pair hrepF (fun y => -p.g y) p.g_concave x1 (-a1' - 1) (-a1' - 1/2) (by linarith)
            (p.g_usc x1 _ (show ((-a1' - 1/2 : ℝ) : EReal) < -p.g x1 by rw [ha1]; exact EReal.coe_lt_coe_iff.mpr (by linarith)))
            (Or.inl ⟨-a1', Filter.frequently_iff.mpr fun hU => ⟨x1, mem_of_mem_nhds hU, ha1.le⟩⟩)
          intro v α hα
          obtain ⟨r', h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hα
          exact L_F p.fPair.pair hrepF (fun y => -p.g y) p.g_concave v α r' (EReal.coe_lt_coe_iff.mp h1) (p.g_usc v r' h2)
            (Or.inr ⟨w1, b1, hmin1⟩)
        have hF5 : Filter.liminf p.dualH (nhds 0) ≠ ⊤ → Filter.liminf p.dualH (nhds 0) ≠ ⊥ →
            p.h 0 ≤ -Filter.liminf p.dualH (nhds 0) := by
          intro h1 h2
          obtain ⟨cv, hcv⟩ := hreal _ h1 h2
          rw [EReal.le_neg]
          apply le_of_forall_lt; intro c hc
          obtain ⟨r, hcr, hr⟩ := EReal.lt_iff_exists_real_btwn.mp hc
          obtain ⟨r', hrr', hr'⟩ := EReal.lt_iff_exists_real_btwn.mp hr
          have hev := Filter.eventually_lt_of_lt_liminf hr'
          have hfreq : ∃ c : ℝ, ∃ᶠ z in nhds (0:E'), p.dualH z ≤ c :=
            ⟨cv + 1, (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) (by rw [hcv]; exact EReal.coe_lt_coe_iff.mpr (by linarith))).mono
              fun z hz => hz.le⟩
          obtain ⟨x, b, hmin, hb⟩ := L_E' p.ePair.pair.flip hrepE' p.dualH hconvψ 0 r r'
            (EReal.coe_lt_coe_iff.mp hrr') hev (Or.inl hfreq)
          simp only [LinearMap.flip_apply, map_zero, LinearMap.zero_apply, zero_add] at hb hmin
          have hclaim : p.primalAt 0 (-x) ≤ ((-b : ℝ) : EReal) := by
            by_contra hlt
            push_neg at hlt
            have hA : p.f (-x) ≠ ⊥ := p.f_no_neg_inf _
            have hB : -p.g (p.A (-x) - 0) ≠ ⊥ := by simpa using p.g_no_pos_inf (p.A (-x) - 0)
            have hlt' : ((-b : ℝ) : EReal) < p.f (-x) + -p.g (p.A (-x) - 0) := by
              rw [← sub_eq_add_neg]; exact hlt
            have hsplit : ∃ α γ : ℝ, (α : EReal) < p.f (-x) ∧ (γ : EReal) < -p.g (p.A (-x) - 0) ∧ α + γ = -b := by
              by_cases hAt : p.f (-x) = ⊤
              · obtain ⟨γ, -, hγ⟩ := EReal.lt_iff_exists_real_btwn.mp (bot_lt_iff_ne_bot.mpr hB)
                exact ⟨-b - γ, γ, by rw [hAt]; exact EReal.coe_lt_top _, hγ, by ring⟩
              by_cases hBt : -p.g (p.A (-x) - 0) = ⊤
              · obtain ⟨α, -, hα⟩ := EReal.lt_iff_exists_real_btwn.mp (bot_lt_iff_ne_bot.mpr hA)
                exact ⟨α, -b - α, hα, by rw [hBt]; exact EReal.coe_lt_top _, by ring⟩
              obtain ⟨a', ha'⟩ := hreal _ hAt hA
              obtain ⟨c', hc'⟩ := hreal _ hBt hB
              rw [ha', hc', ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt'
              refine ⟨a' - (a' + c' + b) / 2, c' - (a' + c' + b) / 2, ?_, ?_, by ring⟩
              · rw [ha', EReal.coe_lt_coe_iff]; linarith
              · rw [hc', EReal.coe_lt_coe_iff]; linarith
            obtain ⟨α, γ, hα, hγ, hαγ⟩ := hsplit
            obtain ⟨w', c1, hm1, hc1⟩ := FMf (-x) α hα
            obtain ⟨y'', c2, hm2, hc2⟩ := FMg (p.A (-x) - 0) γ hγ
            have hg2 : ((c2 : ℝ) : EReal) ≤ p.gstar (-y'') := by
              apply le_iInf; intro y0
              by_cases hgy : p.g y0 = ⊥
              · rw [hgy, EReal.sub_bot (EReal.coe_ne_bot _)]; exact le_top
              obtain ⟨c, hc⟩ := hreal _ (p.g_no_pos_inf _) hgy
              have := hm2 y0
              rw [hc, ← EReal.coe_neg, EReal.coe_le_coe_iff] at this
              rw [hc, ← EReal.coe_sub, EReal.coe_le_coe_iff, map_neg]; linarith
            have hf1 : p.fstar w' ≤ ((-c1 : ℝ) : EReal) := by
              apply iSup_le; intro v'
              by_cases hfv : p.f v' = ⊤
              · rw [hfv, EReal.sub_top]; exact bot_le
              obtain ⟨a, ha⟩ := hreal _ hfv (p.f_no_neg_inf _)
              have := hm1 v'
              rw [ha, EReal.coe_le_coe_iff] at this
              rw [ha, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
            have hup : p.dualH (p.Astar (-y'') - w') ≤ ((-c2 + -c1 : ℝ) : EReal) := by
              refine le_trans (iInf_le _ (-y'')) ?_
              show -p.gstar (-y'') - -p.fstar (p.Astar (-y'') - (p.Astar (-y'') - w')) ≤ _
              rw [hterm, sub_sub_cancel, EReal.coe_add]
              exact add_le_add (by rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.mpr hg2) hf1
            have hlow := le_trans (hmin (p.Astar (-y'') - w')) hup
            rw [EReal.coe_le_coe_iff] at hlow
            rw [map_sub, ← p.adjoint] at hlow
            simp only [map_neg, sub_zero, LinearMap.neg_apply] at hc1 hc2 hlow
            linarith
          refine lt_of_lt_of_le hcr ?_
          rw [EReal.le_neg]
          refine le_trans (iInf_le _ (-x)) (hclaim.trans ?_)
          rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith
        have hF1a : Filter.liminf p.h (nhds 0) ≤ p.h 0 :=
          Filter.liminf_le_of_frequently_le (Filter.frequently_iff.mpr fun hU => ⟨0, mem_of_mem_nhds hU, le_rfl⟩)
        have hF1b : Filter.liminf p.dualH (nhds 0) ≤ p.dualH 0 :=
          Filter.liminf_le_of_frequently_le (Filter.frequently_iff.mpr fun hU => ⟨0, mem_of_mem_nhds hU, le_rfl⟩)
        have hfwd : (PrimalNormal p ∧ p.h 0 ≠ ⊤ ∧ p.h 0 ≠ ⊥) → p.dualValue = p.h 0 := by
          rintro ⟨hPN, hV1, hV2⟩
          unfold PrimalNormal at hPN
          refine le_antisymm (hF3.trans hF1a) ?_
          rw [hPN]; exact hF4 (hPN ▸ hV1) (hPN ▸ hV2)
        refine ⟨⟨?_, ?_⟩, fun h => (hfwd h).symm, ?_⟩
        · intro h
          have hDV := hfwd h
          obtain ⟨-, hV1, hV2⟩ := h
          refine ⟨?_, hDV ▸ hV1, hDV ▸ hV2⟩
          unfold DualNormal
          apply le_antisymm _ hF1b
          rw [hF2, hDV]; exact hF7
        · rintro ⟨hDN, hD1, hD2⟩
          unfold DualNormal at hDN
          have hc : Filter.liminf p.dualH (nhds 0) = -p.dualValue := by rw [← hDN, hF2]
          have h1 : Filter.liminf p.dualH (nhds 0) ≠ ⊤ := by rw [hc]; simpa using hD2
          have h2 : Filter.liminf p.dualH (nhds 0) ≠ ⊥ := by rw [hc]; simpa using hD1
          have hle := hF5 h1 h2
          rw [hc, neg_neg] at hle
          have hVD : p.h 0 = p.dualValue := le_antisymm hle (hF3.trans hF1a)
          exact ⟨le_antisymm (hle.trans hF3) hF1a, hVD ▸ hD1, hVD ▸ hD2⟩
        · intro hVD
          refine ⟨le_antisymm (hVD ▸ hF3) hF1a, ?_⟩
          unfold DualNormal
          apply le_antisymm _ hF1b
          rw [hF2, ← hVD]; exact hF7
