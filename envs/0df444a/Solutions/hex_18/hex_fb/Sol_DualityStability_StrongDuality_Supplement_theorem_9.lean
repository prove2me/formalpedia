-- Prove2me | solution 1 for DualityStability.StrongDuality.Supplement.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:18.077538+00:00
-- url     : https://prove2.me/submissions/7ae86797-d95f-44a0-954a-991f7594542f

import Definitions.hex_4e.hex_99.Def_DualityStability_StrongDuality_Supplement_Solution
import Definitions.hex_45.hex_ab.Def_DualityStability_StrongDuality_Supplement_KuhnTucker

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

/-- Theorem 9, p. 186: the Kuhn–Tucker function has a saddle-point iff (P) and (P*) are
stably set; in that case the saddle-points are exactly the pairs of solutions, and
(9.2) `minimax K = min (P) = max (P*)`. -/
theorem solution (p : Program E E' F F') :
    ((∃ (xb : E) (yb : F'), IsSaddlePoint p xb yb) ↔
        (StablySet p.h ∧ StablySet p.dualH)) ∧
      ((StablySet p.h ∧ StablySet p.dualH) →
        ∀ (xb : E) (yb : F'),
          IsSaddlePoint p xb yb ↔ (IsPrimalSolution p xb ∧ IsDualSolution p yb)) ∧
      ((StablySet p.h ∧ StablySet p.dualH) →
        ∀ (xb : E) (yb : F'), IsSaddlePoint p xb yb →
          kuhnTucker p xb yb = p.h 0 ∧ kuhnTucker p xb yb = p.dualValue) := by
            · have STAB : ∀ {X : Type u_3} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
                  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X],
                  ∀ (φ : X → EReal) (k : ℝ) (ℓ : X →L[ℝ] ℝ), φ 0 = k → (∀ z, (((k + ℓ z : ℝ)) : EReal) ≤ φ z) →
                    StablySet φ := by
                intro X _ _ _ _ _ φ k ℓ h0 hle
                refine ⟨by rw [h0]; exact EReal.coe_lt_top k, ?_⟩
                rintro ⟨r, hr, H⟩
                have hrk : r = k := by rw [h0] at hr; exact (EReal.coe_eq_coe_iff.1 hr).symm
                subst hrk
                have hU : ℓ ⁻¹' Set.Ioi (-1) ∈ nhds (0 : X) :=
                  ℓ.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by simp))
                obtain ⟨z, hz, hlt⟩ := H _ hU 1
                have hge : ((ℓ z : ℝ) : EReal) ≤ rightDerivative φ r z := by
                  unfold rightDerivative
                  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
                  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
                  have hb := hle (ε • z)
                  rw [map_smul, smul_eq_mul] at hb
                  induction h : φ (ε • z) with
                  | bot => rw [h] at hb; exact absurd hb (not_le.2 (EReal.bot_lt_coe _))
                  | top => rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.2 hε)]; exact le_top
                  | coe q =>
                    rw [h] at hb
                    rw [← EReal.coe_sub, ← EReal.coe_mul]
                    apply EReal.coe_le_coe_iff.2
                    have := EReal.coe_le_coe_iff.1 hb
                    rw [le_inv_mul_iff₀ hε]; linarith
                have := (hge.trans_lt hlt)
                have h1 : ℓ z < -1 := EReal.coe_lt_coe_iff.1 this
                exact absurd hz (by simp only [Set.mem_preimage, Set.mem_Ioi]; linarith)
              have STAB' : ∀ {X : Type u_2} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
                  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X],
                  ∀ (φ : X → EReal) (k : ℝ) (ℓ : X →L[ℝ] ℝ), φ 0 = k → (∀ z, (((k + ℓ z : ℝ)) : EReal) ≤ φ z) →
                    StablySet φ := by
                intro X _ _ _ _ _ φ k ℓ h0 hle
                refine ⟨by rw [h0]; exact EReal.coe_lt_top k, ?_⟩
                rintro ⟨r, hr, H⟩
                have hrk : r = k := by rw [h0] at hr; exact (EReal.coe_eq_coe_iff.1 hr).symm
                subst hrk
                have hU : ℓ ⁻¹' Set.Ioi (-1) ∈ nhds (0 : X) :=
                  ℓ.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by simp))
                obtain ⟨z, hz, hlt⟩ := H _ hU 1
                have hge : ((ℓ z : ℝ) : EReal) ≤ rightDerivative φ r z := by
                  unfold rightDerivative
                  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
                  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
                  have hb := hle (ε • z)
                  rw [map_smul, smul_eq_mul] at hb
                  induction h : φ (ε • z) with
                  | bot => rw [h] at hb; exact absurd hb (not_le.2 (EReal.bot_lt_coe _))
                  | top => rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.2 hε)]; exact le_top
                  | coe q =>
                    rw [h] at hb
                    rw [← EReal.coe_sub, ← EReal.coe_mul]
                    apply EReal.coe_le_coe_iff.2
                    have := EReal.coe_le_coe_iff.1 hb
                    rw [le_inv_mul_iff₀ hε]; linarith
                have := (hge.trans_lt hlt)
                have h1 : ℓ z < -1 := EReal.coe_lt_coe_iff.1 this
                exact absurd hz (by simp only [Set.mem_preimage, Set.mem_Ioi]; linarith)
              have HBF : ∀ {X : Type u_3} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
                  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X],
                  ∀ (φ : X → EReal) (r : ℝ), φ 0 = r → ¬ UnstablySet φ →
                  (∀ (z1 z2 : X) (a b t : ℝ), 0 < t → t < 1 → φ z1 < a → φ z2 < b →
                    φ ((1-t) • z1 + t • z2) < (((1-t)*a + t*b : ℝ) : EReal)) →
                  ∃ ℓ : X →L[ℝ] ℝ, ∀ z, (((r + ℓ z : ℝ)) : EReal) ≤ φ z := by
                intro X _ _ _ _ _ _ φ r hr hst hcvx
                unfold UnstablySet at hst
                push_neg at hst
                obtain ⟨U, hU, M, hM⟩ := hst r hr
                set M1 : ℝ := max M 1 with hM1
                have hM1pos : 0 < M1 := lt_of_lt_of_le one_pos (le_max_right _ _)
                obtain ⟨V, ⟨h0V, hVo, hVc⟩, hVU⟩ := (LocallyConvexSpace.convex_open_basis_zero ℝ X).mem_iff.1 hU
                have hray : ∀ v ∈ V, ∀ t : ℝ, 0 < t → t ≤ 1 → (((r - M1 * t : ℝ)) : EReal) ≤ φ (t • v) := by
                  intro v hv t ht0 ht1
                  by_contra hlt
                  push_neg at hlt
                  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
                  have hb2' : b < r - M1 * t := EReal.coe_lt_coe_iff.1 hb2
                  set η := r - M1 * t - b with hη
                  have hη0 : 0 < η := sub_pos.2 hb2'
                  have hrd := hM v (hVU hv)
                  have hle : rightDerivative φ r v ≤ (((-M1 - η / (2 * t)) : ℝ) : EReal) := by
                    unfold rightDerivative
                    apply Filter.liminf_le_of_frequently_le'
                    apply Filter.Eventually.frequently
                    filter_upwards [Ioo_mem_nhdsGT ht0] with s hs
                    obtain ⟨hs0, hst⟩ := hs
                    set δ := s * η / (2 * t) with hδ
                    have hδ0 : 0 < δ := div_pos (mul_pos hs0 hη0) (mul_pos two_pos ht0)
                    have hl0 : 0 < s / t := div_pos hs0 ht0
                    have hl1 : s / t < 1 := (div_lt_one ht0).2 hst
                    have hsv : s • v = (1 - s / t) • (0 : X) + (s / t) • (t • v) := by
                      rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ ht0.ne']
                    have h0lt : φ 0 < ((r + δ : ℝ) : EReal) := by
                      rw [hr]; exact EReal.coe_lt_coe_iff.2 (by linarith only [hδ0])
                    have hc := hcvx 0 (t • v) (r + δ) b (s / t) hl0 hl1 h0lt hb1
                    rw [← hsv] at hc
                    have key : ∀ q : ℝ, q < (1 - s / t) * (r + δ) + s / t * b →
                        s⁻¹ * (q - r) ≤ -M1 - η / (2 * t) := by
                      intro q hq
                      have e : (1 - s / t) * (r + δ) + s / t * b - r
                          = -s * M1 - s * η / t + (1 - s / t) * δ := by
                        rw [hη]; have hst' : s / t * t = s := div_mul_cancel₀ s ht0.ne'
                        linear_combination (-M1) * hst'
                      have e2 : (1 - s / t) * δ ≤ δ := by rw [sub_mul, one_mul]; exact sub_le_self _ (mul_pos hl0 hδ0).le
                      have e3 : q - r < s * (-M1 - η / (2 * t)) := by
                        have h5 : s * η / t = 2 * δ := by rw [hδ]; ring
                        have h6 : s * (-M1 - η / (2 * t)) = -s * M1 - δ := by rw [hδ]; ring
                        rw [h6]; linarith only [hq, e, e2, h5]
                      rw [inv_mul_le_iff₀ hs0]; exact e3.le
                    induction h : φ (s • v) with
                    | bot => rw [EReal.bot_sub, EReal.coe_mul_bot_of_pos (inv_pos.2 hs0)]; exact bot_le
                    | top => rw [h] at hc; exact absurd hc (not_lt.2 le_top)
                    | coe q =>
                      rw [h] at hc
                      rw [← EReal.coe_sub, ← EReal.coe_mul]
                      exact EReal.coe_le_coe_iff.2 (key q (EReal.coe_lt_coe_iff.1 hc))
                  have : (((-M1 - η / (2 * t)) : ℝ) : EReal) < ((-M : ℝ) : EReal) := by
                    apply EReal.coe_lt_coe_iff.2
                    have : 0 < η / (2 * t) := div_pos hη0 (mul_pos two_pos ht0)
                    have : M ≤ M1 := le_max_left _ _
                    linarith
                  exact absurd (hrd.trans hle) (not_le.2 this)
                have hVn : V ∈ nhds (0 : X) := hVo.mem_nhds h0V
                have habs : Absorbent ℝ V := absorbent_nhds_zero hVn
                have hpc : Continuous (gauge V) := continuous_gauge hVc hVn
                have hclaim : ∀ z, gauge V z < 1 → (((r - M1 * gauge V z : ℝ)) : EReal) ≤ φ z := by
                  intro z hz
                  by_contra hlt
                  push_neg at hlt
                  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
                  have hb2' : b < r - M1 * gauge V z := EReal.coe_lt_coe_iff.1 hb2
                  have hp0 : 0 ≤ gauge V z := gauge_nonneg z
                  set X0 := r - M1 * gauge V z - b with hX0
                  have hX00 : 0 < X0 := sub_pos.2 hb2'
                  set δ := min ((1 - gauge V z) / 2) (X0 / (2 * (M1 + 1))) with hδ
                  have hδ0 : 0 < δ := lt_min (by linarith only [hz]) (div_pos hX00 (mul_pos two_pos (by linarith only [hM1pos])))
                  have hδ1 : δ ≤ (1 - gauge V z) / 2 := min_le_left _ _
                  have hδ2 : δ * (2 * (M1 + 1)) ≤ X0 := (le_div_iff₀ (mul_pos two_pos (by linarith only [hM1pos]))).1 (min_le_right _ _)
                  set t := gauge V z + δ with ht
                  have ht0 : 0 < t := by linarith only [hp0, hδ0, ht]
                  have ht1 : t ≤ 1 := by linarith only [hδ1, hz, ht]
                  have hMt : b < r - M1 * t := by
                    have := mul_pos hM1pos hδ0
                    have e : M1 * t = M1 * gauge V z + M1 * δ := by rw [ht]; ring
                    linarith
                  have hvV : t⁻¹ • z ∈ V := by
                    apply setOfPred_gauge_lt_one_subset_self hVc h0V habs
                    show gauge V (t⁻¹ • z) < 1
                    rw [gauge_smul_of_nonneg (inv_nonneg.2 ht0.le), smul_eq_mul, inv_mul_lt_one₀ ht0]
                    linarith
                  have := hray _ hvV t ht0 ht1
                  rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul] at this
                  have := this.trans_lt hb1
                  exact absurd (EReal.coe_lt_coe_iff.1 this) (not_lt.2 hMt.le)
                set O : Set (X × ℝ) := {q | gauge V q.1 < 1 ∧ q.2 < r - M1 * gauge V q.1} with hO
                set S : Set (X × ℝ) := {q | φ q.1 < (q.2 : EReal)} with hS
                have hOo : IsOpen O :=
                  (isOpen_lt (hpc.comp continuous_fst) continuous_const).inter
                    (isOpen_lt continuous_snd (continuous_const.sub (continuous_const.mul (hpc.comp continuous_fst))))
                have hgc : ∀ (x y : X) (a b : ℝ), 0 ≤ a → 0 ≤ b →
                    gauge V (a • x + b • y) ≤ a * gauge V x + b * gauge V y := by
                  intro x y a b ha hb
                  refine (gauge_add_le hVc habs _ _).trans ?_
                  rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]
                have hOc : Convex ℝ O := by
                  rw [convex_iff_forall_pos]
                  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
                  have hg := hgc x.1 y.1 a b ha.le hb.le
                  refine ⟨?_, ?_⟩
                  · simp only [Prod.fst_add, Prod.smul_fst]
                    have := mul_lt_mul_of_pos_left hx1 ha
                    have := mul_lt_mul_of_pos_left hy1 hb
                    linarith
                  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                    have e1 := mul_lt_mul_of_pos_left hx2 ha
                    have e2 := mul_lt_mul_of_pos_left hy2 hb
                    have e3 := mul_le_mul_of_nonneg_left hg hM1pos.le
                    have : a * (r - M1 * gauge V x.1) + b * (r - M1 * gauge V y.1)
                        = r - M1 * (a * gauge V x.1 + b * gauge V y.1) := by
                      have hb' : b = 1 - a := by linarith only [hab]
                      subst hb'; ring
                    linarith
                have hSc : Convex ℝ S := by
                  rw [convex_iff_forall_pos]
                  rintro x hx y hy a b ha hb hab
                  have ha' : a = 1 - b := by linarith only [hab]
                  have := hcvx x.1 y.1 x.2 y.2 b hb (by linarith only [ha, hab]) hx hy
                  show φ (a • x + b • y).1 < (((a • x + b • y).2 : ℝ) : EReal)
                  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                  rw [ha']; exact this
                have hdisj : Disjoint O S := by
                  rw [Set.disjoint_left]
                  rintro q ⟨hq1, hq2⟩ hq3
                  have := (hclaim q.1 hq1).trans_lt hq3
                  exact absurd (EReal.coe_lt_coe_iff.1 this) (not_lt.2 hq2.le)
                obtain ⟨Φ, u, hΦO, hΦS⟩ := geometric_hahn_banach_open hOc hOo hSc hdisj
                set c := Φ (0, 1) with hc
                have hΦ : ∀ z a, Φ (z, a) = Φ (z, 0) + a * c := by
                  intro z a
                  have : ((z, a) : X × ℝ) = (z, 0) + a • ((0 : X), (1 : ℝ)) := by ext <;> simp
                  rw [this, map_add, map_smul, smul_eq_mul]
                have hΦ00 : Φ ((0 : X), (0 : ℝ)) = 0 := by
                  have : ((0 : X), (0 : ℝ)) = 0 := rfl
                  rw [this, map_zero]
                have hOmem : ∀ a : ℝ, a < r → ((0 : X), a) ∈ O := by
                  intro a ha
                  refine ⟨?_, ?_⟩ <;> simp [gauge_zero] <;> linarith
                have h1 := hΦO _ (hOmem (r - 1) (by linarith only []))
                have h2 := hΦS ((0 : X), r + 1) (by
                  show φ 0 < ((r + 1 : ℝ) : EReal)
                  rw [hr]; exact EReal.coe_lt_coe_iff.2 (by linarith only []))
                rw [hΦ, hΦ00] at h1 h2
                have hcpos : 0 < c := by linarith only [h1, h2]
                refine ⟨(-c⁻¹) • (Φ.comp (ContinuousLinearMap.inl ℝ X ℝ)), ?_⟩
                intro z
                rw [← EReal.le_of_forall_lt_iff_le]
                intro a ha
                apply EReal.coe_le_coe_iff.2
                have hzS := hΦS (z, a) ha
                rw [hΦ] at hzS
                simp only [ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_comp', Pi.smul_apply,
                  Function.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
                by_contra hlt
                push_neg at hlt
                have hlt' : a + Φ (z, 0) / c < r := by
                  have : -c⁻¹ * Φ (z, 0) = - (Φ (z, 0) / c) := by rw [div_eq_inv_mul]; ring
                  linarith
                have h3 := hΦO _ (hOmem _ hlt')
                rw [hΦ, hΦ00] at h3
                have : (a + Φ (z, 0) / c) * c = a * c + Φ (z, 0) := by rw [add_mul, div_mul_cancel₀ _ hcpos.ne']
                linarith
              have HBE : ∀ {X : Type u_2} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
                  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X],
                  ∀ (φ : X → EReal) (r : ℝ), φ 0 = r → ¬ UnstablySet φ →
                  (∀ (z1 z2 : X) (a b t : ℝ), 0 < t → t < 1 → φ z1 < a → φ z2 < b →
                    φ ((1-t) • z1 + t • z2) < (((1-t)*a + t*b : ℝ) : EReal)) →
                  ∃ ℓ : X →L[ℝ] ℝ, ∀ z, (((r + ℓ z : ℝ)) : EReal) ≤ φ z := by
                intro X _ _ _ _ _ _ φ r hr hst hcvx
                unfold UnstablySet at hst
                push_neg at hst
                obtain ⟨U, hU, M, hM⟩ := hst r hr
                set M1 : ℝ := max M 1 with hM1
                have hM1pos : 0 < M1 := lt_of_lt_of_le one_pos (le_max_right _ _)
                obtain ⟨V, ⟨h0V, hVo, hVc⟩, hVU⟩ := (LocallyConvexSpace.convex_open_basis_zero ℝ X).mem_iff.1 hU
                have hray : ∀ v ∈ V, ∀ t : ℝ, 0 < t → t ≤ 1 → (((r - M1 * t : ℝ)) : EReal) ≤ φ (t • v) := by
                  intro v hv t ht0 ht1
                  by_contra hlt
                  push_neg at hlt
                  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
                  have hb2' : b < r - M1 * t := EReal.coe_lt_coe_iff.1 hb2
                  set η := r - M1 * t - b with hη
                  have hη0 : 0 < η := sub_pos.2 hb2'
                  have hrd := hM v (hVU hv)
                  have hle : rightDerivative φ r v ≤ (((-M1 - η / (2 * t)) : ℝ) : EReal) := by
                    unfold rightDerivative
                    apply Filter.liminf_le_of_frequently_le'
                    apply Filter.Eventually.frequently
                    filter_upwards [Ioo_mem_nhdsGT ht0] with s hs
                    obtain ⟨hs0, hst⟩ := hs
                    set δ := s * η / (2 * t) with hδ
                    have hδ0 : 0 < δ := div_pos (mul_pos hs0 hη0) (mul_pos two_pos ht0)
                    have hl0 : 0 < s / t := div_pos hs0 ht0
                    have hl1 : s / t < 1 := (div_lt_one ht0).2 hst
                    have hsv : s • v = (1 - s / t) • (0 : X) + (s / t) • (t • v) := by
                      rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ ht0.ne']
                    have h0lt : φ 0 < ((r + δ : ℝ) : EReal) := by
                      rw [hr]; exact EReal.coe_lt_coe_iff.2 (by linarith only [hδ0])
                    have hc := hcvx 0 (t • v) (r + δ) b (s / t) hl0 hl1 h0lt hb1
                    rw [← hsv] at hc
                    have key : ∀ q : ℝ, q < (1 - s / t) * (r + δ) + s / t * b →
                        s⁻¹ * (q - r) ≤ -M1 - η / (2 * t) := by
                      intro q hq
                      have e : (1 - s / t) * (r + δ) + s / t * b - r
                          = -s * M1 - s * η / t + (1 - s / t) * δ := by
                        rw [hη]; have hst' : s / t * t = s := div_mul_cancel₀ s ht0.ne'
                        linear_combination (-M1) * hst'
                      have e2 : (1 - s / t) * δ ≤ δ := by rw [sub_mul, one_mul]; exact sub_le_self _ (mul_pos hl0 hδ0).le
                      have e3 : q - r < s * (-M1 - η / (2 * t)) := by
                        have h5 : s * η / t = 2 * δ := by rw [hδ]; ring
                        have h6 : s * (-M1 - η / (2 * t)) = -s * M1 - δ := by rw [hδ]; ring
                        rw [h6]; linarith only [hq, e, e2, h5]
                      rw [inv_mul_le_iff₀ hs0]; exact e3.le
                    induction h : φ (s • v) with
                    | bot => rw [EReal.bot_sub, EReal.coe_mul_bot_of_pos (inv_pos.2 hs0)]; exact bot_le
                    | top => rw [h] at hc; exact absurd hc (not_lt.2 le_top)
                    | coe q =>
                      rw [h] at hc
                      rw [← EReal.coe_sub, ← EReal.coe_mul]
                      exact EReal.coe_le_coe_iff.2 (key q (EReal.coe_lt_coe_iff.1 hc))
                  have : (((-M1 - η / (2 * t)) : ℝ) : EReal) < ((-M : ℝ) : EReal) := by
                    apply EReal.coe_lt_coe_iff.2
                    have : 0 < η / (2 * t) := div_pos hη0 (mul_pos two_pos ht0)
                    have : M ≤ M1 := le_max_left _ _
                    linarith
                  exact absurd (hrd.trans hle) (not_le.2 this)
                have hVn : V ∈ nhds (0 : X) := hVo.mem_nhds h0V
                have habs : Absorbent ℝ V := absorbent_nhds_zero hVn
                have hpc : Continuous (gauge V) := continuous_gauge hVc hVn
                have hclaim : ∀ z, gauge V z < 1 → (((r - M1 * gauge V z : ℝ)) : EReal) ≤ φ z := by
                  intro z hz
                  by_contra hlt
                  push_neg at hlt
                  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
                  have hb2' : b < r - M1 * gauge V z := EReal.coe_lt_coe_iff.1 hb2
                  have hp0 : 0 ≤ gauge V z := gauge_nonneg z
                  set X0 := r - M1 * gauge V z - b with hX0
                  have hX00 : 0 < X0 := sub_pos.2 hb2'
                  set δ := min ((1 - gauge V z) / 2) (X0 / (2 * (M1 + 1))) with hδ
                  have hδ0 : 0 < δ := lt_min (by linarith only [hz]) (div_pos hX00 (mul_pos two_pos (by linarith only [hM1pos])))
                  have hδ1 : δ ≤ (1 - gauge V z) / 2 := min_le_left _ _
                  have hδ2 : δ * (2 * (M1 + 1)) ≤ X0 := (le_div_iff₀ (mul_pos two_pos (by linarith only [hM1pos]))).1 (min_le_right _ _)
                  set t := gauge V z + δ with ht
                  have ht0 : 0 < t := by linarith only [hp0, hδ0, ht]
                  have ht1 : t ≤ 1 := by linarith only [hδ1, hz, ht]
                  have hMt : b < r - M1 * t := by
                    have := mul_pos hM1pos hδ0
                    have e : M1 * t = M1 * gauge V z + M1 * δ := by rw [ht]; ring
                    linarith
                  have hvV : t⁻¹ • z ∈ V := by
                    apply setOfPred_gauge_lt_one_subset_self hVc h0V habs
                    show gauge V (t⁻¹ • z) < 1
                    rw [gauge_smul_of_nonneg (inv_nonneg.2 ht0.le), smul_eq_mul, inv_mul_lt_one₀ ht0]
                    linarith
                  have := hray _ hvV t ht0 ht1
                  rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul] at this
                  have := this.trans_lt hb1
                  exact absurd (EReal.coe_lt_coe_iff.1 this) (not_lt.2 hMt.le)
                set O : Set (X × ℝ) := {q | gauge V q.1 < 1 ∧ q.2 < r - M1 * gauge V q.1} with hO
                set S : Set (X × ℝ) := {q | φ q.1 < (q.2 : EReal)} with hS
                have hOo : IsOpen O :=
                  (isOpen_lt (hpc.comp continuous_fst) continuous_const).inter
                    (isOpen_lt continuous_snd (continuous_const.sub (continuous_const.mul (hpc.comp continuous_fst))))
                have hgc : ∀ (x y : X) (a b : ℝ), 0 ≤ a → 0 ≤ b →
                    gauge V (a • x + b • y) ≤ a * gauge V x + b * gauge V y := by
                  intro x y a b ha hb
                  refine (gauge_add_le hVc habs _ _).trans ?_
                  rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]
                have hOc : Convex ℝ O := by
                  rw [convex_iff_forall_pos]
                  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
                  have hg := hgc x.1 y.1 a b ha.le hb.le
                  refine ⟨?_, ?_⟩
                  · simp only [Prod.fst_add, Prod.smul_fst]
                    have := mul_lt_mul_of_pos_left hx1 ha
                    have := mul_lt_mul_of_pos_left hy1 hb
                    linarith
                  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                    have e1 := mul_lt_mul_of_pos_left hx2 ha
                    have e2 := mul_lt_mul_of_pos_left hy2 hb
                    have e3 := mul_le_mul_of_nonneg_left hg hM1pos.le
                    have : a * (r - M1 * gauge V x.1) + b * (r - M1 * gauge V y.1)
                        = r - M1 * (a * gauge V x.1 + b * gauge V y.1) := by
                      have hb' : b = 1 - a := by linarith only [hab]
                      subst hb'; ring
                    linarith
                have hSc : Convex ℝ S := by
                  rw [convex_iff_forall_pos]
                  rintro x hx y hy a b ha hb hab
                  have ha' : a = 1 - b := by linarith only [hab]
                  have := hcvx x.1 y.1 x.2 y.2 b hb (by linarith only [ha, hab]) hx hy
                  show φ (a • x + b • y).1 < (((a • x + b • y).2 : ℝ) : EReal)
                  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                  rw [ha']; exact this
                have hdisj : Disjoint O S := by
                  rw [Set.disjoint_left]
                  rintro q ⟨hq1, hq2⟩ hq3
                  have := (hclaim q.1 hq1).trans_lt hq3
                  exact absurd (EReal.coe_lt_coe_iff.1 this) (not_lt.2 hq2.le)
                obtain ⟨Φ, u, hΦO, hΦS⟩ := geometric_hahn_banach_open hOc hOo hSc hdisj
                set c := Φ (0, 1) with hc
                have hΦ : ∀ z a, Φ (z, a) = Φ (z, 0) + a * c := by
                  intro z a
                  have : ((z, a) : X × ℝ) = (z, 0) + a • ((0 : X), (1 : ℝ)) := by ext <;> simp
                  rw [this, map_add, map_smul, smul_eq_mul]
                have hΦ00 : Φ ((0 : X), (0 : ℝ)) = 0 := by
                  have : ((0 : X), (0 : ℝ)) = 0 := rfl
                  rw [this, map_zero]
                have hOmem : ∀ a : ℝ, a < r → ((0 : X), a) ∈ O := by
                  intro a ha
                  refine ⟨?_, ?_⟩ <;> simp [gauge_zero] <;> linarith
                have h1 := hΦO _ (hOmem (r - 1) (by linarith only []))
                have h2 := hΦS ((0 : X), r + 1) (by
                  show φ 0 < ((r + 1 : ℝ) : EReal)
                  rw [hr]; exact EReal.coe_lt_coe_iff.2 (by linarith only []))
                rw [hΦ, hΦ00] at h1 h2
                have hcpos : 0 < c := by linarith only [h1, h2]
                refine ⟨(-c⁻¹) • (Φ.comp (ContinuousLinearMap.inl ℝ X ℝ)), ?_⟩
                intro z
                rw [← EReal.le_of_forall_lt_iff_le]
                intro a ha
                apply EReal.coe_le_coe_iff.2
                have hzS := hΦS (z, a) ha
                rw [hΦ] at hzS
                simp only [ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_comp', Pi.smul_apply,
                  Function.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
                by_contra hlt
                push_neg at hlt
                have hlt' : a + Φ (z, 0) / c < r := by
                  have : -c⁻¹ * Φ (z, 0) = - (Φ (z, 0) / c) := by rw [div_eq_inv_mul]; ring
                  linarith
                have h3 := hΦO _ (hOmem _ hlt')
                rw [hΦ, hΦ00] at h3
                have : (a + Φ (z, 0) / c) * c = a * c + Φ (z, 0) := by rw [add_mul, div_mul_cancel₀ _ hcpos.ne']
                linarith
              have hfb := p.f_no_neg_inf
              have hgt := p.g_no_pos_inf
              have hcan : ∀ D X : ℝ, D ≠ 0 → D⁻¹ * X * D = X := fun D X h => by rw [mul_comm D⁻¹ X, inv_mul_cancel_right₀ h]
              have toR : ∀ v : EReal, v ≠ ⊥ → v ≠ ⊤ → ∃ a : ℝ, v = a :=
                fun v h1 h2 => ⟨v.toReal, (EReal.coe_toReal h2 h1).symm⟩
              have gs_le : ∀ (y : F) (y' : F') (b : ℝ), p.g y = b →
                  p.gstar y' ≤ (((p.fPair.pair y y' - b : ℝ)) : EReal) := by
                intro y y' b h
                rw [EReal.coe_sub, ← h]
                exact iInf_le (fun y => ((p.fPair.pair y y' : ℝ) : EReal) - p.g y) y
              have fs_ge : ∀ (x : E) (x' : E') (a : ℝ), p.f x = a →
                  (((p.ePair.pair x x' - a : ℝ)) : EReal) ≤ p.fstar x' := by
                intro x x' a h
                rw [EReal.coe_sub, ← h]
                exact le_iSup (fun x => ((p.ePair.pair x x' : ℝ) : EReal) - p.f x) x
              obtain ⟨yf, hyf⟩ := p.g_some_finite
              obtain ⟨bf, hbf⟩ := toR _ hyf (hgt yf)
              obtain ⟨xf, hxf⟩ := p.f_some_finite
              obtain ⟨af, haf⟩ := toR _ (hfb xf) hxf
              have gs_ne_top : ∀ y', p.gstar y' ≠ ⊤ := fun y' =>
                ne_top_of_le_ne_top (EReal.coe_ne_top _) (gs_le yf y' bf hbf)
              have fs_ne_bot : ∀ x', p.fstar x' ≠ ⊥ := fun x' =>
                ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (fs_ge xf x' af haf)
              have WD : ∀ (x : E) (y' : F'), p.dualAt y' ≤ p.primalAt 0 x := by
                intro x y'
                unfold Program.primalAt
                rw [sub_zero]
                induction hf : p.f x with
                | bot => exact absurd hf (hfb x)
                | top => rw [EReal.top_sub (hgt _)]; exact le_top
                | coe a =>
                  induction hg : p.g (p.A x) with
                  | bot => rw [EReal.sub_bot (EReal.coe_ne_bot a)]; exact le_top
                  | top => exact absurd hg (hgt _)
                  | coe b =>
                    unfold Program.dualAt
                    calc _ ≤ (((p.fPair.pair (p.A x) y' - b : ℝ)) : EReal)
                          - (((p.ePair.pair x (p.Astar y') - a : ℝ)) : EReal) :=
                          EReal.sub_le_sub (gs_le _ _ _ hg) (fs_ge _ _ _ hf)
                      _ = (a : EReal) - b := by rw [p.adjoint, ← EReal.coe_sub, ← EReal.coe_sub]; norm_cast; ring_nf
              have FMg : ∀ (y0 : F) (d : ℝ) (y1 : F') (γ1 : ℝ), p.gstar y1 = γ1 →
                  (∀ y', (d : EReal) ≤ ((p.fPair.pair y0 y' : ℝ) : EReal) - p.gstar y') → (d : EReal) ≤ p.g y0 := by
                intro y0 d y1 γ1 hγ1 hyp
                by_contra hlt
                push_neg at hlt
                set T : Set (F × ℝ) := {q | -p.g q.1 ≤ (q.2 : EReal)} with hT
                have hTc : Convex ℝ T := p.g_concave
                have hTcl : IsClosed T := by
                  have := p.g_usc.isClosed_epigraph
                  exact this.preimage (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
                have hnot : ((y0, -d) : F × ℝ) ∉ T := by
                  intro hm
                  have hm' : -p.g y0 ≤ ((-d : ℝ) : EReal) := hm
                  rw [EReal.coe_neg, EReal.neg_le_neg_iff] at hm'
                  exact absurd hlt (not_lt.2 hm')
                obtain ⟨Φ, u, hΦ0, hΦT⟩ := geometric_hahn_banach_point_closed hTc hTcl hnot
                set κ := Φ (0, 1) with hκ
                have hΦ : ∀ y e, Φ (y, e) = Φ (y, 0) + e * κ := by
                  intro y e
                  have : ((y, e) : F × ℝ) = (y, 0) + e • ((0 : F), (1 : ℝ)) := by ext <;> simp
                  rw [this, map_add, map_smul, smul_eq_mul]
                have hmemT : ∀ y (b e : ℝ), p.g y = b → -b ≤ e → ((y, e) : F × ℝ) ∈ T := by
                  intro y b e hb he
                  show -p.g y ≤ (e : EReal)
                  rw [hb, ← EReal.coe_neg]; exact EReal.coe_le_coe_iff.2 he
                have hκ0 : 0 ≤ κ := by
                  by_contra hneg
                  push_neg at hneg
                  set X0 := Φ (yf, 0) - bf * κ - u
                  have := hΦT _ (hmemT yf bf (-bf + |X0| / (-κ)) hbf (by
                    have : 0 ≤ |X0| / (-κ) := div_nonneg (abs_nonneg _) (by linarith only [hneg])
                    linarith only [this]))
                  rw [hΦ] at this
                  have hκne : κ ≠ 0 := hneg.ne
                  have e1 : (-bf + |X0| / (-κ)) * κ = -bf * κ - |X0| := by
                    rw [add_mul, div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hκne]; ring
                  rw [e1] at this
                  have := le_abs_self X0
                  linarith
                obtain ⟨w, hw⟩ := ((p.fPair.represents_left (Φ.comp (ContinuousLinearMap.inl ℝ F ℝ))).exists)
                have hw' : ∀ y, Φ (y, 0) = p.fPair.pair y w := fun y => by
                  rw [← hw y]; rfl
                have hgen : ∀ t : ℝ, 0 ≤ t →
                    (d : EReal) ≤ ((((1 + t * κ)⁻¹ * (p.fPair.pair y0 y1 + t * Φ (y0, 0))
                        - (γ1 + t * u) / (1 + t * κ) : ℝ)) : EReal) := by
                  intro t ht
                  have hD : 0 < 1 + t * κ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht hκ0)
                  set y' : F' := (1 + t * κ)⁻¹ • (y1 + t • w) with hy'
                  have hpair : ∀ y, p.fPair.pair y y' = (1 + t * κ)⁻¹ * (p.fPair.pair y y1 + t * Φ (y, 0)) := by
                    intro y; rw [hy', map_smul, map_add, map_smul, hw' y]; rfl
                  have hgs : ((((γ1 + t * u) / (1 + t * κ) : ℝ)) : EReal) ≤ p.gstar y' := by
                    apply le_iInf
                    intro y
                    induction hgy : p.g y with
                    | bot => rw [EReal.coe_sub_bot]; exact le_top
                    | top => exact absurd hgy (hgt _)
                    | coe b =>
                      rw [← EReal.coe_sub]
                      apply EReal.coe_le_coe_iff.2
                      have h1 := EReal.coe_le_coe_iff.1 (hγ1 ▸ gs_le y y1 b hgy)
                      have h2 := hΦT _ (hmemT y b (-b) hgy le_rfl)
                      rw [hΦ] at h2
                      rw [hpair, div_le_iff₀ hD]
                      have h3 : (1 + t * κ)⁻¹ * (p.fPair.pair y y1 + t * Φ (y, 0)) * (1 + t * κ)
                          = p.fPair.pair y y1 + t * Φ (y, 0) := hcan _ _ hD.ne'
                      have h4 := mul_le_mul_of_nonneg_left h2.le ht
                      rw [sub_mul, h3]; linarith only [h1, h4]
                  have := (hyp y').trans (EReal.sub_le_sub le_rfl hgs)
                  rw [← EReal.coe_sub, hpair] at this
                  exact this
                have hlt0 := hΦ0
                rw [hΦ] at hlt0
                set ε := u - Φ (y0, 0) + d * κ with hε
                have hε0 : 0 < ε := by linarith
                set C := p.fPair.pair y0 y1 - γ1 - d
                set t := |C| / ε + 1 with ht
                have ht0 : 0 ≤ t := by rw [ht]; exact add_nonneg (div_nonneg (abs_nonneg _) hε0.le) zero_le_one
                have htε : C < t * ε := by
                  rw [ht, add_mul, div_mul_cancel₀ _ hε0.ne']; have := le_abs_self C; linarith
                have hD : 0 < 1 + t * κ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht0 hκ0)
                have := EReal.coe_le_coe_iff.1 (hgen t ht0)
                have e1 : ((1 + t * κ)⁻¹ * (p.fPair.pair y0 y1 + t * Φ (y0, 0)) - (γ1 + t * u) / (1 + t * κ))
                    * (1 + t * κ) = p.fPair.pair y0 y1 + t * Φ (y0, 0) - (γ1 + t * u) := by rw [sub_mul, div_mul_cancel₀ _ hD.ne', hcan _ _ hD.ne']
                have := mul_le_mul_of_nonneg_right this hD.le
                rw [e1] at this
                have : t * ε = t * u - t * Φ (y0, 0) + t * d * κ := by rw [hε]; ring
                linarith
              have FMf : ∀ (x0 : E) (c : ℝ) (x1 : E') (φ1 : ℝ), p.fstar x1 = φ1 →
                  (∀ x', ((p.ePair.pair x0 x' : ℝ) : EReal) - p.fstar x' ≤ c) → p.f x0 ≤ c := by
                intro x0 c x1 φ1 hφ1 hyp
                by_contra hlt
                push_neg at hlt
                set T : Set (E × ℝ) := {q | p.f q.1 ≤ (q.2 : EReal)} with hT
                have hTc : Convex ℝ T := p.f_convex
                have hTcl : IsClosed T := by
                  have := p.f_lsc.isClosed_epigraph
                  exact this.preimage (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
                have hnot : ((x0, c) : E × ℝ) ∉ T := by
                  intro hm
                  have hm' : p.f x0 ≤ ((c : ℝ) : EReal) := hm
                  exact absurd hlt (not_lt.2 hm')
                obtain ⟨Φ, u, hΦ0, hΦT⟩ := geometric_hahn_banach_point_closed hTc hTcl hnot
                set κ := Φ (0, 1) with hκ
                have hΦ : ∀ x e, Φ (x, e) = Φ (x, 0) + e * κ := by
                  intro x e
                  have : ((x, e) : E × ℝ) = (x, 0) + e • ((0 : E), (1 : ℝ)) := by ext <;> simp
                  rw [this, map_add, map_smul, smul_eq_mul]
                have hmemT : ∀ x (a e : ℝ), p.f x = a → a ≤ e → ((x, e) : E × ℝ) ∈ T := by
                  intro x a e ha he
                  show p.f x ≤ (e : EReal)
                  rw [ha]; exact EReal.coe_le_coe_iff.2 he
                have hκ0 : 0 ≤ κ := by
                  by_contra hneg
                  push_neg at hneg
                  set X0 := Φ (xf, 0) + af * κ - u
                  have := hΦT _ (hmemT xf af (af + |X0| / (-κ)) haf (by
                    have : 0 ≤ |X0| / (-κ) := div_nonneg (abs_nonneg _) (by linarith only [hneg])
                    linarith only [this]))
                  rw [hΦ] at this
                  have hκne : κ ≠ 0 := hneg.ne
                  have e1 : (af + |X0| / (-κ)) * κ = af * κ - |X0| := by
                    rw [add_mul, div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hκne]; ring
                  rw [e1] at this
                  have := le_abs_self X0
                  linarith
                obtain ⟨w, hw⟩ := ((p.ePair.represents_left (Φ.comp (ContinuousLinearMap.inl ℝ E ℝ))).exists)
                have hw' : ∀ x, Φ (x, 0) = p.ePair.pair x w := fun x => by
                  rw [← hw x]; rfl
                have hgen : ∀ t : ℝ, 0 ≤ t →
                    ((((1 + t * κ)⁻¹ * (p.ePair.pair x0 x1 - t * Φ (x0, 0))
                        - (φ1 - t * u) / (1 + t * κ) : ℝ)) : EReal) ≤ c := by
                  intro t ht
                  have hD : 0 < 1 + t * κ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht hκ0)
                  set x' : E' := (1 + t * κ)⁻¹ • (x1 - t • w) with hx'
                  have hpair : ∀ x, p.ePair.pair x x' = (1 + t * κ)⁻¹ * (p.ePair.pair x x1 - t * Φ (x, 0)) := by
                    intro x; rw [hx', map_smul, map_sub, map_smul, hw' x]; rfl
                  have hfs : p.fstar x' ≤ ((((φ1 - t * u) / (1 + t * κ) : ℝ)) : EReal) := by
                    apply iSup_le
                    intro x
                    induction hfx : p.f x with
                    | bot => exact absurd hfx (hfb x)
                    | top => rw [EReal.sub_top]; exact bot_le
                    | coe a =>
                      rw [← EReal.coe_sub]
                      apply EReal.coe_le_coe_iff.2
                      have h1 := EReal.coe_le_coe_iff.1 (hφ1 ▸ fs_ge x x1 a hfx)
                      have h2 := hΦT _ (hmemT x a a hfx le_rfl)
                      rw [hΦ] at h2
                      rw [hpair, le_div_iff₀ hD]
                      have h3 : ((1 + t * κ)⁻¹ * (p.ePair.pair x x1 - t * Φ (x, 0)) - a) * (1 + t * κ)
                          = p.ePair.pair x x1 - t * Φ (x, 0) - a * (1 + t * κ) := by rw [sub_mul, hcan _ _ hD.ne']
                      have h4 := mul_le_mul_of_nonneg_left h2.le ht
                      rw [h3]; linarith only [h1, h4]
                  have := (EReal.sub_le_sub le_rfl hfs).trans (hyp x')
                  rw [← EReal.coe_sub, hpair] at this
                  exact this
                have hlt0 := hΦ0
                rw [hΦ] at hlt0
                set ε := u - Φ (x0, 0) - c * κ with hε
                have hε0 : 0 < ε := by linarith
                set C := p.ePair.pair x0 x1 - φ1 - c
                set t := |C| / ε + 1 with ht
                have ht0 : 0 ≤ t := by rw [ht]; exact add_nonneg (div_nonneg (abs_nonneg _) hε0.le) zero_le_one
                have htε : -C < t * ε := by
                  rw [ht, add_mul, div_mul_cancel₀ _ hε0.ne']; have := neg_abs_le C; linarith
                have hD : 0 < 1 + t * κ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht0 hκ0)
                have := EReal.coe_le_coe_iff.1 (hgen t ht0)
                have e1 : ((1 + t * κ)⁻¹ * (p.ePair.pair x0 x1 - t * Φ (x0, 0)) - (φ1 - t * u) / (1 + t * κ))
                    * (1 + t * κ) = p.ePair.pair x0 x1 - t * Φ (x0, 0) - (φ1 - t * u) := by rw [sub_mul, div_mul_cancel₀ _ hD.ne', hcan _ _ hD.ne']
                have := mul_le_mul_of_nonneg_right this hD.le
                rw [e1] at this
                have : t * ε = t * u - t * Φ (x0, 0) - t * c * κ := by rw [hε]; ring
                linarith
              have hK : ∀ (x : E) (y' : F') (a γ : ℝ), p.f x = a → p.gstar y' = γ →
                  kuhnTucker p x y' = (((a + γ - p.fPair.pair (p.A x) y' : ℝ)) : EReal) := by
                intro x y' a γ h1 h2
                unfold kuhnTucker; rw [h1, h2]; norm_cast
              have SAD : ∀ (xb : E) (yb : F'), IsSaddlePoint p xb yb → ∃ k : ℝ,
                  kuhnTucker p xb yb = k ∧ p.h 0 = k ∧ p.dualValue = k ∧
                  (∀ z, (((k + p.fPair.pair z yb : ℝ)) : EReal) ≤ p.h z) ∧ p.dualH 0 = ((-k : ℝ) : EReal) ∧
                  (∀ z', (((-k + -p.ePair.pair xb z' : ℝ)) : EReal) ≤ p.dualH z') ∧
                  IsPrimalSolution p xb ∧ IsDualSolution p yb := by
                rintro xb yb ⟨hxC, hyD, hx, hy⟩
                obtain ⟨a, ha⟩ := toR _ (hfb xb) (ne_top_of_lt hxC)
                obtain ⟨γ, hγ⟩ := toR _ (ne_bot_of_gt hyD) (gs_ne_top yb)
                set P := p.fPair.pair (p.A xb) yb with hP
                refine ⟨a + γ - P, hK _ _ _ _ ha hγ, ?_⟩
                have A1 : ∀ x, (((a + p.fPair.pair (p.A x) yb - P : ℝ)) : EReal) ≤ p.f x := by
                  intro x
                  induction hfx : p.f x with
                  | bot => exact absurd hfx (hfb x)
                  | top => exact le_top
                  | coe a' =>
                    have := hx x (show p.f x < ⊤ by rw [hfx]; exact EReal.coe_lt_top _)
                    rw [hK _ _ _ _ ha hγ, hK _ _ _ _ hfx hγ] at this
                    have := EReal.coe_le_coe_iff.1 this
                    exact EReal.coe_le_coe_iff.2 (by linarith only [this])
                have A2 : ∀ y', p.gstar y' ≤ (((γ + p.fPair.pair (p.A xb) y' - P : ℝ)) : EReal) := by
                  intro y'
                  induction hgy : p.gstar y' with
                  | bot => exact bot_le
                  | top => exact absurd hgy (gs_ne_top y')
                  | coe γ' =>
                    have := hy y' (show ⊥ < p.gstar y' by rw [hgy]; exact EReal.bot_lt_coe _)
                    rw [hK _ _ _ _ ha hγ, hK _ _ _ _ ha hgy] at this
                    have := EReal.coe_le_coe_iff.1 this
                    exact EReal.coe_le_coe_iff.2 (by linarith only [this])
                have A3 : p.g (p.A xb) = ((P - γ : ℝ) : EReal) := by
                  apply le_antisymm
                  · induction hg : p.g (p.A xb) with
                    | bot => exact bot_le
                    | top => exact absurd hg (hgt _)
                    | coe b =>
                      have := EReal.coe_le_coe_iff.1 (hγ ▸ gs_le _ yb b hg)
                      exact EReal.coe_le_coe_iff.2 (by linarith only [this])
                  · apply FMg _ _ yb γ hγ
                    intro y'
                    calc (((P - γ : ℝ)) : EReal)
                        = ((p.fPair.pair (p.A xb) y' : ℝ) : EReal) - (((γ + p.fPair.pair (p.A xb) y' - P : ℝ)) : EReal) := by
                          rw [← EReal.coe_sub]; congr 1; ring
                      _ ≤ _ := EReal.sub_le_sub le_rfl (A2 y')
                have hprim : p.primalAt 0 xb = ((a + γ - P : ℝ) : EReal) := by
                  unfold Program.primalAt; rw [sub_zero, ha, A3, ← EReal.coe_sub]; congr 1; ring
                have A4 : ∀ z, (((a + γ - P + p.fPair.pair z yb : ℝ)) : EReal) ≤ p.h z := by
                  intro z
                  apply le_iInf
                  intro x
                  unfold Program.primalAt
                  induction hg : p.g (p.A x - z) with
                  | bot => rw [EReal.sub_bot (hfb x)]; exact le_top
                  | top => exact absurd hg (hgt _)
                  | coe b =>
                    have h1 := EReal.coe_le_coe_iff.1 (hγ ▸ gs_le _ yb b hg)
                    rw [map_sub, LinearMap.sub_apply] at h1
                    calc (((a + γ - P + p.fPair.pair z yb : ℝ)) : EReal)
                        ≤ (((a + p.fPair.pair (p.A x) yb - P : ℝ)) : EReal) - (b : EReal) := by
                          rw [← EReal.coe_sub]; exact EReal.coe_le_coe_iff.2 (by linarith only [h1])
                      _ ≤ _ := EReal.sub_le_sub (A1 x) le_rfl
                have hh0 : p.h 0 = ((a + γ - P : ℝ) : EReal) := by
                  apply le_antisymm
                  · rw [← hprim]; exact iInf_le _ xb
                  · have := A4 0; rwa [map_zero, LinearMap.zero_apply, add_zero] at this
                have hfs : p.fstar (p.Astar yb) = ((P - a : ℝ) : EReal) := by
                  apply le_antisymm
                  · apply iSup_le
                    intro x
                    rw [← p.adjoint]
                    calc ((p.fPair.pair (p.A x) yb : ℝ) : EReal) - p.f x
                        ≤ ((p.fPair.pair (p.A x) yb : ℝ) : EReal) - (((a + p.fPair.pair (p.A x) yb - P : ℝ)) : EReal) :=
                          EReal.sub_le_sub le_rfl (A1 x)
                      _ = _ := by rw [← EReal.coe_sub]; congr 1; ring
                  · have := fs_ge xb (p.Astar yb) a ha
                    rw [← p.adjoint] at this; exact this
                have hdual : p.dualAt yb = ((a + γ - P : ℝ) : EReal) := by
                  unfold Program.dualAt; rw [hγ, hfs, ← EReal.coe_sub]; congr 1; ring
                have hdv : p.dualValue = ((a + γ - P : ℝ) : EReal) := by
                  apply le_antisymm
                  · apply iSup_le; intro y'; rw [← hprim]; exact WD xb y'
                  · rw [← hdual]; exact le_iSup _ yb
                have A5 : ∀ z', (((-(a + γ - P) + -p.ePair.pair xb z' : ℝ)) : EReal) ≤ p.dualH z' := by
                  intro z'
                  apply le_iInf
                  intro y'
                  have h1 := fs_ge xb (p.Astar y' - z') a ha
                  calc (((-(a + γ - P) + -p.ePair.pair xb z' : ℝ)) : EReal)
                      = (-(((γ + p.fPair.pair (p.A xb) y' - P : ℝ)) : EReal))
                          - (-(((p.ePair.pair xb (p.Astar y' - z') - a : ℝ)) : EReal)) := by
                        rw [map_sub, ← p.adjoint, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub]
                        congr 1; ring
                    _ ≤ _ := EReal.sub_le_sub (EReal.neg_le_neg_iff.2 (A2 y')) (EReal.neg_le_neg_iff.2 h1)
                refine ⟨hh0, hdv, A4, ?_, A5, ⟨hxC, ?_, ?_⟩, ?_, ?_⟩
                · apply le_antisymm
                  · refine (iInf_le _ yb).trans ?_
                    rw [sub_zero, hγ, hfs, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub]
                    exact EReal.coe_le_coe_iff.2 (by linarith only [])
                  · have := A5 0; rwa [map_zero, neg_zero, add_zero] at this
                · show ⊥ < p.g (p.A xb); rw [A3]; exact EReal.bot_lt_coe _
                · rw [hprim, hh0]
                · rw [hdual, hdv]
                · rw [hdv]; exact EReal.coe_ne_bot _
              have fin : ∀ u v : EReal, u ≠ ⊥ → v ≠ ⊤ → ∀ c : ℝ, u - v < c →
                  ∃ a b : ℝ, u = a ∧ v = b ∧ a - b < c := by
                intro u v hu hv c hc
                have hu' : u ≠ ⊤ := by
                  intro h; rw [h, EReal.top_sub hv] at hc; exact absurd hc (not_lt.2 le_top)
                have hv' : v ≠ ⊥ := by
                  intro h; rw [h, EReal.sub_bot hu] at hc; exact absurd hc (not_lt.2 le_top)
                obtain ⟨a, ha⟩ := toR _ hu hu'
                obtain ⟨b, hb⟩ := toR _ hv' hv
                refine ⟨a, b, ha, hb, ?_⟩
                rw [ha, hb, ← EReal.coe_sub] at hc; exact EReal.coe_lt_coe_iff.1 hc
              have CVXh : ∀ (z1 z2 : F) (a b t : ℝ), 0 < t → t < 1 → p.h z1 < a → p.h z2 < b →
                  p.h ((1-t) • z1 + t • z2) < (((1-t)*a + t*b : ℝ) : EReal) := by
                intro z1 z2 a b t ht0 ht1 h1 h2
                obtain ⟨x1, hx1⟩ := iInf_lt_iff.1 h1
                obtain ⟨x2, hx2⟩ := iInf_lt_iff.1 h2
                obtain ⟨a1, b1, ha1, hb1, hab1⟩ := fin _ _ (hfb _) (hgt _) _ hx1
                obtain ⟨a2, b2, ha2, hb2, hab2⟩ := fin _ _ (hfb _) (hgt _) _ hx2
                have ht' : 0 ≤ 1 - t := by linarith only [ht1]
                have hfx : p.f ((1-t) • x1 + t • x2) ≤ (((1-t)*a1 + t*a2 : ℝ) : EReal) := by
                  have m1 : ((x1, a1) : E × ℝ) ∈ {q : E × ℝ | p.f q.1 ≤ (q.2 : EReal)} := by
                    show p.f x1 ≤ (a1 : EReal); rw [ha1]
                  have m2 : ((x2, a2) : E × ℝ) ∈ {q : E × ℝ | p.f q.1 ≤ (q.2 : EReal)} := by
                    show p.f x2 ≤ (a2 : EReal); rw [ha2]
                  exact p.f_convex m1 m2 ht' ht0.le (by ring)
                have hgx : -p.g ((1-t) • (p.A x1 - z1) + t • (p.A x2 - z2)) ≤ (((1-t)*(-b1) + t*(-b2) : ℝ) : EReal) := by
                  have m1 : ((p.A x1 - z1, -b1) : F × ℝ) ∈ {q : F × ℝ | -p.g q.1 ≤ (q.2 : EReal)} := by
                    show -p.g (p.A x1 - z1) ≤ ((-b1 : ℝ) : EReal); rw [hb1, EReal.coe_neg]
                  have m2 : ((p.A x2 - z2, -b2) : F × ℝ) ∈ {q : F × ℝ | -p.g q.1 ≤ (q.2 : EReal)} := by
                    show -p.g (p.A x2 - z2) ≤ ((-b2 : ℝ) : EReal); rw [hb2, EReal.coe_neg]
                  exact p.g_concave m1 m2 ht' ht0.le (by ring)
                have hw : p.A ((1-t) • x1 + t • x2) - ((1-t) • z1 + t • z2)
                    = (1-t) • (p.A x1 - z1) + t • (p.A x2 - z2) := by
                  rw [map_add, map_smul, map_smul, smul_sub, smul_sub]; abel
                have hle : p.primalAt ((1-t) • z1 + t • z2) ((1-t) • x1 + t • x2)
                    ≤ (((1-t)*a1 + t*a2 + ((1-t)*(-b1) + t*(-b2)) : ℝ) : EReal) := by
                  unfold Program.primalAt
                  rw [hw, sub_eq_add_neg, EReal.coe_add]
                  exact add_le_add hfx hgx
                refine lt_of_le_of_lt ((iInf_le _ _).trans hle) (EReal.coe_lt_coe_iff.2 ?_)
                have e1 := mul_lt_mul_of_pos_left hab2 ht0
                have e2 := mul_le_mul_of_nonneg_left hab1.le ht'
                linarith only [e1, e2]
              have gs_cv : ∀ (y1 y2 : F') (γ1 γ2 t : ℝ), 0 ≤ t → t ≤ 1 → p.gstar y1 = γ1 → p.gstar y2 = γ2 →
                  (((1-t)*γ1 + t*γ2 : ℝ) : EReal) ≤ p.gstar ((1-t) • y1 + t • y2) := by
                intro y1 y2 γ1 γ2 t ht0 ht1 h1 h2
                apply le_iInf
                intro y
                induction hgy : p.g y with
                | bot => rw [EReal.coe_sub_bot]; exact le_top
                | top => exact absurd hgy (hgt _)
                | coe b =>
                  have k1 := EReal.coe_le_coe_iff.1 (h1 ▸ gs_le y y1 b hgy)
                  have k2 := EReal.coe_le_coe_iff.1 (h2 ▸ gs_le y y2 b hgy)
                  rw [← EReal.coe_sub, map_add, map_smul, map_smul]
                  apply EReal.coe_le_coe_iff.2
                  simp only [smul_eq_mul]
                  have e1 := mul_le_mul_of_nonneg_left k1 (by linarith only [ht1] : (0:ℝ) ≤ 1 - t)
                  have e2 := mul_le_mul_of_nonneg_left k2 ht0
                  linarith only [e1, e2]
              have fs_cv : ∀ (x1 x2 : E') (φ1 φ2 t : ℝ), 0 ≤ t → t ≤ 1 → p.fstar x1 = φ1 → p.fstar x2 = φ2 →
                  p.fstar ((1-t) • x1 + t • x2) ≤ (((1-t)*φ1 + t*φ2 : ℝ) : EReal) := by
                intro x1 x2 φ1 φ2 t ht0 ht1 h1 h2
                apply iSup_le
                intro x
                induction hfx : p.f x with
                | bot => exact absurd hfx (hfb x)
                | top => rw [EReal.sub_top]; exact bot_le
                | coe a =>
                  have k1 := EReal.coe_le_coe_iff.1 (h1 ▸ fs_ge x x1 a hfx)
                  have k2 := EReal.coe_le_coe_iff.1 (h2 ▸ fs_ge x x2 a hfx)
                  rw [← EReal.coe_sub, map_add, map_smul, map_smul]
                  apply EReal.coe_le_coe_iff.2
                  simp only [smul_eq_mul]
                  have e1 := mul_le_mul_of_nonneg_left k1 (by linarith only [ht1] : (0:ℝ) ≤ 1 - t)
                  have e2 := mul_le_mul_of_nonneg_left k2 ht0
                  linarith only [e1, e2]
              have CVXd : ∀ (z1 z2 : E') (a b t : ℝ), 0 < t → t < 1 → p.dualH z1 < a → p.dualH z2 < b →
                  p.dualH ((1-t) • z1 + t • z2) < (((1-t)*a + t*b : ℝ) : EReal) := by
                intro z1 z2 a b t ht0 ht1 h1 h2
                obtain ⟨y1, hy1⟩ := iInf_lt_iff.1 h1
                obtain ⟨y2, hy2⟩ := iInf_lt_iff.1 h2
                obtain ⟨a1, b1, ha1, hb1, hab1⟩ := fin _ _ (fun hh => gs_ne_top y1 (EReal.neg_eq_bot_iff.1 hh))
                  (fun hh => fs_ne_bot _ (EReal.neg_eq_top_iff.1 hh)) _ hy1
                obtain ⟨a2, b2, ha2, hb2, hab2⟩ := fin _ _ (fun hh => gs_ne_top y2 (EReal.neg_eq_bot_iff.1 hh))
                  (fun hh => fs_ne_bot _ (EReal.neg_eq_top_iff.1 hh)) _ hy2
                have ha1' : p.gstar y1 = ((-a1 : ℝ) : EReal) := by rw [EReal.coe_neg, ← ha1, neg_neg]
                have ha2' : p.gstar y2 = ((-a2 : ℝ) : EReal) := by rw [EReal.coe_neg, ← ha2, neg_neg]
                have hb1' : p.fstar (p.Astar y1 - z1) = ((-b1 : ℝ) : EReal) := by rw [EReal.coe_neg, ← hb1, neg_neg]
                have hb2' : p.fstar (p.Astar y2 - z2) = ((-b2 : ℝ) : EReal) := by rw [EReal.coe_neg, ← hb2, neg_neg]
                have ht' : 0 ≤ 1 - t := by linarith only [ht1]
                have G := gs_cv y1 y2 _ _ t ht0.le ht1.le ha1' ha2'
                have Fs := fs_cv _ _ _ _ t ht0.le ht1.le hb1' hb2'
                have hw : p.Astar ((1-t) • y1 + t • y2) - ((1-t) • z1 + t • z2)
                    = (1-t) • (p.Astar y1 - z1) + t • (p.Astar y2 - z2) := by
                  rw [map_add, map_smul, map_smul, smul_sub, smul_sub]; abel
                have hle : (-p.gstar ((1-t) • y1 + t • y2)) - (-p.fstar (p.Astar ((1-t) • y1 + t • y2) - ((1-t) • z1 + t • z2)))
                    ≤ (((-((1-t)*(-a1) + t*(-a2))) - (-((1-t)*(-b1) + t*(-b2))) : ℝ) : EReal) := by
                  rw [hw, EReal.coe_sub, EReal.coe_neg, EReal.coe_neg]
                  exact EReal.sub_le_sub (EReal.neg_le_neg_iff.2 G) (EReal.neg_le_neg_iff.2 Fs)
                refine lt_of_le_of_lt ((iInf_le _ _).trans hle) (EReal.coe_lt_coe_iff.2 ?_)
                have e1 := mul_lt_mul_of_pos_left hab2 ht0
                have e2 := mul_le_mul_of_nonneg_left hab1.le ht'
                linarith only [e1, e2]
              have hDV : p.dualValue ≤ p.h 0 := iSup_le fun y' => le_iInf fun x => WD x y'
              have DUAL : ∀ r : ℝ, p.h 0 = r → ¬ UnstablySet p.h →
                  ∃ (y0 : F') (γ φ : ℝ), p.gstar y0 = γ ∧ p.fstar (p.Astar y0) = φ ∧ γ - φ = r ∧ p.dualValue = r := by
                intro r hr hst
                obtain ⟨ℓ, hℓ⟩ := HBF p.h r hr hst CVXh
                obtain ⟨y0, hy0⟩ := (p.fPair.represents_left ℓ).exists
                have LB : ∀ (x : E) (a : ℝ), p.f x = a →
                    (((r + p.ePair.pair x (p.Astar y0) - a : ℝ)) : EReal) ≤ p.gstar y0 := by
                  intro x a ha
                  apply le_iInf
                  intro w
                  have := (hℓ (p.A x - w)).trans (iInf_le _ x)
                  unfold Program.primalAt at this
                  rw [sub_sub_cancel, hy0, map_sub, LinearMap.sub_apply, p.adjoint, ha] at this
                  induction hgw : p.g w with
                  | bot => rw [EReal.coe_sub_bot]; exact le_top
                  | top => exact absurd hgw (hgt _)
                  | coe b =>
                    rw [hgw, ← EReal.coe_sub] at this
                    rw [← EReal.coe_sub]
                    have := EReal.coe_le_coe_iff.1 this
                    exact EReal.coe_le_coe_iff.2 (by linarith only [this])
                have hγb := (LB xf af haf)
                obtain ⟨γ, hγ⟩ := toR _ (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hγb) (gs_ne_top y0)
                have hfs : p.fstar (p.Astar y0) ≤ ((γ - r : ℝ) : EReal) := by
                  apply iSup_le
                  intro x
                  induction hfx : p.f x with
                  | bot => exact absurd hfx (hfb x)
                  | top => rw [EReal.sub_top]; exact bot_le
                  | coe a =>
                    have := EReal.coe_le_coe_iff.1 (hγ ▸ LB x a hfx)
                    rw [← EReal.coe_sub]; exact EReal.coe_le_coe_iff.2 (by linarith only [this])
                obtain ⟨φ, hφ⟩ := toR _ (fs_ne_bot _) (ne_top_of_le_ne_top (EReal.coe_ne_top _) hfs)
                have hφ' := EReal.coe_le_coe_iff.1 (hφ ▸ hfs)
                have hd : p.dualAt y0 = ((γ - φ : ℝ) : EReal) := by
                  unfold Program.dualAt; rw [hγ, hφ, EReal.coe_sub]
                have h1 : ((r : ℝ) : EReal) ≤ p.dualAt y0 := by
                  rw [hd]; exact EReal.coe_le_coe_iff.2 (by linarith only [hφ'])
                have h2 : p.dualAt y0 ≤ p.dualValue := le_iSup _ y0
                have h3 : p.dualValue ≤ r := hr ▸ hDV
                have h4 : p.dualAt y0 = r := le_antisymm (h2.trans h3) h1
                rw [hd] at h4
                exact ⟨y0, γ, φ, hγ, hφ, EReal.coe_eq_coe_iff.1 h4, le_antisymm h3 (h1.trans h2)⟩
              have PRIM : ∀ s : ℝ, p.dualH 0 = s → ¬ UnstablySet p.dualH →
                  ∃ (x0 : E) (a b : ℝ), p.f x0 = a ∧ p.g (p.A x0) = b ∧ a - b ≤ -s := by
                intro s hs hst
                obtain ⟨ℓ, hℓ⟩ := HBE p.dualH s hs hst CVXd
                obtain ⟨x0, hx0⟩ := (p.ePair.represents_right (-ℓ)).exists
                have key2 : ∀ (y' : F') (x' : E') (γ φ : ℝ), p.gstar y' = γ → p.fstar x' = φ →
                    p.ePair.pair x0 x' - φ ≤ p.fPair.pair (p.A x0) y' - γ - s := by
                  intro y' x' γ φ hγ hφ
                  have := (hℓ (p.Astar y' - x')).trans
                    (iInf_le (fun y'' => (-p.gstar y'') - (-p.fstar (p.Astar y'' - (p.Astar y' - x')))) y')
                  simp only [sub_sub_cancel] at this
                  rw [hγ, hφ, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub] at this
                  have h1 := EReal.coe_le_coe_iff.1 this
                  have h2 := hx0 (p.Astar y' - x')
                  rw [ContinuousLinearMap.neg_apply, map_sub (p.ePair.pair x0), ← p.adjoint] at h2
                  linarith only [h1, h2]
                obtain ⟨y1, hy1⟩ := iInf_lt_iff.1 (show p.dualH 0 < ((s + 1 : ℝ) : EReal) by
                  rw [hs]; exact EReal.coe_lt_coe_iff.2 (by linarith only []))
                obtain ⟨a1, b1, ha1, hb1, -⟩ := fin _ _ (fun hh => gs_ne_top y1 (EReal.neg_eq_bot_iff.1 hh))
                  (fun hh => fs_ne_bot _ (EReal.neg_eq_top_iff.1 hh)) _ hy1
                have hγ1 : p.gstar y1 = ((-a1 : ℝ) : EReal) := by rw [EReal.coe_neg, ← ha1, neg_neg]
                have hφ1 : p.fstar (p.Astar y1 - 0) = ((-b1 : ℝ) : EReal) := by
                  rw [EReal.coe_neg, ← hb1, neg_neg]
                have hgA : ((p.ePair.pair x0 (p.Astar y1 - 0) - (-b1) + s : ℝ) : EReal) ≤ p.g (p.A x0) := by
                  apply FMg _ _ y1 _ hγ1
                  intro y'
                  induction hg : p.gstar y' with
                  | bot => rw [EReal.coe_sub_bot]; exact le_top
                  | top => exact absurd hg (gs_ne_top _)
                  | coe γ =>
                    rw [← EReal.coe_sub]; apply EReal.coe_le_coe_iff.2
                    have := key2 y' _ γ _ hg hφ1; linarith only [this]
                obtain ⟨b, hb⟩ := toR _ (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hgA) (hgt _)
                have hfe : ∀ ε : ℝ, 0 < ε → p.f x0 ≤ ((b + ε - s : ℝ) : EReal) := by
                  intro ε hε
                  have : ∃ y' : F', ((p.fPair.pair (p.A x0) y' : ℝ) : EReal) - p.gstar y' < ((b + ε : ℝ) : EReal) := by
                    by_contra hne
                    push_neg at hne
                    have := FMg _ _ y1 _ hγ1 hne
                    rw [hb] at this
                    have := EReal.coe_le_coe_iff.1 this; linarith only [this, hε]
                  obtain ⟨y', hy'⟩ := this
                  obtain ⟨u, γ, hu, hγ, hlt⟩ := fin _ _ (EReal.coe_ne_bot _) (gs_ne_top y') _ hy'
                  have hu' := EReal.coe_eq_coe_iff.1 hu
                  apply FMf _ _ _ _ hφ1
                  intro x'
                  induction hf : p.fstar x' with
                  | bot => exact absurd hf (fs_ne_bot _)
                  | top => rw [EReal.sub_top]; exact bot_le
                  | coe φ =>
                    rw [← EReal.coe_sub]; apply EReal.coe_le_coe_iff.2
                    have := key2 y' x' γ φ hγ hf; linarith only [this, hu', hlt]
                obtain ⟨a, ha⟩ := toR _ (hfb x0) (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hfe 1 one_pos))
                refine ⟨x0, a, b, ha, hb, ?_⟩
                by_contra hne
                push_neg at hne
                have := hfe ((a - b + s) / 2) (by linarith only [hne])
                rw [ha] at this
                have := EReal.coe_le_coe_iff.1 this
                linarith only [this, hne]
              have EX : StablySet p.h → StablySet p.dualH → ∃ r : ℝ, p.h 0 = r ∧ p.dualValue = r ∧
                  (∃ (y0 : F') (γ φ : ℝ), p.gstar y0 = γ ∧ p.fstar (p.Astar y0) = φ ∧ γ - φ = r) ∧
                  (∃ (x0 : E) (a b : ℝ), p.f x0 = a ∧ p.g (p.A x0) = b ∧ a - b = r) := by
                rintro ⟨h1, h2⟩ ⟨h3, h4⟩
                obtain ⟨y1, hy1⟩ := iInf_lt_iff.1 h3
                have hy1' : (-p.gstar y1) - (-p.fstar (p.Astar y1 - 0)) ≠ ⊤ := hy1.ne
                rw [sub_zero] at hy1'
                have hg1 : p.gstar y1 ≠ ⊥ := by
                  intro h; rw [h, EReal.neg_bot, EReal.top_sub (fun hh => fs_ne_bot _ (EReal.neg_eq_top_iff.1 hh))] at hy1'
                  exact hy1' rfl
                have hf1 : p.fstar (p.Astar y1) ≠ ⊤ := by
                  intro h; rw [h, EReal.neg_top, EReal.sub_bot (fun hh => gs_ne_top _ (EReal.neg_eq_bot_iff.1 hh))] at hy1'
                  exact hy1' rfl
                obtain ⟨γ1, hγ1⟩ := toR _ hg1 (gs_ne_top _)
                obtain ⟨φ1, hφ1⟩ := toR _ (fs_ne_bot _) hf1
                have hDVb : ((γ1 - φ1 : ℝ) : EReal) ≤ p.dualValue := by
                  refine le_trans ?_ (le_iSup _ y1)
                  unfold Program.dualAt; rw [hγ1, hφ1, EReal.coe_sub]
                obtain ⟨r, hr⟩ := toR _ (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hDVb.trans hDV)) h1.ne
                obtain ⟨y0, γ, φ, hγ, hφ, he, hdv⟩ := DUAL r hr h2
                have hdH : p.dualH 0 = ((-r : ℝ) : EReal) := by
                  apply le_antisymm
                  · refine (iInf_le (fun y' => (-p.gstar y') - (-p.fstar (p.Astar y' - 0))) y0).trans ?_
                    show (-p.gstar y0) - (-p.fstar (p.Astar y0 - 0)) ≤ _
                    rw [sub_zero, hγ, hφ, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub]
                    exact EReal.coe_le_coe_iff.2 (by linarith only [he])
                  · apply le_iInf
                    intro y'
                    rw [sub_zero]
                    induction hg : p.gstar y' with
                    | bot => rw [EReal.neg_bot, EReal.top_sub (fun hh => fs_ne_bot _ (EReal.neg_eq_top_iff.1 hh))]; exact le_top
                    | top => exact absurd hg (gs_ne_top _)
                    | coe γ' =>
                      induction hf : p.fstar (p.Astar y') with
                      | bot => exact absurd hf (fs_ne_bot _)
                      | top => rw [EReal.neg_top, ← EReal.coe_neg, EReal.coe_sub_bot]; exact le_top
                      | coe φ' =>
                        have hd : p.dualAt y' ≤ p.dualValue := le_iSup _ y'
                        unfold Program.dualAt at hd
                        rw [hg, hf, hdv, ← EReal.coe_sub] at hd
                        have := EReal.coe_le_coe_iff.1 hd
                        rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub]
                        exact EReal.coe_le_coe_iff.2 (by linarith only [this])
                obtain ⟨x0, a, b, ha, hb, hab⟩ := PRIM (-r) hdH h4
                have hpr : p.h 0 ≤ ((a - b : ℝ) : EReal) := by
                  refine (iInf_le _ x0).trans ?_
                  unfold Program.primalAt; rw [sub_zero, ha, hb, EReal.coe_sub]
                rw [hr] at hpr
                have := EReal.coe_le_coe_iff.1 hpr
                exact ⟨r, hr, hdv, ⟨y0, γ, φ, hγ, hφ, he⟩, ⟨x0, a, b, ha, hb, by linarith only [hab, this]⟩⟩
              have SOL : ∀ (x0 : E) (y0 : F') (a b γ φ : ℝ), p.f x0 = a → p.g (p.A x0) = b → p.gstar y0 = γ →
                  p.fstar (p.Astar y0) = φ → γ - φ = a - b → IsSaddlePoint p x0 y0 := by
                intro x0 y0 a b γ φ ha hb hγ hφ he
                have k1 := EReal.coe_le_coe_iff.1 (hγ ▸ gs_le _ y0 b hb)
                have k2 := EReal.coe_le_coe_iff.1 (hφ ▸ fs_ge x0 _ a ha)
                rw [← p.adjoint] at k2
                refine ⟨show p.f x0 < ⊤ by rw [ha]; exact EReal.coe_lt_top _,
                  show ⊥ < p.gstar y0 by rw [hγ]; exact EReal.bot_lt_coe _, ?_, ?_⟩
                · intro x hx
                  have hx' : p.f x < ⊤ := hx
                  obtain ⟨a', ha'⟩ := toR _ (hfb x) hx'.ne
                  rw [hK _ _ _ _ ha hγ, hK _ _ _ _ ha' hγ]
                  apply EReal.coe_le_coe_iff.2
                  have k3 := EReal.coe_le_coe_iff.1 (hφ ▸ fs_ge x _ a' ha')
                  rw [← p.adjoint] at k3; linarith only [k1, k2, k3, he]
                · intro y' hy'
                  have hy'' : ⊥ < p.gstar y' := hy'
                  obtain ⟨γ', hγ'⟩ := toR _ hy''.ne' (gs_ne_top _)
                  rw [hK _ _ _ _ ha hγ, hK _ _ _ _ ha hγ']
                  apply EReal.coe_le_coe_iff.2
                  have k3 := EReal.coe_le_coe_iff.1 (hγ' ▸ gs_le _ y' b hb); linarith only [k1, k2, k3, he]
              refine ⟨⟨fun ⟨xb, yb, hs⟩ => ?_, fun ⟨hA, hB⟩ => ?_⟩, fun hST xb yb => ⟨fun hs => ?_, fun ⟨hP, hD⟩ => ?_⟩, fun hST xb yb hs => ?_⟩
              · obtain ⟨k, -, hh0, -, hhz, hd0, hdz, -, -⟩ := SAD xb yb hs
                exact ⟨STAB p.h k ⟨p.fPair.pair.flip yb, p.fPair.continuous_left yb⟩ hh0 hhz,
                  STAB' p.dualH (-k) (-⟨p.ePair.pair xb, p.ePair.continuous_right xb⟩) hd0 hdz⟩
              · obtain ⟨r, hr, hdv, ⟨y0, γ, φ, hγ, hφ, he⟩, ⟨x0, a, b, ha, hb, he'⟩⟩ := EX hA hB
                exact ⟨x0, y0, SOL x0 y0 a b γ φ ha hb hγ hφ (by linarith only [he, he'])⟩
              · obtain ⟨k, -, -, -, -, -, -, h7, h8⟩ := SAD xb yb hs
                exact ⟨h7, h8⟩
              · obtain ⟨r, hr, hdv, -, -⟩ := EX hST.1 hST.2
                obtain ⟨hx1, hx2, hx3⟩ := hP
                obtain ⟨hy1, hy2⟩ := hD
                have hx1' : p.f xb < ⊤ := hx1
                have hx2' : ⊥ < p.g (p.A xb) := hx2
                obtain ⟨a, ha⟩ := toR _ (hfb xb) hx1'.ne
                obtain ⟨b, hb⟩ := toR _ hx2'.ne' (hgt _)
                unfold Program.primalAt at hx3
                rw [sub_zero, ha, hb, hr, ← EReal.coe_sub] at hx3
                unfold Program.dualAt at hy1
                rw [hdv] at hy1
                have hg0 : p.gstar yb ≠ ⊥ := by
                  intro h; rw [h, EReal.bot_sub] at hy1; exact EReal.bot_ne_coe _ hy1
                have hf0 : p.fstar (p.Astar yb) ≠ ⊤ := by
                  intro h; rw [h, EReal.sub_top] at hy1; exact EReal.bot_ne_coe _ hy1
                obtain ⟨γ, hγ⟩ := toR _ hg0 (gs_ne_top _)
                obtain ⟨φ, hφ⟩ := toR _ (fs_ne_bot _) hf0
                rw [hγ, hφ, ← EReal.coe_sub] at hy1
                have e1 := EReal.coe_eq_coe_iff.1 hx3
                have e2 := EReal.coe_eq_coe_iff.1 hy1
                exact SOL xb yb a b γ φ ha hb hγ hφ (by linarith only [e1, e2])
              · obtain ⟨k, hk, hh0, hdv, -⟩ := SAD xb yb hs
                exact ⟨hk.trans hh0.symm, hk.trans hdv.symm⟩
