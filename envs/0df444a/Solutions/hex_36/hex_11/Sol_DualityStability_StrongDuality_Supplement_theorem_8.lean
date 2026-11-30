-- Prove2me | solution 1 for DualityStability.StrongDuality.Supplement.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:26:40.270194+00:00
-- url     : https://prove2.me/submissions/56d67ea7-304e-49f9-9ea6-cbaafb59928c

import Definitions.hex_4e.hex_99.Def_DualityStability_StrongDuality_Supplement_Solution
import Definitions.hex_ef.hex_21.Def_DualityStability_StrongDuality_Supplement_Extremality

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

/-- Theorem 8, p. 184: (P) and (P*) are stably set iff the extremality conditions can be
satisfied; in that case `x̄` solves (P) and `ȳ*` solves (P*) iff they satisfy the
extremality conditions. -/
theorem solution (p : Program E E' F F') :
    ((StablySet p.h ∧ StablySet p.dualH) ↔ ∃ (x : E) (y' : F'), Extremal p x y') ∧
      ((StablySet p.h ∧ StablySet p.dualH) →
        ∀ (xb : E) (yb : F'),
          (IsPrimalSolution p xb ∧ IsDualSolution p yb) ↔ Extremal p xb yb) := by
            classical
            have qle : ∀ (a : EReal) (ε r w : ℝ), 0 < ε → a ≤ (w : EReal) →
                ((ε⁻¹ : ℝ) : EReal) * (a - (r : EReal)) ≤ ((ε⁻¹ * (w - r) : ℝ) : EReal) := by
              intro a ε r w hε ha
              induction a using EReal.rec with
              | bot => simp [EReal.coe_mul_bot_of_pos (inv_pos.mpr hε)]
              | top => simp at ha
              | coe a =>
                have : a ≤ w := by exact_mod_cast ha
                have h2 : ((ε⁻¹ : ℝ) : EReal) * ((a : EReal) - (r : EReal)) = ((ε⁻¹ * (a - r) : ℝ) : EReal) := by norm_cast
                rw [h2]; exact_mod_cast (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hε.le))
            have SQ : ∀ (hX : (F × E') → EReal) (r : ℝ), EpiConvex hX → hX 0 = r → StablySet hX →
                ∃ φ : (F × E') →L[ℝ] ℝ, ∀ z, ((r + φ z : ℝ) : EReal) ≤ hX z := by
              intro hX r hcv h0 hst
              have hnu := hst.2
              have hnu' : ∃ U ∈ nhds (0 : (F × E')), ∃ M : ℝ, ∀ z ∈ U, ((-M : ℝ) : EReal) ≤ rightDerivative hX r z := by
                by_contra hc
                push Not at hc
                exact hnu ⟨r, h0, hc⟩
              obtain ⟨U, hU, M, hM⟩ := hnu'
              have ray : ∀ (z : (F × E')) (η δ t : ℝ), 0 < δ → δ ≤ η → hX (η • z) ≤ (t : EReal) →
                  hX (δ • z) ≤ ((r + (δ/η) * (t - r) : ℝ) : EReal) := by
                intro z η δ t hδ hδη ht
                have hη : 0 < η := lt_of_lt_of_le hδ hδη
                have m1 : ((0 : (F × E')), r) ∈ {q : (F × E') × ℝ | hX q.1 ≤ (q.2 : EReal)} := by simp [h0]
                have m2 : (η • z, t) ∈ {q : (F × E') × ℝ | hX q.1 ≤ (q.2 : EReal)} := ht
                have hab : (1 - δ/η) + δ/η = 1 := by ring
                have := hcv m1 m2 (sub_nonneg.mpr ((div_le_one hη).mpr hδη)) (by positivity) hab
                simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add, smul_smul,
                  smul_eq_mul] at this
                have e : δ / η * η = δ := by field_simp
                rw [e] at this
                refine this.trans (le_of_eq ?_)
                congr 1; ring
              have key : ∀ z ∈ U, ∀ (η t : ℝ), 0 < η → hX (η • z) ≤ (t : EReal) → r - η * M ≤ t := by
                intro z hz η t hη ht
                by_contra hlt
                push Not at hlt
                have hq : (t - r) / η < -M := by rw [div_lt_iff₀ hη]; linarith
                have hD : rightDerivative hX r z ≤ (((t - r)/η : ℝ) : EReal) := by
                  refine Filter.liminf_le_of_frequently_le ?_ (by isBoundedDefault)
                  apply Filter.Eventually.frequently
                  filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
                  have h1 := ray z η ε t hε.1 hε.2.le ht
                  have h2 := qle _ ε r _ hε.1 h1
                  have hε0 : ε ≠ 0 := hε.1.ne'
                  have hη0 : η ≠ 0 := hη.ne'
                  refine h2.trans (le_of_eq ?_)
                  congr 1; field_simp; ring
                have h3 := (hM z hz).trans hD
                have : -M ≤ (t-r)/η := by exact_mod_cast h3
                linarith
              obtain ⟨s, ⟨hs0, hscv⟩, hsU⟩ := (LocallyConvexSpace.convex_basis_zero ℝ (F × E')).mem_iff.mp hU
              have hVo : IsOpen (interior s) := isOpen_interior
              have hVc : Convex ℝ (interior s) := hscv.interior
              have hV0 : (0:(F × E')) ∈ interior s := mem_interior_iff_mem_nhds.mpr hs0
              have hVU : interior s ⊆ U := interior_subset.trans hsU
              set M' := max M 0 with hM'
              have hMM : M ≤ M' := le_max_left _ _
              have hM0 : 0 ≤ M' := le_max_right _ _
              set O : Set ((F × E') × ℝ) := (interior s) ×ˢ Set.Iio (-M') with hO
              set T : Set ((F × E') × ℝ) := {q | ∃ η : ℝ, 0 < η ∧ hX (η • q.1) ≤ ((r + η * q.2 : ℝ) : EReal)} with hT
              have hOo : IsOpen O := hVo.prod isOpen_Iio
              have hOc : Convex ℝ O := hVc.prod (convex_Iio _)
              have hTc : Convex ℝ T := by
                intro q1 hq1 q2 hq2 a b ha hb hab
                obtain ⟨η1, hη1, h1⟩ := hq1
                obtain ⟨η2, hη2, h2⟩ := hq2
                have hδ : 0 < min η1 η2 := lt_min hη1 hη2
                have e1 := ray q1.1 η1 (min η1 η2) (r + η1 * q1.2) hδ (min_le_left _ _) h1
                have e2 := ray q2.1 η2 (min η1 η2) (r + η2 * q2.2) hδ (min_le_right _ _) h2
                have e1' : hX ((min η1 η2) • q1.1) ≤ ((r + (min η1 η2) * q1.2 : ℝ) : EReal) := by
                  refine e1.trans (le_of_eq ?_); congr 1; field_simp; ring
                have e2' : hX ((min η1 η2) • q2.1) ≤ ((r + (min η1 η2) * q2.2 : ℝ) : EReal) := by
                  refine e2.trans (le_of_eq ?_); congr 1; field_simp; ring
                have m1 : ((min η1 η2) • q1.1, r + (min η1 η2) * q1.2) ∈ {q : (F × E') × ℝ | hX q.1 ≤ (q.2 : EReal)} := e1'
                have m2 : ((min η1 η2) • q2.1, r + (min η1 η2) * q2.2) ∈ {q : (F × E') × ℝ | hX q.1 ≤ (q.2 : EReal)} := e2'
                have m := hcv m1 m2 ha hb hab
                simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at m
                refine ⟨min η1 η2, hδ, ?_⟩
                simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                have ex : (min η1 η2) • (a • q1.1 + b • q2.1) = a • (min η1 η2) • q1.1 + b • (min η1 η2) • q2.1 := by
                  rw [smul_add, smul_comm (min η1 η2) a, smul_comm (min η1 η2) b]
                rw [ex]
                refine m.trans (le_of_eq ?_)
                congr 1
                have hb' : b = 1 - a := by linarith
                subst hb'; ring
              have hdisj : Disjoint O T := by
                rw [Set.disjoint_left]
                rintro ⟨v, s'⟩ ⟨hv, hs'⟩ ⟨η, hη, hle⟩
                have := key v (hVU hv) η _ hη hle
                simp only [Set.mem_Iio] at hs'
                nlinarith
              obtain ⟨Λ, u, hΛO, hΛT⟩ := geometric_hahn_banach_open hOc hOo hTc hdisj
              have T0 : ((0:(F × E')), (0:ℝ)) ∈ T := ⟨1, one_pos, by simp [h0]⟩
              have hu : u ≤ 0 := by
                have h1 := hΛT _ T0
                rw [show ((0:(F × E')),(0:ℝ)) = 0 from rfl, map_zero] at h1; exact h1
              have Tcone : ∀ q ∈ T, ∀ l : ℝ, 0 < l → l • q ∈ T := by
                rintro ⟨z, s'⟩ ⟨η, hη, hle⟩ l hl
                refine ⟨η / l, div_pos hη hl, ?_⟩
                simp only [Prod.smul_fst, Prod.smul_snd, smul_smul, smul_eq_mul]
                have e : η / l * l = η := by field_simp
                rw [e]; refine hle.trans (le_of_eq ?_); congr 1; field_simp
              have Tnn : ∀ q ∈ T, 0 ≤ Λ q := by
                intro q hq
                by_contra hneg; push Not at hneg
                have hl : 0 < (|u| + 1) / (-Λ q) := div_pos (by positivity) (by linarith)
                have h1 := hΛT _ (Tcone q hq _ hl)
                rw [map_smul, smul_eq_mul] at h1
                have hq0 : Λ q ≠ 0 := hneg.ne
                have e : (|u|+1)/(-Λ q) * Λ q = -(|u|+1) := by field_simp
                rw [e] at h1
                linarith [neg_abs_le u]
              have hc : 0 < Λ ((0:(F × E')), (1:ℝ)) := by
                have h1 := hΛO ((0:(F × E')), -(M'+1)) ⟨hV0, by simp only [Set.mem_Iio]; linarith⟩
                have e : Λ ((0:(F × E')), -(M'+1)) = -(M'+1) * Λ ((0:(F × E')), (1:ℝ)) := by
                  rw [show ((0:(F × E')), -(M'+1)) = (-(M'+1)) • ((0:(F × E')), (1:ℝ)) by simp, map_smul, smul_eq_mul]
                rw [e] at h1
                nlinarith
              have hsplit : ∀ z τ, Λ (z, τ) = Λ (z, 0) + τ * Λ ((0:(F × E')), (1:ℝ)) := by
                intro z τ
                rw [show (z, τ) = (z, (0:ℝ)) + τ • ((0:(F × E')), (1:ℝ)) by simp, map_add, map_smul, smul_eq_mul]
              refine ⟨-((Λ ((0:(F × E')), (1:ℝ)))⁻¹) • (Λ.comp (ContinuousLinearMap.inl ℝ (F × E') ℝ)), ?_⟩
              intro z
              by_contra hlt; push Not at hlt
              obtain ⟨w, hw1, hw2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
              have hT' : (z, w - r) ∈ T := ⟨1, one_pos, by
                simp only [one_smul, one_mul]; refine hw1.le.trans (le_of_eq ?_); congr 1; ring⟩
              have h1 := Tnn _ hT'
              rw [hsplit] at h1
              have hw2' : w < r + -((Λ ((0:(F × E')), (1:ℝ)))⁻¹ * Λ (z, 0)) := by
                have := hw2
                simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
                  ContinuousLinearMap.inl_apply, smul_eq_mul, neg_mul] at this
                exact_mod_cast this
              have e : (Λ ((0:(F × E')), (1:ℝ)))⁻¹ * Λ (z, 0) * Λ ((0:(F × E')), (1:ℝ)) = Λ (z, 0) := by field_simp
              nlinarith
            have ctop : ∀ a : EReal, a ≠ ⊥ → a = ⊤ ∨ ∃ α : ℝ, a = α := by
              intro a ha
              induction a using EReal.rec with
              | bot => exact absurd rfl ha
              | top => exact Or.inl rfl
              | coe a => exact Or.inr ⟨a, rfl⟩
            have cbot : ∀ a : EReal, a ≠ ⊤ → a = ⊥ ∨ ∃ α : ℝ, a = α := by
              intro a ha
              induction a using EReal.rec with
              | bot => exact Or.inl rfl
              | top => exact absurd rfl ha
              | coe a => exact Or.inr ⟨a, rfl⟩
            have fin2 : ∀ a b : EReal, a ≠ ⊥ → b ≠ ⊤ → ∀ t : ℝ, a - b ≤ t →
                ∃ α β : ℝ, a = α ∧ b = β ∧ α - β ≤ t := by
              intro a b ha hb t h
              induction a using EReal.rec with
              | bot => exact absurd rfl ha
              | top =>
                induction b using EReal.rec with
                | bot => simp at h
                | top => exact absurd rfl hb
                | coe b => simp at h
              | coe a =>
                induction b using EReal.rec with
                | bot => simp at h
                | top => exact absurd rfl hb
                | coe b => exact ⟨a, b, rfl, rfl, by exact_mod_cast h⟩
            have aux1 : ∀ (G : EReal) (a b κ : ℝ), ((a - b + κ : ℝ) : EReal) ≤ G →
                (a : EReal) - (b : EReal) ≤ G - κ := by
              intro G a b κ h
              induction G using EReal.rec with
              | bot => exact absurd h (not_le.mpr (EReal.bot_lt_coe _))
              | top => simp
              | coe g =>
                have : a - b + κ ≤ g := by exact_mod_cast h
                have : a - b ≤ g - κ := by linarith
                exact_mod_cast this
            have Fne : ∀ w : E', p.fstar w ≠ ⊥ := by
              intro w
              obtain ⟨x0, hx0⟩ := p.f_some_finite
              obtain ⟨α, hα⟩ := (ctop _ (p.f_no_neg_inf x0)).resolve_left hx0
              have k : ((p.ePair.pair x0 w : ℝ) : EReal) - p.f x0 ≤ p.fstar w :=
                le_iSup (fun x => ((p.ePair.pair x w : ℝ) : EReal) - p.f x) x0
              rw [hα] at k
              intro hb; rw [hb] at k
              rw [← EReal.coe_sub] at k; exact absurd k (not_le.mpr (EReal.bot_lt_coe _))
            have Gne : ∀ y : F', p.gstar y ≠ ⊤ := by
              intro y
              obtain ⟨y0, hy0⟩ := p.g_some_finite
              obtain ⟨γ, hγ⟩ := (cbot _ (p.g_no_pos_inf y0)).resolve_left hy0
              have k : p.gstar y ≤ ((p.fPair.pair y0 y : ℝ) : EReal) - p.g y0 :=
                iInf_le (fun v => ((p.fPair.pair v y : ℝ) : EReal) - p.g v) y0
              rw [hγ] at k
              intro hb; rw [hb] at k
              rw [← EReal.coe_sub] at k; exact absurd k (not_le.mpr (EReal.coe_lt_top _))
            have hconv : EpiConvex p.h := by
              intro q1 hq1 q2 hq2 a b ha hb hab
              simp only [Set.mem_ofPred_eq] at hq1 hq2 ⊢
              by_contra hlt; push Not at hlt
              obtain ⟨w, hw1, hw2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
              have hw1' : a * q1.2 + b * q2.2 < w := by
                have := hw1
                simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
                exact_mod_cast this
              set ε := w - (a * q1.2 + b * q2.2) with hε
              have hε0 : 0 < ε := by linarith
              have l1 : p.h q1.1 < ((q1.2 + ε/2 : ℝ) : EReal) :=
                lt_of_le_of_lt hq1 (by exact_mod_cast (by linarith : q1.2 < q1.2 + ε/2))
              have l2 : p.h q2.1 < ((q2.2 + ε/2 : ℝ) : EReal) :=
                lt_of_le_of_lt hq2 (by exact_mod_cast (by linarith : q2.2 < q2.2 + ε/2))
              obtain ⟨x1, hx1⟩ := iInf_lt_iff.mp l1
              obtain ⟨x2, hx2⟩ := iInf_lt_iff.mp l2
              obtain ⟨α1, β1, hf1, hg1, hs1⟩ := fin2 (p.f x1) (p.g (p.A x1 - q1.1)) (p.f_no_neg_inf x1)
                (p.g_no_pos_inf _) _ hx1.le
              obtain ⟨α2, β2, hf2, hg2, hs2⟩ := fin2 (p.f x2) (p.g (p.A x2 - q2.1)) (p.f_no_neg_inf x2)
                (p.g_no_pos_inf _) _ hx2.le
              have mf := p.f_convex (x := (x1, α1)) (y := (x2, α2)) (by simp [hf1]) (by simp [hf2]) ha hb hab
              have mg := p.g_concave (x := (p.A x1 - q1.1, -β1)) (y := (p.A x2 - q2.1, -β2))
                (by simp [hg1]) (by simp [hg2]) ha hb hab
              simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at mf mg
              have e : p.A (a • x1 + b • x2) - (a • q1 + b • q2).1 =
                  a • (p.A x1 - q1.1) + b • (p.A x2 - q2.1) := by
                simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_sub]; abel
              have hle : p.h (a • q1 + b • q2).1 ≤ p.primalAt (a • q1 + b • q2).1 (a • x1 + b • x2) :=
                iInf_le _ _
              unfold Program.primalAt at hle
              rw [e] at hle
              have hsum : p.f (a • x1 + b • x2) - p.g (a • (p.A x1 - q1.1) + b • (p.A x2 - q2.1)) ≤
                  ((a*α1 + b*α2 + (a * -β1 + b * -β2) : ℝ) : EReal) := by
                rw [sub_eq_add_neg, EReal.coe_add]; exact add_le_add mf mg
              have m1 := mul_le_mul_of_nonneg_left hs1 ha
              have m2 := mul_le_mul_of_nonneg_left hs2 hb
              have : a*α1 + b*α2 + (a * -β1 + b * -β2) < w := by nlinarith
              exact absurd (lt_of_le_of_lt (hle.trans hsum) (by exact_mod_cast this)) (not_lt.mpr hw2.le)
            have gsconv : ∀ (y1 y2 : F') (t1 t2 a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
                -p.gstar y1 ≤ (t1:EReal) → -p.gstar y2 ≤ (t2:EReal) →
                -p.gstar (a • y1 + b • y2) ≤ ((a*t1 + b*t2 : ℝ) : EReal) := by
              intro y1 y2 t1 t2 a b ha hb hab h1 h2
              rw [EReal.neg_le] at h1 h2 ⊢
              refine le_iInf fun v => ?_
              have k1 := h1.trans (iInf_le (fun v => ((p.fPair.pair v y1 : ℝ) : EReal) - p.g v) v)
              have k2 := h2.trans (iInf_le (fun v => ((p.fPair.pair v y2 : ℝ) : EReal) - p.g v) v)
              rcases cbot _ (p.g_no_pos_inf v) with hgv | ⟨γ, hγ⟩
              · rw [hgv, sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
                exact le_top
              · simp only [hγ] at k1 k2 ⊢
                simp only [map_add, map_smul, smul_eq_mul]
                have k1' : -t1 ≤ p.fPair.pair v y1 - γ := by exact_mod_cast k1
                have k2' : -t2 ≤ p.fPair.pair v y2 - γ := by exact_mod_cast k2
                have m1 := mul_le_mul_of_nonneg_left k1' ha
                have m2 := mul_le_mul_of_nonneg_left k2' hb
                have hγ1 : a*γ + b*γ = γ := by rw [← add_mul, hab, one_mul]
                have goal : -(a*t1+b*t2) ≤ a * p.fPair.pair v y1 + b * p.fPair.pair v y2 - γ := by nlinarith
                exact_mod_cast goal
            have fsconv : ∀ (w1 w2 : E') (s1 s2 a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
                p.fstar w1 ≤ (s1:EReal) → p.fstar w2 ≤ (s2:EReal) →
                p.fstar (a • w1 + b • w2) ≤ ((a*s1 + b*s2 : ℝ) : EReal) := by
              intro w1 w2 s1 s2 a b ha hb hab h1 h2
              refine iSup_le fun x => ?_
              have k1 := (le_iSup (fun x => ((p.ePair.pair x w1 : ℝ) : EReal) - p.f x) x).trans h1
              have k2 := (le_iSup (fun x => ((p.ePair.pair x w2 : ℝ) : EReal) - p.f x) x).trans h2
              rcases ctop _ (p.f_no_neg_inf x) with hfx | ⟨α, hα⟩
              · simp only [hfx]; simp
              · simp only [hα] at k1 k2 ⊢
                simp only [map_add, map_smul, smul_eq_mul]
                have k1' : p.ePair.pair x w1 - α ≤ s1 := by exact_mod_cast k1
                have k2' : p.ePair.pair x w2 - α ≤ s2 := by exact_mod_cast k2
                have m1 := mul_le_mul_of_nonneg_left k1' ha
                have m2 := mul_le_mul_of_nonneg_left k2' hb
                have hα1 : a*α + b*α = α := by rw [← add_mul, hab, one_mul]
                have goal : a * p.ePair.pair x w1 + b * p.ePair.pair x w2 - α ≤ a*s1 + b*s2 := by nlinarith
                exact_mod_cast goal
            have Hconv : EpiConvex p.dualH := by
              intro q1 hq1 q2 hq2 a b ha hb hab
              simp only [Set.mem_ofPred_eq] at hq1 hq2 ⊢
              by_contra hlt; push Not at hlt
              obtain ⟨w, hw1, hw2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
              have hw1' : a * q1.2 + b * q2.2 < w := by
                have := hw1
                simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
                exact_mod_cast this
              set ε := w - (a * q1.2 + b * q2.2) with hε
              have hε0 : 0 < ε := by linarith
              have l1 : p.dualH q1.1 < ((q1.2 + ε/2 : ℝ) : EReal) :=
                lt_of_le_of_lt hq1 (by exact_mod_cast (by linarith : q1.2 < q1.2 + ε/2))
              have l2 : p.dualH q2.1 < ((q2.2 + ε/2 : ℝ) : EReal) :=
                lt_of_le_of_lt hq2 (by exact_mod_cast (by linarith : q2.2 < q2.2 + ε/2))
              obtain ⟨y1, hy1⟩ := iInf_lt_iff.mp l1
              obtain ⟨y2, hy2⟩ := iInf_lt_iff.mp l2
              obtain ⟨α1, β1, hg1, hf1, hs1⟩ := fin2 (-p.gstar y1) (-p.fstar (p.Astar y1 - q1.1))
                (by simpa using Gne y1) (by simpa using Fne _) _ hy1.le
              obtain ⟨α2, β2, hg2, hf2, hs2⟩ := fin2 (-p.gstar y2) (-p.fstar (p.Astar y2 - q2.1))
                (by simpa using Gne y2) (by simpa using Fne _) _ hy2.le
              have mg := gsconv y1 y2 α1 α2 a b ha hb hab hg1.le hg2.le
              have hf1' : p.fstar (p.Astar y1 - q1.1) ≤ ((-β1 : ℝ) : EReal) := by
                rw [EReal.coe_neg, ← hf1, neg_neg]
              have hf2' : p.fstar (p.Astar y2 - q2.1) ≤ ((-β2 : ℝ) : EReal) := by
                rw [EReal.coe_neg, ← hf2, neg_neg]
              have mf := fsconv _ _ (-β1) (-β2) a b ha hb hab hf1' hf2'
              have e : p.Astar (a • y1 + b • y2) - (a • q1 + b • q2).1 =
                  a • (p.Astar y1 - q1.1) + b • (p.Astar y2 - q2.1) := by
                simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_sub]; abel
              have hle : p.dualH (a • q1 + b • q2).1 ≤ -p.gstar (a • y1 + b • y2) -
                  -p.fstar (p.Astar (a • y1 + b • y2) - (a • q1 + b • q2).1) :=
                iInf_le (fun y' => -p.gstar y' - -p.fstar (p.Astar y' - (a • q1 + b • q2).1)) _
              rw [e] at hle
              have hsum : -p.gstar (a • y1 + b • y2) - -p.fstar (a • (p.Astar y1 - q1.1) + b • (p.Astar y2 - q2.1)) ≤
                  ((a*α1 + b*α2 + (a * -β1 + b * -β2) : ℝ) : EReal) := by
                rw [sub_eq_add_neg, neg_neg, EReal.coe_add]; exact add_le_add mg mf
              have m1 := mul_le_mul_of_nonneg_left hs1 ha
              have m2 := mul_le_mul_of_nonneg_left hs2 hb
              have : a*α1 + b*α2 + (a * -β1 + b * -β2) < w := by nlinarith
              exact absurd (lt_of_le_of_lt (hle.trans hsum) (by exact_mod_cast this)) (not_lt.mpr hw2.le)
            -- real-ification helpers
            clear qle ctop cbot fin2 aux1 gsconv fsconv Fne Gne
            have toR : ∀ v : EReal, v ≠ ⊤ → v ≠ ⊥ → ∃ a : ℝ, v = a :=
              fun v h1 h2 => ⟨v.toReal, (EReal.coe_toReal h1 h2).symm⟩
            have H1 : ∀ (x : E) (x' : E'), (p.ePair.pair x x' : EReal) - p.f x ≤ p.fstar x' :=
              fun x x' => le_iSup (fun x : E => (p.ePair.pair x x' : EReal) - p.f x) x
            have H2 : ∀ (y : F) (y' : F'), p.gstar y' ≤ (p.fPair.pair y y' : EReal) - p.g y :=
              fun y y' => iInf_le (fun y : F => (p.fPair.pair y y' : EReal) - p.g y) y
            have H3 : ∀ x' : E', p.fstar x' ≠ ⊥ := by
              intro x' hb
              obtain ⟨x0, hx0⟩ := p.f_some_finite
              obtain ⟨a, ha⟩ := toR _ hx0 (p.f_no_neg_inf x0)
              have := H1 x0 x'
              rw [hb, ha] at this
              exact absurd (le_bot_iff.mp this) (EReal.coe_ne_bot _)
            have H4 : ∀ y' : F', p.gstar y' ≠ ⊤ := by
              intro y' ht
              obtain ⟨y0, hy0⟩ := p.g_some_finite
              obtain ⟨b, hb⟩ := toR _ (p.g_no_pos_inf y0) hy0
              have := H2 y0 y'
              rw [ht, hb] at this
              exact absurd (top_le_iff.mp this) (EReal.coe_ne_top _)
            -- perturbed weak duality
            have PWD : ∀ (z : F) (x : E) (y' : F'),
                p.dualAt y' + (p.fPair.pair z y' : EReal) ≤ p.primalAt z x := by
              intro z x y'
              unfold Program.primalAt
              by_cases hfx : p.f x = ⊤
              · rw [hfx, EReal.top_sub (p.g_no_pos_inf _)]; exact le_top
              by_cases hg : p.g (p.A x - z) = ⊥
              · rw [hg, EReal.sub_bot (p.f_no_neg_inf _)]; exact le_top
              obtain ⟨a, ha⟩ := toR _ hfx (p.f_no_neg_inf x)
              obtain ⟨b, hb⟩ := toR _ (p.g_no_pos_inf _) hg
              have h1 := H1 x (p.Astar y')
              have h2 := H2 (p.A x - z) y'
              rw [ha] at h1 ⊢; rw [hb] at h2 ⊢
              have h3 : p.dualAt y' ≤ (((p.fPair.pair (p.A x - z) y' - b) - (p.ePair.pair x (p.Astar y') - a) : ℝ) : EReal) := by
                unfold Program.dualAt
                have := EReal.sub_le_sub h2 h1
                simpa [EReal.coe_sub] using this
              calc p.dualAt y' + (p.fPair.pair z y' : EReal)
                  ≤ (((p.fPair.pair (p.A x - z) y' - b) - (p.ePair.pair x (p.Astar y') - a) : ℝ) : EReal)
                      + (p.fPair.pair z y' : EReal) := add_le_add_left h3 _
                _ = ((a - b : ℝ) : EReal) := by
                    rw [← EReal.coe_add]; congr 1
                    rw [← p.adjoint]; simp only [map_sub, LinearMap.sub_apply]; ring
                _ = (a : EReal) - b := by norm_cast
            -- dual perturbed weak duality
            have DPWD : ∀ (z' : E') (y' : F') (x : E),
                -p.primalAt 0 x - (p.ePair.pair x z' : EReal) ≤ (-p.gstar y') - (-p.fstar (p.Astar y' - z')) := by
              intro z' y' x
              unfold Program.primalAt
              by_cases hfx : p.f x = ⊤
              · rw [hfx, EReal.top_sub (p.g_no_pos_inf _)]; simp
              by_cases hg : p.g (p.A x - 0) = ⊥
              · rw [hg, EReal.sub_bot (p.f_no_neg_inf _)]; simp
              obtain ⟨a, ha⟩ := toR _ hfx (p.f_no_neg_inf x)
              obtain ⟨b, hb⟩ := toR _ (p.g_no_pos_inf _) hg
              have h1 := H1 x (p.Astar y' - z')
              have h2 := H2 (p.A x - 0) y'
              rw [ha] at h1 ⊢; rw [hb] at h2 ⊢
              have h3 := EReal.sub_le_sub (EReal.neg_le_neg_iff.mpr h2) (EReal.neg_le_neg_iff.mpr h1)
              refine le_trans (le_of_eq ?_) h3
              rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_neg,
                ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub]
              congr 1
              rw [sub_zero, p.adjoint]; simp only [map_sub]; ring
            have LX_P : ∀ (φ : (E × F) → EReal), EpiConvex φ → ∀ (x0 : (E × F)) (r r' : ℝ), r < r' →
                (∀ᶠ x in nhds x0, (r' : EReal) < φ x) →
                ((∃ c : ℝ, ∃ᶠ x in nhds x0, φ x ≤ c) ∨ ∃ (x1' : (E × F) →L[ℝ] ℝ) (b1 : ℝ), ∀ x, ((x1' x + b1 : ℝ) : EReal) ≤ φ x) →
                ∃ (x' : (E × F) →L[ℝ] ℝ) (b : ℝ), (∀ x, ((x' x + b : ℝ) : EReal) ≤ φ x) ∧ r < x' x0 + b := by
              intro φ hφ x0 r r' hrr' hev hdisj
              have hSc : Convex ℝ (closure {q : (E × F) × ℝ | φ q.1 ≤ (q.2 : EReal)}) := hφ.closure
              have hnot : ((x0, r) : (E × F) × ℝ) ∉ closure {q : (E × F) × ℝ | φ q.1 ≤ (q.2 : EReal)} := by
                rw [mem_closure_iff_nhds]; push Not
                refine ⟨{x | (r' : EReal) < φ x} ×ˢ Set.Iio r', prod_mem_nhds hev (Iio_mem_nhds hrr'), ?_⟩
                ext ⟨x, s⟩
                simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_setOf_eq, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_and]
                rintro ⟨h1, h2⟩ h3
                have : (r' : EReal) < s := lt_of_lt_of_le h1 h3
                exact absurd (EReal.coe_lt_coe_iff.mp this) (not_lt.mpr h2.le)
              obtain ⟨Lf, u, hLu, hS⟩ := geometric_hahn_banach_point_closed hSc isClosed_closure hnot
              have hepi : ∀ x (t : ℝ), φ x ≤ t → u < Lf (x, t) := fun x t h => hS _ (subset_closure h)
              have hLf : ∀ (x : (E × F)) (t : ℝ), Lf (x, t) = Lf (x, 0) + t * Lf (0, 1) := by
                intro x t
                have : ((x, t) : (E × F) × ℝ) = (x, 0) + t • ((0 : (E × F)), (1 : ℝ)) := by ext <;> simp
                rw [this, map_add, map_smul, smul_eq_mul]
              set β := Lf (0, 1) with hβdef
              set l : (E × F) →L[ℝ] ℝ := Lf.comp (ContinuousLinearMap.inl ℝ (E × F) ℝ) with hl
              have hlx : ∀ x, l x = Lf (x, 0) := fun x => by simp [hl]
              rw [hLf] at hLu
              by_cases hβ : 0 < β
              · obtain ⟨x', hx'⟩ : ∃ m : (E × F) →L[ℝ] ℝ, ∀ x, ((-β⁻¹) • l) x = m x := ⟨(-β⁻¹) • l, fun _ => rfl⟩
                refine ⟨x', u / β, ?_, ?_⟩
                · intro x
                  by_contra hlt
                  push Not at hlt
                  have h1 := hepi x (x' x + u / β) hlt.le
                  rw [hLf, ← hx', ContinuousLinearMap.smul_apply, hlx, smul_eq_mul] at h1
                  have : Lf (x, 0) + (-β⁻¹ * Lf (x, 0) + u / β) * β = u := by field_simp; ring
                  linarith
                · rw [← hx', ContinuousLinearMap.smul_apply, hlx, smul_eq_mul]
                  have : r < (u - Lf (x0, 0)) / β := by rw [lt_div_iff₀ hβ]; linarith
                  have e : -β⁻¹ * Lf (x0, 0) + u / β = (u - Lf (x0, 0)) / β := by field_simp; ring
                  linarith
              · push Not at hβ
                rcases hdisj with ⟨c, hc⟩ | ⟨x1', b1, hmin⟩
                · exfalso
                  have hcont : Continuous (fun x : (E × F) => Lf (x, c)) := Lf.continuous.comp (Continuous.prodMk_left c)
                  have hrc : r' < c := by
                    obtain ⟨x, hx1, hx2⟩ := (hc.and_eventually hev).exists
                    exact EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le hx2 hx1)
                  have hge : u ≤ Lf (x0, c) := by
                    by_contra hlt; push Not at hlt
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
                    set lam := max 0 ((r + 1 - x1' x0 - b1) / (u - Lf (x0, 0)))
                    have hlam0 : 0 ≤ lam := le_max_left _ _
                    have hlam1 : r + 1 - x1' x0 - b1 ≤ lam * (u - Lf (x0, 0)) := by
                      rw [← div_le_iff₀ hd]; exact le_max_right _ _
                    obtain ⟨x2', hx2'⟩ : ∃ m : (E × F) →L[ℝ] ℝ, ∀ x, ((-lam) • l) x = m x := ⟨(-lam) • l, fun _ => rfl⟩
                    refine ⟨x1' + x2', b1 + lam * u, ?_, ?_⟩
                    · intro x
                      by_cases hx : φ x = ⊤
                      · rw [hx]; exact le_top
                      · refine le_trans ?_ (hmin x)
                        have := hdomu x hx
                        have h2 := hx2' x
                        rw [ContinuousLinearMap.smul_apply, hlx, smul_eq_mul] at h2
                        rw [ContinuousLinearMap.add_apply, ← h2]
                        exact_mod_cast (by nlinarith : x1' x + -lam * Lf (x, 0) + (b1 + lam * u) ≤ x1' x + b1)
                    · have h2 := hx2' x0
                      rw [ContinuousLinearMap.smul_apply, hlx, smul_eq_mul] at h2
                      rw [ContinuousLinearMap.add_apply, ← h2]
                      nlinarith
                  · push Not at hdom
                    refine ⟨x1', r + 1 - x1' x0, fun x => by rw [hdom x]; exact le_top, by linarith⟩
            have FMgen_P : ∀ φ : (E × F) → EReal, EpiConvex φ → LowerSemicontinuous φ → (∀ x, φ x ≠ ⊥) →
                (∃ x, φ x ≠ ⊤) → ∀ (x : (E × F)) (t : ℝ), (t : EReal) < φ x → ∃ (l : (E × F) →L[ℝ] ℝ) (β : ℝ),
                  (∀ y, ((l y + β : ℝ) : EReal) ≤ φ y) ∧ (t : EReal) < ((l x + β : ℝ) : EReal) := by
              intro φ hcv hlsc hnb hsome x t ht
              obtain ⟨r', hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp ht
              obtain ⟨x0, hx0⟩ := hsome
              obtain ⟨a0, ha0⟩ := toR _ hx0 (hnb x0)
              obtain ⟨l1, b1, hl1, -⟩ := LX_P φ hcv x0 (a0 - 1) (a0 - 1/2) (by linarith)
                (hlsc x0 ((a0 - 1/2 : ℝ) : EReal) (show ((a0 - 1/2 : ℝ) : EReal) < φ x0 by rw [ha0]; exact_mod_cast (by linarith : a0 - 1/2 < a0)))
                (Or.inl ⟨a0, fun h => h.self_of_nhds (le_of_eq ha0)⟩)
              obtain ⟨l, b, hl, hlx⟩ := LX_P φ hcv x t r' (by exact_mod_cast hr1) (hlsc x _ hr2) (Or.inr ⟨l1, b1, hl1⟩)
              exact ⟨l, b, hl, by exact_mod_cast hlx⟩
            have FMgen_E : ∀ φ : E → EReal, EpiConvex φ → LowerSemicontinuous φ → (∀ x, φ x ≠ ⊥) →
                (∃ x, φ x ≠ ⊤) → ∀ (x : E) (t : ℝ), (t : EReal) < φ x → ∃ (l : E →L[ℝ] ℝ) (β : ℝ),
                  (∀ y, ((l y + β : ℝ) : EReal) ≤ φ y) ∧ (t : EReal) < ((l x + β : ℝ) : EReal) := by
              intro φ hcv hlsc hnb hsome x t ht
              obtain ⟨x0, hx0⟩ := hsome
              obtain ⟨l, β, hl, hx⟩ := FMgen_P (fun q => φ q.1)
                (hcv.is_linear_preimage (f := fun q : (E × F) × ℝ => (q.1.1, q.2)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
                (fun q y hy => (continuous_fst.tendsto q).eventually (hlsc q.1 y hy)) (fun q => hnb q.1)
                ⟨(x0, 0), hx0⟩ (x, 0) t ht
              exact ⟨l.comp (ContinuousLinearMap.inl ℝ E F), β, fun y => hl (y, 0), hx⟩
            have FMgen_F : ∀ φ : F → EReal, EpiConvex φ → LowerSemicontinuous φ → (∀ x, φ x ≠ ⊥) →
                (∃ x, φ x ≠ ⊤) → ∀ (x : F) (t : ℝ), (t : EReal) < φ x → ∃ (l : F →L[ℝ] ℝ) (β : ℝ),
                  (∀ y, ((l y + β : ℝ) : EReal) ≤ φ y) ∧ (t : EReal) < ((l x + β : ℝ) : EReal) := by
              intro φ hcv hlsc hnb hsome x t ht
              obtain ⟨x0, hx0⟩ := hsome
              obtain ⟨l, β, hl, hx⟩ := FMgen_P (fun q => φ q.2)
                (hcv.is_linear_preimage (f := fun q : (E × F) × ℝ => (q.1.2, q.2)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
                (fun q y hy => (continuous_snd.tendsto q).eventually (hlsc q.2 y hy)) (fun q => hnb q.2)
                ⟨(0, x0), hx0⟩ (0, x) t ht
              exact ⟨l.comp (ContinuousLinearMap.inr ℝ E F), β, fun y => hl (0, y), hx⟩
            have SDgen_F : ∀ φ : F → EReal, EpiConvex φ → StablySet φ → φ 0 ≠ ⊥ →
                ∃ l : F →L[ℝ] ℝ, ∀ z, φ 0 + (l z : EReal) ≤ φ z := by
              intro φ hcv hst h0
              obtain ⟨r, hr⟩ := toR _ hst.1.ne h0
              obtain ⟨l, hl⟩ := SQ (fun q => φ q.1) r
                (hcv.is_linear_preimage (f := fun q : (F × E') × ℝ => (q.1.1, q.2)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩) hr
                ⟨hst.1, fun ⟨r', h0', hU⟩ => hst.2 ⟨r', h0', fun U hU' M => by
                  obtain ⟨⟨z, w⟩, hzw, hlt⟩ := hU (U ×ˢ Set.univ) (prod_mem_nhds hU' Filter.univ_mem) M
                  exact ⟨z, hzw.1, hlt⟩⟩⟩
              exact ⟨l.comp (ContinuousLinearMap.inl ℝ F E'), fun z => by rw [hr, ← EReal.coe_add]; exact hl (z, 0)⟩
            have SDgen_E' : ∀ φ : E' → EReal, EpiConvex φ → StablySet φ → φ 0 ≠ ⊥ →
                ∃ l : E' →L[ℝ] ℝ, ∀ z, φ 0 + (l z : EReal) ≤ φ z := by
              intro φ hcv hst h0
              obtain ⟨r, hr⟩ := toR _ hst.1.ne h0
              obtain ⟨l, hl⟩ := SQ (fun q => φ q.2) r
                (hcv.is_linear_preimage (f := fun q : (F × E') × ℝ => (q.1.2, q.2)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩) hr
                ⟨hst.1, fun ⟨r', h0', hU⟩ => hst.2 ⟨r', h0', fun U hU' M => by
                  obtain ⟨⟨w, z⟩, hzw, hlt⟩ := hU (Set.univ ×ˢ U) (prod_mem_nhds Filter.univ_mem hU') M
                  exact ⟨z, hzw.2, hlt⟩⟩⟩
              exact ⟨l.comp (ContinuousLinearMap.inr ℝ F E'), fun z => by rw [hr, ← EReal.coe_add]; exact hl (0, z)⟩
            clear SQ LX_P FMgen_P
            have STgen_F : ∀ φ : F → EReal, φ 0 < ⊤ → (∃ l : F →L[ℝ] ℝ, ∀ z, φ 0 + (l z : EReal) ≤ φ z) →
                StablySet φ := by
              intro φ h0 hl
              obtain ⟨l, hl⟩ := hl
              refine ⟨h0, ?_⟩
              rintro ⟨r, hr, hU⟩
              obtain ⟨z, hzU, hz⟩ := hU {z | (-1 : ℝ) < l z}
                ((isOpen_lt continuous_const l.continuous).mem_nhds (by simp)) 1
              have hz1 : (-1 : ℝ) < l z := hzU
              have key : ((l z : ℝ) : EReal) ≤ rightDerivative φ r z := by
                unfold rightDerivative
                refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
                filter_upwards [self_mem_nhdsWithin] with ε hε
                have hε : (0 : ℝ) < ε := hε
                have h1 := hl (ε • z)
                rw [hr, map_smul, smul_eq_mul] at h1
                have h2 : ((ε * l z : ℝ) : EReal) ≤ φ (ε • z) - r := by
                  rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)), add_comm]
                  exact h1
                have h3 := PosMulMono.mul_le_mul_of_nonneg_left (a := ((ε⁻¹ : ℝ) : EReal))
                  (EReal.coe_nonneg.mpr (inv_nonneg.mpr hε.le)) h2
                refine le_trans (le_of_eq ?_) h3
                rw [← EReal.coe_mul]; congr 1; field_simp
              have := lt_of_le_of_lt key hz
              rw [EReal.coe_lt_coe_iff] at this; linarith
            have STgen_E' : ∀ φ : E' → EReal, φ 0 < ⊤ → (∃ l : E' →L[ℝ] ℝ, ∀ z, φ 0 + (l z : EReal) ≤ φ z) →
                StablySet φ := by
              intro φ h0 hl
              obtain ⟨l, hl⟩ := hl
              refine ⟨h0, ?_⟩
              rintro ⟨r, hr, hU⟩
              obtain ⟨z, hzU, hz⟩ := hU {z | (-1 : ℝ) < l z}
                ((isOpen_lt continuous_const l.continuous).mem_nhds (by simp)) 1
              have hz1 : (-1 : ℝ) < l z := hzU
              have key : ((l z : ℝ) : EReal) ≤ rightDerivative φ r z := by
                unfold rightDerivative
                refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
                filter_upwards [self_mem_nhdsWithin] with ε hε
                have hε : (0 : ℝ) < ε := hε
                have h1 := hl (ε • z)
                rw [hr, map_smul, smul_eq_mul] at h1
                have h2 : ((ε * l z : ℝ) : EReal) ≤ φ (ε • z) - r := by
                  rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)), add_comm]
                  exact h1
                have h3 := PosMulMono.mul_le_mul_of_nonneg_left (a := ((ε⁻¹ : ℝ) : EReal))
                  (EReal.coe_nonneg.mpr (inv_nonneg.mpr hε.le)) h2
                refine le_trans (le_of_eq ?_) h3
                rw [← EReal.coe_mul]; congr 1; field_simp
              have := lt_of_le_of_lt key hz
              rw [EReal.coe_lt_coe_iff] at this; linarith
            have conv_h : EpiConvex p.h := hconv
            have conv_dH : EpiConvex p.dualH := Hconv
            clear hconv Hconv
            have FM_f : ∀ (x : E) (t : ℝ), (t : EReal) < p.f x →
                ∃ x' : E', (t : EReal) < (p.ePair.pair x x' : EReal) - p.fstar x' := by
              intro x t ht
              obtain ⟨l, β, hl, hx⟩ := FMgen_E p.f p.f_convex p.f_lsc p.f_no_neg_inf p.f_some_finite x t ht
              obtain ⟨x', hx', -⟩ := p.ePair.represents_left l
              refine ⟨x', lt_of_lt_of_le hx ?_⟩
              have hfs : p.fstar x' ≤ ((-β : ℝ) : EReal) := by
                refine iSup_le fun y => ?_
                rw [← hx' y]
                refine le_trans (EReal.sub_le_sub le_rfl (hl y)) (le_of_eq ?_)
                rw [← EReal.coe_sub]; congr 1; ring
              refine le_trans (le_of_eq ?_) (EReal.sub_le_sub le_rfl hfs)
              rw [← hx' x, ← EReal.coe_sub]; congr 1; ring
            have FM_g : ∀ (y : F) (t : ℝ), p.g y < (t : EReal) →
                ∃ y' : F', (p.fPair.pair y y' : EReal) - p.gstar y' < (t : EReal) := by
              intro y t ht
              have ht' : ((-t : ℝ) : EReal) < -p.g y := by
                rw [EReal.coe_neg]; exact EReal.neg_lt_neg_iff.mpr ht
              obtain ⟨l, β, hl, hx⟩ := FMgen_F (fun y => -p.g y) p.g_concave p.g_usc
                (fun y => by simpa using p.g_no_pos_inf y)
                (by obtain ⟨y0, hy0⟩ := p.g_some_finite; exact ⟨y0, by simpa using hy0⟩) y (-t) ht'
              obtain ⟨y', hy', -⟩ := p.fPair.represents_left (-l)
              refine ⟨y', lt_of_le_of_lt ?_ (show (((-l y - β) : ℝ) : EReal) < t from ?_)⟩
              · have hgs : ((β : ℝ) : EReal) ≤ p.gstar y' := by
                  refine le_iInf fun u => ?_
                  have hu := hl u
                  have hgu : p.g u ≤ (((-(l u + β)) : ℝ) : EReal) := by
                    rw [EReal.coe_neg]; exact EReal.le_neg.mpr hu
                  rw [← hy' u]
                  refine le_trans (le_of_eq ?_) (EReal.sub_le_sub le_rfl hgu)
                  rw [← EReal.coe_sub]; congr 1; simp
                refine le_trans (EReal.sub_le_sub le_rfl hgs) (le_of_eq ?_)
                rw [← hy' y, ← EReal.coe_sub]; congr 1
              · have := hx; norm_cast at this ⊢; linarith
            clear FMgen_E FMgen_F
            have WD : ∀ (x : E) (y' : F'), p.dualAt y' ≤ p.primalAt 0 x := by
              intro x y'; simpa using PWD 0 x y'
            have dV_le : p.dualValue ≤ p.h 0 := iSup_le fun y' => le_iInf fun x => WD x y'
            have NEGD : ∀ y' : F', (-p.gstar y') - (-p.fstar (p.Astar y' - 0)) = -p.dualAt y' := by
              intro y'
              unfold Program.dualAt
              rw [sub_zero, EReal.neg_sub (Or.inr (H3 _)) (Or.inl (H4 _)), sub_eq_add_neg, neg_neg]
            have dH0_le : ∀ y', p.dualH 0 ≤ -p.dualAt y' := fun y' => by
              rw [← NEGD]; exact iInf_le (fun y' => (-p.gstar y') - (-p.fstar (p.Astar y' - 0))) y'
            have mkF : ∀ y' : F', ∃ l : F →L[ℝ] ℝ, ∀ z, l z = p.fPair.pair z y' :=
              fun y' => ⟨⟨p.fPair.pair.flip y', p.fPair.continuous_left y'⟩, fun z => rfl⟩
            have mkE : ∀ x : E, ∃ l : E' →L[ℝ] ℝ, ∀ z', l z' = -p.ePair.pair x z' :=
              fun x => ⟨⟨-(p.ePair.pair x), (p.ePair.continuous_right x).neg⟩, fun z => rfl⟩
            -- extremal implies solutions
            have EXT_SOL : ∀ (x : E) (y' : F'), Extremal p x y' →
                ∃ c : ℝ, p.primalAt 0 x = c ∧ p.dualAt y' = c ∧ p.f x ≠ ⊤ ∧ p.g (p.A x) ≠ ⊥ := by
              intro x y' ⟨hg, hf⟩
              have hfx : p.f x ≠ ⊤ := by
                intro htop
                obtain ⟨x0, hx0⟩ := p.f_some_finite
                apply hx0
                have := hf (x0 - x)
                rw [add_sub_cancel, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at this
                exact top_le_iff.mp this
              obtain ⟨a, ha⟩ := toR _ hfx (p.f_no_neg_inf x)
              have hfs : p.fstar (p.Astar y') = ((p.ePair.pair x (p.Astar y') - a : ℝ) : EReal) := by
                apply le_antisymm
                · refine iSup_le fun u => ?_
                  have hu := hf (u - x)
                  rw [add_sub_cancel, ha] at hu
                  by_cases hfu : p.f u = ⊤
                  · rw [hfu, EReal.sub_top]; exact bot_le
                  obtain ⟨b, hb⟩ := toR _ hfu (p.f_no_neg_inf u)
                  rw [hb] at hu ⊢
                  norm_cast at hu ⊢
                  simp only [map_sub, LinearMap.sub_apply] at hu
                  linarith
                · have := H1 x (p.Astar y'); rw [ha] at this; simpa [EReal.coe_sub] using this
              -- g* at y' finite
              have hG_ne_bot : p.gstar y' ≠ ⊥ := by
                intro hb
                obtain ⟨y0, hy0⟩ := p.g_some_finite
                obtain ⟨b, hb0⟩ := toR _ (p.g_no_pos_inf y0) hy0
                obtain ⟨w', hw'⟩ := FM_g y0 (b + 1) (by rw [hb0]; exact_mod_cast (by linarith : b < b + 1))
                have := hg (w' - y')
                rw [add_sub_cancel, hb, EReal.bot_add] at this
                rw [le_bot_iff.mp this, EReal.sub_bot (EReal.coe_ne_bot _)] at hw'
                exact absurd hw' (by simp)
              obtain ⟨G, hG⟩ := toR _ (H4 y') hG_ne_bot
              have hgx : p.g (p.A x) = ((p.fPair.pair (p.A x) y' - G : ℝ) : EReal) := by
                apply le_antisymm
                · have := H2 (p.A x) y'
                  rw [hG] at this
                  by_cases hgb : p.g (p.A x) = ⊥
                  · rw [hgb]; exact bot_le
                  obtain ⟨b, hb⟩ := toR _ (p.g_no_pos_inf _) hgb
                  rw [hb] at this ⊢; norm_cast at this ⊢; linarith
                · by_contra hlt
                  rw [not_le] at hlt
                  -- choose t strictly between
                  have hgne : p.g (p.A x) ≠ ⊤ := p.g_no_pos_inf _
                  obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
                  obtain ⟨w', hw'⟩ := FM_g (p.A x) t ht1
                  have hgw := hg (w' - y')
                  rw [add_sub_cancel, hG] at hgw
                  by_cases hwb : p.gstar w' = ⊥
                  · rw [hwb, EReal.sub_bot (EReal.coe_ne_bot _)] at hw'; exact absurd hw' (by simp)
                  obtain ⟨G', hG'⟩ := toR _ (H4 w') hwb
                  rw [hG'] at hw' hgw
                  norm_cast at hw' hgw ht2
                  simp only [map_sub] at hgw
                  linarith
              refine ⟨a - (p.fPair.pair (p.A x) y' - G), ?_, ?_, hfx, ?_⟩
              · unfold Program.primalAt; rw [sub_zero, ha, hgx]; norm_cast
              · unfold Program.dualAt; rw [hfs, hG]; norm_cast; rw [p.adjoint]; ring
              · rw [hgx]; exact EReal.coe_ne_bot _
            -- subgradient of h from dual bound
            have SUBG : ∀ y' : F', p.h 0 ≤ p.dualAt y' → ∀ z, p.h 0 + (p.fPair.pair z y' : EReal) ≤ p.h z :=
              fun y' hy z => le_iInf fun x => le_trans (add_le_add_left hy _) (PWD z x y')
            have DSUBG : ∀ x : E, p.dualH 0 ≤ -p.primalAt 0 x →
                ∀ z', p.dualH 0 + ((-p.ePair.pair x z' : ℝ) : EReal) ≤ p.dualH z' := by
              intro x hx z'
              refine le_iInf fun y' => le_trans ?_ (DPWD z' y' x)
              rw [EReal.coe_neg, ← sub_eq_add_neg]
              exact EReal.sub_le_sub hx le_rfl
            -- dual bound from subgradient
            have DB : ∀ (y' : F') (c : ℝ), p.h 0 = c → (∀ z, (c : EReal) + (p.fPair.pair z y' : EReal) ≤ p.h z) →
                (c : EReal) ≤ p.dualAt y' := by
              intro y' c hc hz
              have key : p.fstar (p.Astar y') ≤ p.gstar y' - c := by
                refine iSup_le fun x => ?_
                by_cases hfx : p.f x = ⊤
                · rw [hfx, EReal.sub_top]; exact bot_le
                obtain ⟨a, ha⟩ := toR _ hfx (p.f_no_neg_inf x)
                rw [ha]
                rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
                refine le_iInf fun y => ?_
                by_cases hgy : p.g y = ⊥
                · rw [hgy, EReal.sub_bot (EReal.coe_ne_bot _)]; exact le_top
                obtain ⟨b, hb⟩ := toR _ (p.g_no_pos_inf y) hgy
                have h1 := le_trans (hz (p.A x - y)) (iInf_le _ x)
                unfold Program.primalAt at h1
                rw [sub_sub_cancel, ha, hb] at h1
                rw [hb]; norm_cast at h1 ⊢
                rw [← p.adjoint]; simp only [map_sub, LinearMap.sub_apply] at h1; linarith
              have hfs_ne_top : p.fstar (p.Astar y') ≠ ⊤ := by
                intro ht; rw [ht, top_le_iff] at key
                by_cases hb : p.gstar y' = ⊥
                · rw [hb, EReal.bot_sub] at key; exact bot_ne_top key
                obtain ⟨G, hG⟩ := toR _ (H4 y') hb
                rw [hG, ← EReal.coe_sub] at key; exact EReal.coe_ne_top _ key
              obtain ⟨Φ, hΦ⟩ := toR _ hfs_ne_top (H3 _)
              have hG_ne_bot : p.gstar y' ≠ ⊥ := by
                intro hb; rw [hb, EReal.bot_sub, hΦ] at key; exact EReal.coe_ne_bot _ (le_bot_iff.mp key)
              obtain ⟨G, hG⟩ := toR _ (H4 y') hG_ne_bot
              unfold Program.dualAt
              rw [hΦ, hG] at key ⊢; norm_cast at key ⊢; linarith
            have SOL_EXT : ∀ (x : E) (y' : F') (c : ℝ), p.h 0 = c → p.dualValue = c →
                IsPrimalSolution p x → IsDualSolution p y' → Extremal p x y' := by
              rintro x y' c hc hdV ⟨hxC, hxD, hxP⟩ ⟨hyV, -⟩
              obtain ⟨a, ha⟩ := toR _ (lt_top_iff_ne_top.mp hxC) (p.f_no_neg_inf x)
              obtain ⟨b, hb⟩ := toR _ (p.g_no_pos_inf _) (bot_lt_iff_ne_bot.mp hxD)
              have hab : a - b = c := by
                unfold Program.primalAt at hxP; rw [sub_zero, ha, hb, hc] at hxP; exact_mod_cast hxP
              rw [hdV] at hyV
              unfold Program.dualAt at hyV
              have hGb : p.gstar y' ≠ ⊥ := by
                intro h; rw [h, EReal.bot_sub] at hyV; exact EReal.bot_ne_coe _ hyV
              have hFt : p.fstar (p.Astar y') ≠ ⊤ := by
                intro h; rw [h, EReal.sub_top] at hyV; exact EReal.bot_ne_coe _ hyV
              obtain ⟨G, hG⟩ := toR _ (H4 _) hGb
              obtain ⟨Φ, hΦ⟩ := toR _ hFt (H3 _)
              rw [hG, hΦ] at hyV
              have hGΦ : G - Φ = c := by exact_mod_cast hyV
              have h1 := H1 x (p.Astar y'); rw [ha, hΦ] at h1
              have h2 := H2 (p.A x) y'; rw [hb, hG] at h2
              norm_cast at h1 h2
              rw [← p.adjoint] at h1
              refine ⟨fun w => ?_, fun z => ?_⟩
              · have h3 := H2 (p.A x) (y' + w); rw [hb] at h3
                refine le_trans h3 ?_
                rw [hG]; norm_cast; simp only [map_add]; linarith
              · have h3 := H1 (x + z) (p.Astar y'); rw [hΦ] at h3
                by_cases hfz : p.f (x + z) = ⊤
                · rw [hfz]; exact le_top
                obtain ⟨d, hd⟩ := toR _ hfz (p.f_no_neg_inf _)
                rw [hd] at h3 ⊢; rw [ha]; norm_cast at h3 ⊢
                simp only [map_add, LinearMap.add_apply] at h3; rw [← p.adjoint] at h3; have := p.adjoint z y'; linarith
            have GAP : ∀ (u v : EReal) (c : ℝ), u ≠ ⊥ → v ≠ ⊤ → (c : EReal) < u - v →
                ∃ s t : ℝ, (s : EReal) < u ∧ v < t ∧ c < s - t := by
              intro u v c hu hv h
              induction u using EReal.rec with
              | bot => exact absurd rfl hu
              | top =>
                induction v using EReal.rec with
                | bot => exact ⟨c + 1, 0, EReal.coe_lt_top _, EReal.bot_lt_coe _, by linarith⟩
                | coe b => exact ⟨c + b + 2, b + 1, EReal.coe_lt_top _, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
                | top => exact absurd rfl hv
              | coe a =>
                induction v using EReal.rec with
                | bot => exact ⟨a - 1, a - c - 2, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.bot_lt_coe _, by linarith⟩
                | coe b =>
                  have h' : c < a - b := EReal.coe_lt_coe_iff.mp (h.trans_eq (EReal.coe_sub a b).symm)
                  exact ⟨a - (a - b - c)/3, b + (a-b-c)/3, EReal.coe_lt_coe_iff.mpr (by linarith),
                    EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
                | top => exact absurd rfl hv
            have STAB : StablySet p.h ∧ StablySet p.dualH →
                ∃ c : ℝ, p.h 0 = c ∧ p.dualValue = c ∧ (∃ y0, IsDualSolution p y0) ∧ (∃ x0, IsPrimalSolution p x0) := by
              rintro ⟨hs, hds⟩
              have h0bot : p.h 0 ≠ ⊥ := by
                intro hb
                have : p.dualH 0 = ⊤ := by
                  unfold Program.dualH
                  refine top_le_iff.mp (le_iInf fun y' => ?_)
                  have hd : p.dualAt y' = ⊥ :=
                    le_bot_iff.mp (le_trans (le_iSup (fun y' => p.dualAt y') y') (le_trans dV_le hb.le))
                  rw [NEGD, hd]; simp
                exact absurd hds.1 (by rw [this]; exact lt_irrefl _)
              obtain ⟨c, hc⟩ := toR _ hs.1.ne h0bot
              obtain ⟨l, hl⟩ := SDgen_F p.h conv_h hs h0bot
              obtain ⟨y0, hy0, -⟩ := p.fPair.represents_left l
              have hdb : (c:EReal) ≤ p.dualAt y0 := DB y0 c hc (fun z => by rw [← hc, ← hy0 z]; exact hl z)
              have hdV : p.dualValue = c :=
                le_antisymm (hc ▸ dV_le) (le_trans hdb (le_iSup (fun y' => p.dualAt y') y0))
              have hdy0 : p.dualAt y0 = c := le_antisymm (hdV ▸ le_iSup (fun y' => p.dualAt y') y0) hdb
              refine ⟨c, hc, hdV, ⟨y0, by rw [hdy0, hdV], by rw [hdV]; exact EReal.coe_ne_bot _⟩, ?_⟩
              have hdH0 : p.dualH 0 = ((-c : ℝ) : EReal) := by
                apply le_antisymm
                · have := dH0_le y0; rw [hdy0] at this; simpa using this
                · unfold Program.dualH
                  refine le_iInf fun y' => ?_
                  rw [NEGD y', EReal.coe_neg, EReal.neg_le_neg_iff, ← hdV]
                  exact le_iSup (fun y' => p.dualAt y') y'
              obtain ⟨l2, hl2⟩ := SDgen_E' p.dualH conv_dH hds (by rw [hdH0]; exact EReal.coe_ne_bot _)
              obtain ⟨x1, hx1, -⟩ := p.ePair.represents_right l2
              have hP : p.primalAt 0 (-x1) ≤ c := by
                by_contra hlt; rw [not_le] at hlt
                unfold Program.primalAt at hlt; rw [sub_zero] at hlt
                obtain ⟨s, t, hs1, ht1, hst⟩ := GAP _ _ c (p.f_no_neg_inf _) (p.g_no_pos_inf _) hlt
                obtain ⟨x', hx'⟩ := FM_f (-x1) s hs1
                obtain ⟨w', hw'⟩ := FM_g (p.A (-x1)) t ht1
                have hb := hl2 (p.Astar w' - x')
                have hb2 : p.dualH (p.Astar w' - x') ≤ (-p.gstar w') - (-p.fstar x') := by
                  have := iInf_le (fun y' => (-p.gstar y') - (-p.fstar (p.Astar y' - (p.Astar w' - x')))) w'
                  rwa [sub_sub_cancel] at this
                have hfin1 : p.fstar x' ≠ ⊤ := by
                  intro h; rw [h, EReal.sub_top] at hx'; exact absurd hx' (not_lt.mpr bot_le)
                have hfin2 : p.gstar w' ≠ ⊥ := by
                  intro h; rw [h, EReal.sub_bot (EReal.coe_ne_bot _)] at hw'; exact absurd hw' (not_lt.mpr le_top)
                obtain ⟨Φ, hΦ⟩ := toR _ hfin1 (H3 _)
                obtain ⟨G, hG⟩ := toR _ (H4 _) hfin2
                rw [hdH0, hx1] at hb
                have := le_trans hb hb2
                rw [hΦ, hG] at this
                rw [hΦ] at hx'
                rw [hG] at hw'
                norm_cast at this hx' hw'
                rw [p.adjoint] at hw'
                simp only [map_neg, LinearMap.neg_apply, map_sub] at this hx' hw'
                linarith
              have hP' : p.primalAt 0 (-x1) = c := le_antisymm hP (by rw [← hc]; exact iInf_le _ _)
              refine ⟨-x1, ?_, ?_, by rw [hP', hc]⟩
              · show p.f (-x1) < ⊤
                rw [lt_top_iff_ne_top]; intro ht
                unfold Program.primalAt at hP; rw [ht, EReal.top_sub (p.g_no_pos_inf _)] at hP
                exact absurd hP (by simp)
              · show ⊥ < p.g (p.A (-x1))
                rw [bot_lt_iff_ne_bot]; intro hb
                unfold Program.primalAt at hP; rw [sub_zero, hb, EReal.sub_bot (p.f_no_neg_inf _)] at hP
                exact absurd hP (by simp)
            clear SDgen_F SDgen_E' GAP FM_f FM_g conv_h conv_dH DB
            have EXT_c : ∀ x y', Extremal p x y' → ∃ c : ℝ, p.primalAt 0 x = c ∧ p.dualAt y' = c ∧
                p.f x ≠ ⊤ ∧ p.g (p.A x) ≠ ⊥ ∧ p.h 0 = c ∧ p.dualValue = c := by
              intro x y' hxy
              obtain ⟨c, hP, hD, hfx, hgx⟩ := EXT_SOL x y' hxy
              have hc : p.h 0 = c := le_antisymm (by rw [← hP]; exact iInf_le _ _)
                (by rw [← hD]; exact le_trans (le_iSup (fun y' => p.dualAt y') y') dV_le)
              have hdV : p.dualValue = c := le_antisymm (hc ▸ dV_le) (by rw [← hD]; exact le_iSup (fun y' => p.dualAt y') y')
              exact ⟨c, hP, hD, hfx, hgx, hc, hdV⟩
            refine ⟨⟨fun hst => ?_, fun ⟨x, y', hxy⟩ => ?_⟩, fun hst xb yb => ⟨fun ⟨hx, hy⟩ => ?_, fun hxy => ?_⟩⟩
            · obtain ⟨c, hc, hdV, ⟨y0, hy0⟩, ⟨x0, hx0⟩⟩ := STAB hst
              exact ⟨x0, y0, SOL_EXT x0 y0 c hc hdV hx0 hy0⟩
            · obtain ⟨c, hP, hD, hfx, hgx, hc, hdV⟩ := EXT_c x y' hxy
              refine ⟨STgen_F p.h (by rw [hc]; exact EReal.coe_lt_top _) ?_, STgen_E' p.dualH ?_ ?_⟩
              · obtain ⟨l, hl⟩ := mkF y'
                exact ⟨l, fun z => by rw [hl]; exact SUBG y' (hc.trans hD.symm).le z⟩
              · refine lt_of_le_of_lt (dH0_le y') ?_
                rw [hD, ← EReal.coe_neg]; exact EReal.coe_lt_top _
              · obtain ⟨l, hl⟩ := mkE x
                refine ⟨l, fun z' => ?_⟩
                rw [hl]; exact DSUBG x (by rw [hP, ← hD]; exact dH0_le y') z'
            · obtain ⟨c, hc, hdV, -, -⟩ := STAB hst
              exact SOL_EXT xb yb c hc hdV hx hy
            · obtain ⟨c, hP, hD, hfx, hgx, hc, hdV⟩ := EXT_c xb yb hxy
              refine ⟨⟨lt_top_iff_ne_top.mpr hfx, bot_lt_iff_ne_bot.mpr hgx, by rw [hP, hc]⟩,
                by rw [hD, hdV], by rw [hdV]; exact EReal.coe_ne_bot _⟩
