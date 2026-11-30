-- Prove2me | solution 1 for StrictCQ.Scaled.Supplement.limNormal_subset_polar_linCone
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:53.57735+00:00
-- url     : https://prove2.me/submissions/bca0ef9a-003e-4282-9028-fbff4f8e9355

import Mathlib
import Definitions.hex_f2.hex_37.Def_StrictCQ_AGP_LAGP
import Definitions.hex_24.hex_c2.Def_StrictCQ_CAKKT_Setting

open StrictCQ

/-- The main inclusion in the proof of Theorem 6.5, p. 24, under LAGP-regularity. -/
theorem solution {n m p : ℕ} (C : StrictCQ.AGP.Constraints n m p)
    (xs : EuclideanSpace ℝ (Fin n)) (hC : C.IsC1) (hxs : xs ∈ C.feasible)
    (hreg : C.LAGPRegular xs) :
    StrictCQ.CAKKT.limNormal C.feasible xs ⊆ StrictCQ.AGP.polar (C.linCone xs) := by
      classical
      let E := EuclideanSpace ℝ (Fin n)
      have hdiffh (i : Fin m) (x : E) := (hC.1 i).differentiable (by norm_num) |>.differentiableAt (x := x)
      have hdiffg (j : Fin p) (x : E) := (hC.2 j).differentiable (by norm_num) |>.differentiableAt (x := x)
      have hposder (t : ℝ) : HasDerivAt (fun t : ℝ => (max t 0)^2) (2 * max t 0) t := by
        rcases lt_trichotomy t 0 with ht | ht | ht
        · have he : (fun t : ℝ => (max t 0)^2) =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
            filter_upwards [gt_mem_nhds ht] with u hu
            simp [max_eq_right hu.le]
          simpa [max_eq_right ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he
        · subst t
          have hl : HasDerivWithinAt (fun t : ℝ => (max t 0)^2) 0 (Set.Iic 0) 0 := by
            apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
            · intro u hu
              simp [max_eq_right (show u ≤ 0 from hu)]
            · simp
          have hr : HasDerivWithinAt (fun t : ℝ => (max t 0)^2) 0 (Set.Ici 0) 0 := by
            have hsq : HasDerivAt (fun t : ℝ => t^2) 0 0 := by simpa using (hasDerivAt_pow 2 (0 : ℝ))
            apply hsq.hasDerivWithinAt.congr
            · intro u hu
              simp [max_eq_left (show 0 ≤ u from hu)]
            · simp
          simpa [Set.Iic_union_Ici] using hl.union hr
        · have he : (fun t : ℝ => (max t 0)^2) =ᶠ[nhds t] (fun t => t^2) := by
            filter_upwards [lt_mem_nhds ht] with u hu
            simp [max_eq_left hu.le]
          simpa [max_eq_left ht.le] using (hasDerivAt_pow 2 t).congr_of_eventuallyEq he
      have haffgrad (f : E → ℝ) (hf : StrictCQ.AGP.IsAffine f) (x : E) :
          ∀ y, f y - f x = inner (𝕜 := ℝ) (gradient f x) (y - x) := by
        obtain ⟨a, b, hab⟩ := hf
        have hfun : f = fun y => inner (𝕜 := ℝ) a y + b := funext hab
        have hg : HasGradientAt f a x := by
          rw [hfun, hasGradientAt_iff_hasFDerivAt]
          change HasFDerivAt (fun y => inner (𝕜 := ℝ) a y + b) (innerSL ℝ a) x
          exact ((innerSL ℝ a).hasFDerivAt.add_const b)
        intro y
        rw [hg.gradient, hab y, hab x, inner_sub_right]
        ring
      have hlinclosed : IsClosed C.linPart := by
        simp only [StrictCQ.AGP.Constraints.linPart, Set.ofPred_and, Set.ofPred_forall]
        exact (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (hC.1 i).continuous continuous_const).inter
          (isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le (hC.2 j).continuous continuous_const)
      have hlinconvex : Convex ℝ C.linPart := by
        intro x hx y hy a b ha hb hab
        constructor
        · intro i hi
          obtain ⟨u, v, huv⟩ := hi
          have hx' := hx.1 i ⟨u,v,huv⟩
          have hy' := hy.1 i ⟨u,v,huv⟩
          simp only [huv, inner_add_right, inner_smul_right] at hx' hy' ⊢
          nlinarith [congrArg (fun t : ℝ => t * v) hab]
        · intro j hj
          obtain ⟨u, v, huv⟩ := hj
          have hx' := hx.2 j ⟨u,v,huv⟩
          have hy' := hy.2 j ⟨u,v,huv⟩
          simp only [huv, inner_add_right, inner_smul_right] at hx' hy' ⊢
          nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hx',
            mul_nonpos_of_nonneg_of_nonpos hb hy', congrArg (fun t : ℝ => t * v) hab]
      let P : E → ℝ := fun x => (∑ i, (C.h i x)^2) + ∑ j, (max (C.g j x) 0)^2
      have hPcont : Continuous P := by
        exact (continuous_finsetSum _ fun i _ => (hC.1 i).continuous.pow 2).add
          (continuous_finsetSum _ fun j _ => ((hC.2 j).continuous.max continuous_const).pow 2)
      have hPnonneg (x : E) : 0 ≤ P x := add_nonneg
        (Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
      have hPzero (x : E) : P x = 0 ↔ x ∈ C.feasible := by
        dsimp [P]
        rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
          (Finset.sum_nonneg fun j _ => sq_nonneg _)]
        simp only [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _), Finset.mem_univ,
          forall_const, sq_eq_zero_iff]
        constructor
        · rintro ⟨hh, hg⟩
          exact ⟨hh, fun j => (le_max_left _ _).trans (le_of_eq (hg j))⟩
        · rintro ⟨hh, hg⟩
          exact ⟨hh, fun j => max_eq_right (hg j)⟩
      have hPder (x : E) (hx : x ∈ C.linPart) :
          ∃ L : E →L[ℝ] ℝ, HasFDerivAt P L x ∧
            ∀ y ∈ C.nonlinSet x ∩ C.linPart, L (y - x) ≤ 0 := by
        let L : E →L[ℝ] ℝ := (∑ i, (2 * C.h i x) • fderiv ℝ (C.h i) x) +
          ∑ j, (2 * max (C.g j x) 0) • fderiv ℝ (C.g j) x
        refine ⟨L, ?_, ?_⟩
        · convert (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hdiffh i x).hasFDerivAt.pow 2).add
            (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hposder (C.g j x)).comp_hasFDerivAt x (hdiffg j x).hasFDerivAt) using 1 <;> first | rfl | simp [L]
        · intro y hy
          dsimp [L]
          simp only [add_apply, sum_apply,
            smul_apply, smul_eq_mul]
          apply add_nonpos
          · apply Finset.sum_nonpos
            intro i _
            rw [(hdiffh i x).hasGradientAt.fderiv_apply]
            by_cases hi : StrictCQ.AGP.IsAffine (C.h i)
            · simp [hx.1 i hi]
            · rw [hy.1.1 i hi, mul_zero]
          · apply Finset.sum_nonpos
            intro j _
            rw [(hdiffg j x).hasGradientAt.fderiv_apply]
            by_cases hj : StrictCQ.AGP.IsAffine (C.g j)
            · simp [max_eq_right (hx.2 j hj)]
            · by_cases hg : 0 ≤ C.g j x
              · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hy.1.2.1 j hj hg)
              · simp [max_eq_right (le_of_not_ge hg)]
      have hfeaslin (z : E) (hz : z ∈ C.feasible) : z ∈ C.linPart :=
        ⟨fun i _ => hz.1 i, fun j _ => hz.2 j⟩
      have hself (x : E) : x ∈ C.nonlinSet x := by
        change (∀ i, _ → inner (𝕜 := ℝ) _ (x-x) = 0) ∧ _
        simp only [sub_self, inner_zero_right, add_zero]
        exact ⟨fun _ _ => trivial, (fun _ _ _ => le_rfl), fun _ _ h => h.le⟩
      have happ (z w : E) (hw : w ∈ StrictCQ.CAKKT.regNormal C.feasible z)
          (ε : ℝ) (hε : 0 < ε) :
          ∃ x v : E, x ∈ C.linPart ∧ dist x z < ε ∧ dist v w < ε ∧
            v ∈ StrictCQ.AGP.normalCone (C.nonlinSet x ∩ C.linPart) x := by
        obtain ⟨R, hR, hnear⟩ := Metric.mem_nhdsWithin_iff.mp (hw.2 (ε / 8) (by positivity))
        let r := R / 2
        have hr : 0 < r := by dsimp [r]; positivity
        have hnear' (y : E) (hy : y ∈ C.feasible) (hyR : dist y z ≤ r) :
            inner (𝕜 := ℝ) w (y - z) ≤ (ε / 8) * ‖y - z‖ :=
          hnear ⟨by change dist y z < R; dsimp [r] at hyR; linarith, hy⟩
        let A : ℝ := 1 + ε / r
        have hA : 0 < A := by dsimp [A]; positivity
        have hA1 : 1 ≤ A := by dsimp [A]; linarith [div_nonneg hε.le hr.le]
        have hAr : ε < A * r := by dsimp [A]; field_simp; nlinarith
        let K : Set E := C.linPart ∩ Metric.closedBall z r
        have hK : IsCompact K := (isCompact_closedBall z r).inter_left hlinclosed
        have hzK : z ∈ K := ⟨hfeaslin z hw.1, Metric.mem_closedBall_self hr.le⟩
        let F : ℕ → E → ℝ := fun k x =>
          A * ‖x - z‖^2 - inner (𝕜 := ℝ) w (x - z) + ((k : ℝ) + 1) * P x
        have hFc (k : ℕ) : Continuous (F k) := by
          dsimp [F]
          fun_prop
        obtain ⟨u, huK, hu⟩ : ∃ u : ℕ → E, (∀ k, u k ∈ K) ∧ ∀ k, IsMinOn (F k) K (u k) := by
          have hh (k : ℕ) := hK.exists_isMinOn ⟨z, hzK⟩ (hFc k).continuousOn
          choose u huK hu using hh
          exact ⟨u, huK, hu⟩
        have hu0 (k : ℕ) : F k (u k) ≤ 0 := by
          have hh := hu k hzK
          simpa [F, (hPzero z).mpr hw.1] using hh
        have hbound (k : ℕ) : P (u k) ≤ (‖w‖ * r) / ((k : ℝ) + 1) := by
          have hnorm : ‖u k - z‖ ≤ r := (Metric.mem_closedBall.mp (huK k).2)
          have hi := real_inner_le_norm w (u k - z)
          have hh := hu0 k
          dsimp [F] at hh
          apply (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr
          nlinarith [mul_le_mul_of_nonneg_left hnorm (norm_nonneg w),
            mul_nonneg hA.le (sq_nonneg ‖u k - z‖)]
        have hPto : Filter.Tendsto (fun k => P (u k)) Filter.atTop (nhds 0) := by
          apply squeeze_zero (fun k => hPnonneg (u k)) hbound
          simpa only [div_eq_mul_inv, one_div, one_mul, mul_zero] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (‖w‖ * r)
        obtain ⟨a, haK, φ, hφ, huto⟩ := hK.tendsto_subseq huK
        have hPa : P a = 0 := tendsto_nhds_unique
          (hPcont.continuousAt.tendsto.comp huto) (hPto.comp hφ.tendsto_atTop)
        have hafeas := (hPzero a).mp hPa
        have hFa : A * ‖a - z‖^2 - inner (𝕜 := ℝ) w (a - z) ≤ 0 := by
          apply le_of_tendsto (show Filter.Tendsto (fun k =>
              A * ‖u (φ k) - z‖^2 - inner (𝕜 := ℝ) w (u (φ k) - z))
              Filter.atTop (nhds (A * ‖a - z‖^2 - inner (𝕜 := ℝ) w (a - z))) from
            (by have hc : Continuous (fun x : E => A * ‖x - z‖^2 - inner (𝕜 := ℝ) w (x - z)) := by fun_prop
                exact hc.continuousAt.tendsto.comp huto))
          exact Filter.Eventually.of_forall fun k => by
            have hh := hu0 (φ k)
            dsimp [F] at hh
            nlinarith [mul_nonneg (by positivity : 0 ≤ (φ k : ℝ) + 1) (hPnonneg (u (φ k)))]
        have hna : A * ‖a - z‖ ≤ ε / 8 := by
          have hh := hnear' a hafeas (Metric.mem_closedBall.mp haK.2)
          have hn := norm_nonneg (a - z)
          by_cases hz : ‖a - z‖ = 0
          · rw [hz, mul_zero]; positivity
          · nlinarith
        have hair : dist a z < r := by
          rw [dist_eq_norm]
          nlinarith
        have haie : 2 * A * dist a z < ε := by
          rw [dist_eq_norm]
          linarith
        have hdistto := huto.dist (tendsto_const_nhds (x := z))
        have hev : ∀ᶠ k in Filter.atTop, dist (u (φ k)) z < r ∧
            2 * A * dist (u (φ k)) z < ε :=
          (hdistto.eventually (gt_mem_nhds hair)).and
            ((tendsto_const_nhds.mul hdistto).eventually (gt_mem_nhds haie))
        obtain ⟨k, hkR, hkε⟩ := hev.exists
        let x := u (φ k)
        let v := w - (2 * A) • (x - z)
        have hxlin : x ∈ C.linPart := (huK (φ k)).1
        have hlocal : IsLocalMinOn (F (φ k)) C.linPart x := by
          rw [IsLocalMinOn]
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
            (Metric.isOpen_ball.mem_nhds hkR)] with y hylin hyball
          exact hu (φ k) ⟨hylin, Metric.ball_subset_closedBall hyball⟩
        obtain ⟨L, hL, hLsign⟩ := hPder x hxlin
        have hd : HasFDerivAt (F (φ k))
            (A • (2 • innerSL ℝ (x - z)) - innerSL ℝ w + ((φ k : ℝ) + 1) • L) x := by
          convert (((hasFDerivAt_id x).sub_const z).norm_sq.const_mul A).sub
            (((innerSL ℝ w).hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const z)) |>.add
            (hL.const_mul ((φ k : ℝ) + 1)) using 1 <;> rfl
        refine ⟨x, v, hxlin, ?_, ?_, ⟨hself x, hxlin⟩, ?_⟩
        · change dist (u (φ k)) z < ε
          have hn : 0 ≤ dist (u (φ k)) z := dist_nonneg
          nlinarith
        · dsimp [v]
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * A), ← dist_eq_norm]
          exact hkε
        · intro y hy
          have hh := hlocal.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt
            (sub_mem_posTangentConeAt_of_segment_subset (hlinconvex.segment_subset hxlin hy.2))
          have hsign := hLsign y hy
          simp only [add_apply, sub_apply,
            smul_apply, smul_eq_mul, two_smul, innerSL_apply_apply] at hh
          dsimp [v]
          rw [inner_sub_left, real_inner_smul_left]
          nlinarith [mul_nonpos_of_nonneg_of_nonpos
            (by positivity : 0 ≤ (φ k : ℝ) + 1) hsign]
      intro w hw
      obtain ⟨z, wseq, hzfeas, hzt, hwt, hwreg⟩ := hw
      have heps (k : ℕ) : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      choose x v hxlin hxnear hvnear hvnormal using
        (fun k => happ (z k) (wseq k) (hwreg k) (1 / ((k : ℝ) + 1)) (heps k))
      have hclose (a b : ℕ → E) (hb : Filter.Tendsto b Filter.atTop (nhds (xs)))
          (hab : ∀ k, dist (a k) (b k) < 1 / ((k : ℝ) + 1)) :
          Filter.Tendsto a Filter.atTop (nhds xs) := by
        have ht : Filter.Tendsto (fun k => a k - b k) Filter.atTop (nhds 0) := by
          apply tendsto_zero_iff_norm_tendsto_zero.mpr
          exact squeeze_zero (fun k => norm_nonneg _) (fun k => by
            rw [← dist_eq_norm]; exact (hab k).le) tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [sub_add_cancel, zero_add] using ht.add hb
      have hxt := hclose x z hzt hxnear
      have hvt : Filter.Tendsto v Filter.atTop (nhds w) := by
        have ht : Filter.Tendsto (fun k => v k - wseq k) Filter.atTop (nhds 0) := by
          apply tendsto_zero_iff_norm_tendsto_zero.mpr
          exact squeeze_zero (fun k => norm_nonneg _) (fun k => by
            rw [← dist_eq_norm]; exact (hvnear k).le) tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [sub_add_cancel, zero_add] using ht.add hwt
      have hn : w ∈ StrictCQ.AGP.normalCone (C.nonlinSet xs ∩ C.linPart) xs := by
        apply hreg
        refine ⟨(fun k => (x k, (0 : E))), v, hxlin, ?_, hvt, ?_⟩
        · exact hxt.prodMk_nhds tendsto_const_nhds
        · simpa only [add_zero] using hvnormal
      intro d hd
      have hrows (j : Fin p) : ∀ᶠ t : ℝ in nhds 0,
          C.g j xs < 0 → C.g j xs + t * inner (𝕜 := ℝ) (gradient (C.g j) xs) d ≤ 0 := by
        by_cases hj : C.g j xs < 0
        · have hc : Continuous (fun t : ℝ => C.g j xs + t * inner (𝕜 := ℝ) (gradient (C.g j) xs) d) := by fun_prop
          have he := (hc.continuousAt (x := 0)).eventually
            (gt_mem_nhds (show C.g j xs + (0 : ℝ) * inner (𝕜 := ℝ) (gradient (C.g j) xs) d < 0 by simpa using hj))
          filter_upwards [he] with t ht
          exact fun _ => ht.le
        · exact Filter.Eventually.of_forall fun _ h => (hj h).elim
      have hall : ∀ᶠ t : ℝ in nhds 0, ∀ j, C.g j xs < 0 →
          C.g j xs + t * inner (𝕜 := ℝ) (gradient (C.g j) xs) d ≤ 0 :=
        Filter.eventually_all.mpr hrows
      obtain ⟨δ, hδ, hδrows⟩ := Metric.mem_nhds_iff.mp hall
      let t := δ / 2
      have ht : 0 < t := by dsimp [t]; positivity
      have htr : ∀ j, C.g j xs < 0 →
          C.g j xs + t * inner (𝕜 := ℝ) (gradient (C.g j) xs) d ≤ 0 := by
        apply hδrows
        change dist t 0 < δ
        rw [Real.dist_eq, sub_zero, abs_of_pos ht]
        dsimp [t]; linarith
      have hy : xs + t • d ∈ C.nonlinSet xs ∩ C.linPart := by
        have heq : xs + t • d - xs = t • d := by abel
        constructor
        · change (∀ i, _ → inner (𝕜 := ℝ) _ (xs + t • d - xs) = 0) ∧ _
          rw [heq]
          simp only [inner_smul_right]
          refine ⟨fun i _ => by rw [hd.1 i, mul_zero], ?_, ?_⟩
          · intro j _ hj
            have hj0 : C.g j xs = 0 := le_antisymm (hxs.2 j) hj
            exact mul_nonpos_of_nonneg_of_nonpos ht.le (hd.2 j hj0)
          · intro j _ hj
            exact htr j hj
        · constructor
          · intro i hi
            have hh := haffgrad (C.h i) hi xs (xs + t • d)
            rw [heq, inner_smul_right, hd.1 i, mul_zero, hxs.1 i, sub_zero] at hh
            exact hh
          · intro j hj
            have hh := haffgrad (C.g j) hj xs (xs + t • d)
            rw [heq, inner_smul_right] at hh
            by_cases hj0 : C.g j xs = 0
            · have hs := mul_nonpos_of_nonneg_of_nonpos ht.le (hd.2 j hj0)
              linarith
            · have hs := htr j (lt_of_le_of_ne (hxs.2 j) hj0)
              linarith
      have hi := hn.2 (xs + t • d) hy
      have heq : xs + t • d - xs = t • d := by abel
      rw [heq, inner_smul_right] at hi
      nlinarith
