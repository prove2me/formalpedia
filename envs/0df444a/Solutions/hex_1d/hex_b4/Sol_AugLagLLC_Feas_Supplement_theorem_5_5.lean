-- Prove2me | solution 1 for AugLagLLC.Feas.Supplement.theorem_5_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:30.499105+00:00
-- url     : https://prove2.me/submissions/eaf89bf0-5419-4d0d-a63c-12eaaa4855cf

import Mathlib
import Definitions.hex_5e.hex_87.Def_AugLagLLC_Penalty_Setting
import Definitions.hex_50.hex_c9.Def_AugLagLLC_Penalty_SecondOrder

open Filter
open scoped Topology

open AugLagLLC

/-- Theorem 5.5 (corrected), HAL hal-01295437v1, p. 14 (PDF 15).
Retains Assumptions 7–13 and adds `0 < τ` and candidate-active-set regularity (R).
The lower-level multipliers may vanish on active inequalities. In (R), the span is
of all equality gradients, active upper-level gradients and the selected lower-level
gradients. Under LICQ, (R) says each candidate KKT matrix at parameter zero is nonsingular.
The paper's unrestricted claim is false; see this supplement's DISPROOF.md. -/
theorem solution
    {n m1 p1 m2 p2 : ℕ} (P : AugLagLLC.Penalty.Problem n m1 p1 m2 p2)
    (hP : P.IsC1)
    {τ γ ρ1 : ℝ} {lamMin lamMax : Fin m1 → ℝ} {muMax : Fin p1 → ℝ} {ε : ℕ → ℝ}
    (hpar : AugLagLLC.Penalty.Problem.IsParams τ γ ρ1 lamMin lamMax muMax ε)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {ρ : ℕ → ℝ}
    {lamBar : ℕ → Fin m1 → ℝ} {muBar : ℕ → Fin p1 → ℝ}
    {v : ℕ → Fin m2 → ℝ} {u : ℕ → Fin p2 → ℝ}
    -- The safeguard Definition of §5.2 and Assumption 7.
    (hrun : P.IsProjRun τ γ ρ1 lamMin lamMax muMax ε x ρ lamBar muBar v u)
    {xs : EuclideanSpace ℝ (Fin n)} (hlim : Tendsto x atTop (𝓝 xs))
    -- Assumptions 8–10.
    (hfeas : xs ∈ P.Omega1 ∩ P.Omega2)
    (hLICQ : AugLagLLC.Penalty.LICQAt (Sum.elim P.h1 P.h2) (Sum.elim P.g1 P.g2) xs)
    (hC2 : P.IsC2At xs)
    -- The multipliers named in Assumptions 11–13 are the KKT multipliers of (2.1).
    (lamS : Fin m1 → ℝ) (muS : Fin p1 → ℝ) (vS : Fin m2 → ℝ) (uS : Fin p2 → ℝ)
    (hKKT : P.IsKKTMult lamS muS vS uS xs)
    -- Assumptions 11–13, including all active gradients in the tangent subspace.
    (hSOSC : P.SOSC lamS muS vS uS xs)
    (hbox : ∀ i, lamMin i < lamS i ∧ lamS i < lamMax i)
    (hmubox : ∀ j, 0 ≤ muS j ∧ muS j < muMax j)
    (hstrict : ∀ i, P.g1 i xs = 0 → 0 < muS i)
    -- Corrections: positive contraction factor, and regularity for every candidate set.
    (hτ : 0 < τ)
    (hR : ∀ S : Set (Fin p2),
      {i | P.g2 i xs = 0 ∧ 0 < uS i} ⊆ S → S ⊆ {i | P.g2 i xs = 0} →
      ∀ z : EuclideanSpace ℝ (Fin n),
        (∀ i, inner ℝ (gradient (P.h1 i) xs) z = 0) →
        (∀ i, inner ℝ (gradient (P.h2 i) xs) z = 0) →
        (∀ i, P.g1 i xs = 0 → inner ℝ (gradient (P.g1 i) xs) z = 0) →
        (∀ i ∈ S, inner ℝ (gradient (P.g2 i) xs) z = 0) →
        AugLagLLC.Penalty.hess (P.lagr lamS muS vS uS) xs z ∈
          Submodule.span ℝ
            (Set.range (fun i : Fin m1 => gradient (P.h1 i) xs) ∪
             Set.range (fun i : Fin m2 => gradient (P.h2 i) xs) ∪
             Set.range (fun i : {i : Fin p1 // P.g1 i xs = 0} => gradient (P.g1 i) xs) ∪
             Set.range (fun i : S => gradient (P.g2 i) xs)) →
        z = 0)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0))
    (hεη : ∀ k, 1 ≤ k → ε k ≤ η k * max ‖P.h1vec (x k)‖ ‖P.sigma x ρ muBar k‖) :
    BddAbove (Set.range ρ) := by
      set_option maxHeartbeats 4000000 in
      focus
      have hG : ∀ (lam : Fin m1 → ℝ) (mu : Fin p1 → ℝ) (r : ℝ) (y : EuclideanSpace ℝ (Fin n)), 0 < r →
          gradient (fun z => P.augLag z lam mu r) y = gradient P.f y
            + ∑ i, (lam i + r * P.h1 i y) • gradient (P.h1 i) y
            + ∑ i, (max 0 (mu i + r * P.g1 i y)) • gradient (P.g1 i) y := by
        intro lam mu r y hr
        obtain ⟨hf, hh, hg, -, -⟩ := hP
        have sq : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (max s 0) ^ 2) (2 * max t 0) t := by
          intro t
          rcases lt_trichotomy t 0 with ht | ht | ht
          · have h1 : (fun s : ℝ => (max s 0) ^ 2) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
              filter_upwards [eventually_lt_nhds ht] with s hs
              simp [max_eq_right hs.le]
            rw [max_eq_right ht.le, mul_zero]
            exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h1
          · subst ht
            rw [hasDerivAt_iff_isLittleO_nhds_zero]
            simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              sub_zero, mul_zero, smul_zero]
            have hO : (fun h : ℝ => (max h 0) ^ 2) =O[𝓝 0] fun h : ℝ => h ^ 2 := by
              refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
              simp only [norm_pow, Real.norm_eq_abs, one_mul]
              apply pow_le_pow_left₀ (abs_nonneg _)
              rcases le_total h 0 with hh | hh
              · rw [max_eq_right hh, abs_zero]; exact abs_nonneg h
              · rw [max_eq_left hh]
            exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))
          · have h1 : (fun s : ℝ => (max s 0) ^ 2) =ᶠ[𝓝 t] fun s => s ^ 2 := by
              filter_upwards [eventually_gt_nhds ht] with s hs
              simp [max_eq_left hs.le]
            rw [max_eq_left ht.le]
            have := (hasDerivAt_pow 2 t)
            simp at this
            exact this.congr_of_eventuallyEq h1
        have dF : HasFDerivAt P.f (fderiv ℝ P.f y) y := (hf.differentiable one_ne_zero y).hasFDerivAt
        have dH : ∀ i, HasFDerivAt (fun z => (P.h1 i z + lam i / r) ^ 2)
            ((2 * (P.h1 i y + lam i / r)) • fderiv ℝ (P.h1 i) y) y := by
          intro i
          have := (((hh i).differentiable one_ne_zero y).hasFDerivAt.add_const (lam i / r)).pow 2
          rw [show (2 * (P.h1 i y + lam i / r)) = (2 • (P.h1 i y + lam i / r) ^ (2 - 1)) by
            simp [nsmul_eq_mul]; ring]
          exact this
        have dG : ∀ i, HasFDerivAt (fun z => (max (P.g1 i z + mu i / r) 0) ^ 2)
            ((2 * max (P.g1 i y + mu i / r) 0) • fderiv ℝ (P.g1 i) y) y := by
          intro i
          exact (sq _).comp_hasFDerivAt y
            (((hg i).differentiable one_ne_zero y).hasFDerivAt.add_const (mu i / r))
        have dAll : HasFDerivAt (fun z => P.augLag z lam mu r)
            (fderiv ℝ P.f y + (r / 2) • ∑ i, (2 * (P.h1 i y + lam i / r)) • fderiv ℝ (P.h1 i) y
              + (r / 2) • ∑ i, (2 * max (P.g1 i y + mu i / r) 0) • fderiv ℝ (P.g1 i) y) y := by
          unfold AugLagLLC.Penalty.Problem.augLag
          exact (dF.add ((HasFDerivAt.fun_sum fun i _ => dH i).const_mul (r / 2))).add
            ((HasFDerivAt.fun_sum fun i _ => dG i).const_mul (r / 2))
        simp only [gradient]
        rw [dAll.fderiv]
        simp only [map_add, map_sum, map_smulₛₗ, starRingEnd_apply, star_trivial]
        have hr0 : r ≠ 0 := hr.ne'
        congr 2
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul]
          congr 1
          field_simp
          ring
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul]
          congr 1
          have e : r * (P.g1 i y + mu i / r) = mu i + r * P.g1 i y := by field_simp; ring
          rw [show r / 2 * (2 * max (P.g1 i y + mu i / r) 0) = r * max (P.g1 i y + mu i / r) 0 by ring,
            mul_max_of_nonneg _ _ hr.le, e, mul_zero, max_comm]
      have hL1 : ∃ C : ℝ, 0 < C ∧ ∀ S : Set (Fin p2), {i | P.g2 i xs = 0 ∧ 0 < uS i} ⊆ S → S ⊆ {i | P.g2 i xs = 0} →
          ∀ (d : EuclideanSpace ℝ (Fin n)) (a : Fin m1 → ℝ) (b : Fin p1 → ℝ) (c : Fin m2 → ℝ)
            (e : Fin p2 → ℝ) (t : ℝ),
            (∀ i, P.g1 i xs ≠ 0 → b i = 0) → (∀ i, i ∉ S → e i = 0) →
            ‖AugLagLLC.Penalty.hess (P.lagr lamS muS vS uS) xs d
              + ∑ i, a i • gradient (P.h1 i) xs + ∑ i, b i • gradient (P.g1 i) xs
              + ∑ i, c i • gradient (P.h2 i) xs + ∑ i, e i • gradient (P.g2 i) xs‖ ≤ t →
            (∀ i, |inner ℝ (gradient (P.h1 i) xs) d| ≤ t) →
            (∀ i, P.g1 i xs = 0 → |inner ℝ (gradient (P.g1 i) xs) d| ≤ t) →
            (∀ i, |inner ℝ (gradient (P.h2 i) xs) d| ≤ t) →
            (∀ i ∈ S, |inner ℝ (gradient (P.g2 i) xs) d| ≤ t) →
            ‖d‖ ≤ C * t ∧ ‖a‖ ≤ C * t ∧ ‖b‖ ≤ C * t ∧ ‖c‖ ≤ C * t ∧ ‖e‖ ≤ C * t := by
        classical
        set H := AugLagLLC.Penalty.hess (P.lagr lamS muS vS uS) xs with hH
        let T : Set (Fin p2) → ((EuclideanSpace ℝ (Fin n) × (Fin m1 → ℝ) × (Fin p1 → ℝ) × (Fin m2 → ℝ) × (Fin p2 → ℝ)) →ₗ[ℝ]
            (EuclideanSpace ℝ (Fin n) × (Fin m1 → ℝ) × (Fin p1 → ℝ) × (Fin m2 → ℝ) × (Fin p2 → ℝ))) := fun S =>
          { toFun := fun w =>
              (H w.1 + ∑ i, w.2.1 i • gradient (P.h1 i) xs + ∑ i, w.2.2.1 i • gradient (P.g1 i) xs
                + ∑ i, w.2.2.2.1 i • gradient (P.h2 i) xs + ∑ i, w.2.2.2.2 i • gradient (P.g2 i) xs,
               fun i => inner ℝ (gradient (P.h1 i) xs) w.1,
               fun i => if P.g1 i xs = 0 then inner ℝ (gradient (P.g1 i) xs) w.1 else w.2.2.1 i,
               fun i => inner ℝ (gradient (P.h2 i) xs) w.1,
               fun i => if i ∈ S then inner ℝ (gradient (P.g2 i) xs) w.1 else w.2.2.2.2 i)
            map_add' := by
              rintro ⟨d1, a1, b1, c1, e1⟩ ⟨d2, a2, b2, c2, e2⟩
              simp only [Prod.mk_add_mk, Prod.mk.injEq]
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
                abel
              · funext i; simp [inner_add_right]
              · funext i; simp only [Pi.add_apply, inner_add_right]
                split_ifs <;> rfl
              · funext i; simp [inner_add_right]
              · funext i; simp only [Pi.add_apply, inner_add_right]
                split_ifs <;> rfl
            map_smul' := by
              rintro r ⟨d1, a1, b1, c1, e1⟩
              simp only [Prod.smul_mk, Prod.mk.injEq, RingHom.id_apply]
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · simp only [Pi.smul_apply, map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_add]
              · funext i; simp [inner_smul_right]
              · funext i; simp only [Pi.smul_apply, inner_smul_right, smul_eq_mul]
                split_ifs <;> rfl
              · funext i; simp [inner_smul_right]
              · funext i; simp only [Pi.smul_apply, inner_smul_right, smul_eq_mul]
                split_ifs <;> rfl }
        have hinj : ∀ S : Set (Fin p2), {i | P.g2 i xs = 0 ∧ 0 < uS i} ⊆ S → S ⊆ {i | P.g2 i xs = 0} →
            Function.Injective (T S) := by
          intro S hS1 hS2
          rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
          rintro ⟨d, a, b, c, e⟩ hw
          simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at hw
          obtain ⟨h0, h1, h2, h3, h4⟩ := hw
          have hd1 : ∀ i, inner ℝ (gradient (P.h1 i) xs) d = 0 := fun i => congrFun h1 i
          have hd3 : ∀ i, inner ℝ (gradient (P.h2 i) xs) d = 0 := fun i => congrFun h3 i
          have hb2 : ∀ i, (if P.g1 i xs = 0 then inner ℝ (gradient (P.g1 i) xs) d else b i) = 0 :=
            fun i => congrFun h2 i
          have he2 : ∀ i, (if i ∈ S then inner ℝ (gradient (P.g2 i) xs) d else e i) = 0 :=
            fun i => congrFun h4 i
          have hb0 : ∀ i, P.g1 i xs ≠ 0 → b i = 0 := fun i hi => by simpa [hi] using hb2 i
          have he0 : ∀ i, i ∉ S → e i = 0 := fun i hi => by simpa [hi] using he2 i
          have hd2 : ∀ i, P.g1 i xs = 0 → inner ℝ (gradient (P.g1 i) xs) d = 0 :=
            fun i hi => by simpa [hi] using hb2 i
          have hd4 : ∀ i ∈ S, inner ℝ (gradient (P.g2 i) xs) d = 0 :=
            fun i hi => by simpa [hi] using he2 i
          set W := Submodule.span ℝ
                  (Set.range (fun i : Fin m1 => gradient (P.h1 i) xs) ∪
                   Set.range (fun i : Fin m2 => gradient (P.h2 i) xs) ∪
                   Set.range (fun i : {i : Fin p1 // P.g1 i xs = 0} => gradient (P.g1 i) xs) ∪
                   Set.range (fun i : S => gradient (P.g2 i) xs)) with hW
          have m1' : ∑ i, a i • gradient (P.h1 i) xs ∈ W := by
            refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
            exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
          have m3' : ∑ i, c i • gradient (P.h2 i) xs ∈ W := by
            refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
            exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
          have m2' : ∑ i, b i • gradient (P.g1 i) xs ∈ W := by
            refine Submodule.sum_mem _ fun i _ => ?_
            by_cases hi : P.g1 i xs = 0
            · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inr ⟨⟨i, hi⟩, rfl⟩)))
            · rw [hb0 i hi, zero_smul]; exact W.zero_mem
          have m4' : ∑ i, e i • gradient (P.g2 i) xs ∈ W := by
            refine Submodule.sum_mem _ fun i _ => ?_
            by_cases hi : i ∈ S
            · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨⟨i, hi⟩, rfl⟩))
            · rw [he0 i hi, zero_smul]; exact W.zero_mem
          have hHd : H d ∈ W := by
            have : H d = -(∑ i, a i • gradient (P.h1 i) xs + ∑ i, b i • gradient (P.g1 i) xs
                + ∑ i, c i • gradient (P.h2 i) xs + ∑ i, e i • gradient (P.g2 i) xs) := by
              rw [eq_neg_iff_add_eq_zero, ← h0]; abel
            rw [this]
            exact W.neg_mem (W.add_mem (W.add_mem (W.add_mem m1' m2') m3') m4')
          have hd : d = 0 := hR S hS1 hS2 d hd1 hd3 hd2 hd4 hHd
          subst hd
          rw [map_zero, zero_add] at h0
          have hL := hLICQ
          unfold AugLagLLC.Penalty.LICQAt at hL
          rw [Fintype.linearIndependent_iff] at hL
          have key := hL (Sum.elim (Sum.elim a c) (fun j => Sum.elim b e j.1)) (by
            rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
            simp only [Sum.elim_inl, Sum.elim_inr]
            have hsub : ∑ j : {j : Fin p1 ⊕ Fin p2 // Sum.elim P.g1 P.g2 j xs = 0},
                Sum.elim b e j.1 • gradient (Sum.elim P.g1 P.g2 j.1) xs
                = ∑ i, b i • gradient (P.g1 i) xs + ∑ i, e i • gradient (P.g2 i) xs := by
              rw [← Finset.sum_subtype (Finset.univ.filter (fun j => Sum.elim P.g1 P.g2 j xs = 0))
                (fun j => by simp) (fun j => Sum.elim b e j • gradient (Sum.elim P.g1 P.g2 j) xs)]
              rw [Finset.sum_filter_of_ne, Fintype.sum_sum_type]
              · simp only [Sum.elim_inl, Sum.elim_inr]
              · rintro (j | j) _ hne
                · by_contra hj
                  exact hne (by simp [hb0 j hj])
                · by_contra hj
                  have hjS : j ∉ S := fun h => hj (hS2 h)
                  exact hne (by simp [he0 j hjS])
            rw [hsub, ← h0]; abel)
          have ha : a = 0 := funext fun i => key (Sum.inl (Sum.inl i))
          have hc : c = 0 := funext fun i => key (Sum.inl (Sum.inr i))
          have hb : b = 0 := funext fun i => by
            by_cases hi : P.g1 i xs = 0
            · exact key (Sum.inr ⟨Sum.inl i, hi⟩)
            · exact hb0 i hi
          have he : e = 0 := funext fun i => by
            by_cases hi : i ∈ S
            · exact key (Sum.inr ⟨Sum.inr i, hS2 hi⟩)
            · exact he0 i hi
          subst ha hb hc he
          rfl
        have hK : ∀ S : Set (Fin p2), ∃ K : ℝ, 0 ≤ K ∧
            ({i | P.g2 i xs = 0 ∧ 0 < uS i} ⊆ S → S ⊆ {i | P.g2 i xs = 0} →
              ∀ w, ‖w‖ ≤ K * ‖T S w‖) := by
          intro S
          by_cases hc : {i | P.g2 i xs = 0 ∧ 0 < uS i} ⊆ S ∧ S ⊆ {i | P.g2 i xs = 0}
          · let L := (LinearEquiv.ofInjectiveEndo (T S) (hinj S hc.1 hc.2)).toContinuousLinearEquiv
            refine ⟨‖L.symm.toContinuousLinearMap‖, norm_nonneg _, fun _ _ w => ?_⟩
            have h1 : L w = T S w := rfl
            calc ‖w‖ = ‖L.symm.toContinuousLinearMap (L w)‖ := by simp
              _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L w‖ := ContinuousLinearMap.le_opNorm _ _
              _ = _ := by rw [h1]
          · exact ⟨0, le_refl _, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
        choose K hK0 hK using hK
        have hsum0 : 0 ≤ ∑ S, K S := Finset.sum_nonneg fun S _ => hK0 S
        refine ⟨1 + ∑ S, K S, by linarith, ?_⟩
        intro S hS1 hS2 d a b c e t hb he hr h1 h2 h3 h4
        have ht : 0 ≤ t := (norm_nonneg _).trans hr
        have hKC : K S ≤ 1 + ∑ S, K S := by
          have := Finset.single_le_sum (fun S _ => hK0 S) (Finset.mem_univ S); linarith
        have hT : ‖T S (d, a, b, c, e)‖ ≤ t := by
          simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
          refine norm_prod_le_iff.2 ⟨hr, norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_,
            norm_prod_le_iff.2 ⟨?_, ?_⟩⟩⟩⟩
          · refine (pi_norm_le_iff_of_nonneg ht).2 fun i => ?_
            rw [Real.norm_eq_abs]; exact h1 i
          · refine (pi_norm_le_iff_of_nonneg ht).2 fun i => ?_
            rw [Real.norm_eq_abs]; dsimp only; split_ifs with hi
            · exact h2 i hi
            · rw [hb i hi, abs_zero]; exact ht
          · refine (pi_norm_le_iff_of_nonneg ht).2 fun i => ?_
            rw [Real.norm_eq_abs]; exact h3 i
          · refine (pi_norm_le_iff_of_nonneg ht).2 fun i => ?_
            rw [Real.norm_eq_abs]; dsimp only; split_ifs with hi
            · exact h4 i hi
            · rw [he i hi, abs_zero]; exact ht
        have hw : ‖(d, a, b, c, e)‖ ≤ (1 + ∑ S, K S) * t :=
          (hK S hS1 hS2 _).trans ((mul_le_mul_of_nonneg_left hT (hK0 S)).trans
            (mul_le_mul_of_nonneg_right hKC ht))
        refine ⟨(norm_fst_le _).trans hw, ((norm_fst_le _).trans (norm_snd_le _)).trans hw,
          (((norm_fst_le _).trans (norm_snd_le _)).trans (norm_snd_le _)).trans hw,
          ((((norm_fst_le _).trans (norm_snd_le _)).trans (norm_snd_le _)).trans (norm_snd_le _)).trans hw,
          ((((norm_snd_le _).trans (norm_snd_le _)).trans (norm_snd_le _)).trans (norm_snd_le _)).trans hw⟩
      suffices hL : ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y : EuclideanSpace ℝ (Fin n), dist y xs < δ →
          ∀ S : Set (Fin p2), {i | P.g2 i xs = 0 ∧ 0 < uS i} ⊆ S → S ⊆ {i | P.g2 i xs = 0} →
          ∀ (lam : Fin m1 → ℝ) (mu : Fin p1 → ℝ) (v : Fin m2 → ℝ) (u : Fin p2 → ℝ) (r : ℝ),
            (∀ i, P.g1 i xs ≠ 0 → mu i = 0) → (∀ i, i ∉ S → u i = 0) →
            ‖gradient P.f y + ∑ i, lam i • gradient (P.h1 i) y + ∑ i, mu i • gradient (P.g1 i) y
              + ∑ i, v i • gradient (P.h2 i) y + ∑ i, u i • gradient (P.g2 i) y‖ ≤ r →
            (∀ i, |P.h1 i y| ≤ r) → (∀ i, P.g1 i xs = 0 → |P.g1 i y| ≤ r) →
            (∀ i, |P.h2 i y| ≤ r) → (∀ i ∈ S, |P.g2 i y| ≤ r) →
            (∀ i, |lam i - lamS i| ≤ C * r) ∧ (∀ i, |mu i - muS i| ≤ C * r) ∧
              (∀ i, |u i - uS i| ≤ C * r) by
        obtain ⟨hrun0, hproj⟩ := hrun
        obtain ⟨hρ1, hlb1, hmb1, hstep⟩ := hrun0
        obtain ⟨hτ0, hτ1, hγ, hρ1pos, hlamle, hmuMax0, hε0, hεlim⟩ := hpar
        obtain ⟨hfC, hh1C, hg1C, hh2C, hg2C⟩ := hP
        obtain ⟨hfe1, hfe2⟩ := hfeas
        obtain ⟨C, hC, δ, hδ, hLb⟩ := hL
        clear hL1 hR hSOSC hLICQ hC2 hKKT
        have hρpos : ∀ k, 1 ≤ k → 0 < ρ k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => rw [hρ1]; exact hρ1pos
          | succ k hk ih =>
            rw [(hstep k hk).2.2.2]
            split_ifs
            · exact ih
            · exact mul_pos (by linarith) ih
        have hρmono : ∀ k, 1 ≤ k → ρ k ≤ ρ (k+1) := by
          intro k hk
          rw [(hstep k hk).2.2.2]
          split_ifs
          · exact le_rfl
          · exact le_mul_of_one_le_left (hρpos k hk).le hγ.le
        have hmbAll : ∀ k, 1 ≤ k → ∀ i, 0 ≤ muBar k i ∧ muBar k i ≤ muMax i := by
          intro k hk
          rcases Nat.eq_or_lt_of_le hk with h | h
          · subst h; exact hmb1
          · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            exact (hstep j (by omega)).2.2.1
        by_contra hunb
        have hρtop : Tendsto ρ atTop atTop := by
          rw [tendsto_atTop_atTop]
          intro B
          obtain ⟨k0, hk0⟩ : ∃ k, max B (ρ 0) < ρ k := by
            by_contra h
            push_neg at h
            exact hunb ⟨max B (ρ 0), by rintro _ ⟨k, rfl⟩; exact h k⟩
          have hk0' : 1 ≤ k0 := by
            rcases Nat.eq_zero_or_pos k0 with h | h
            · subst h; exact absurd hk0 (not_lt.2 (le_max_right _ _))
            · exact h
          refine ⟨k0, fun j hj => ?_⟩
          have : ρ k0 ≤ ρ j := by
            induction j, hj using Nat.le_induction with
            | base => exact le_rfl
            | succ j hj ih => exact ih.trans (hρmono j (by omega))
          linarith [le_max_left B (ρ 0)]
        have hcont : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ →
            Tendsto (fun k => φ (x k)) atTop (𝓝 (φ xs)) :=
          fun φ hφ => (hφ.continuous.tendsto xs).comp hlim
        have hres : ∀ k, 1 ≤ k → ‖gradient P.f (x k)
            + ∑ i, P.lamNext x ρ lamBar k i • gradient (P.h1 i) (x k)
            + ∑ i, P.muNext x ρ muBar k i • gradient (P.g1 i) (x k)
            + ∑ i, v k i • gradient (P.h2 i) (x k) + ∑ i, u k i • gradient (P.g2 i) (x k)‖ ≤ ε k := by
          intro k hk
          obtain ⟨⟨ε1, ε2, ε3, -, hε1, -, -, -, -, hg, -⟩, -⟩ := hstep k hk
          rw [hG _ _ _ _ (hρpos k hk)] at hg
          exact hg.trans hε1
        have hu0 : ∀ k, 1 ≤ k → ∀ i, P.g2 i (x k) < -ε k → u k i = 0 := by
          intro k hk i hi
          obtain ⟨⟨ε1, ε2, ε3, -, -, h0ε2, hε2, -, -, -, -, hc, -⟩, -⟩ := hstep k hk
          exact hc i (by linarith)
        have hg2le : ∀ k, 1 ≤ k → ∀ i, P.g2 i (x k) ≤ ε k := by
          intro k hk i
          obtain ⟨⟨ε1, ε2, ε3, -, -, h0ε2, hε2, -, -, -, hu, -, -⟩, -⟩ := hstep k hk
          exact (hu i).2.trans hε2
        have hupos : ∀ k, 1 ≤ k → ∀ i, 0 < u k i → -ε k ≤ P.g2 i (x k) := by
          intro k hk i hi
          by_contra h
          push_neg at h
          rw [hu0 k hk i h] at hi
          exact lt_irrefl _ hi
        have hh2le : ∀ k, 1 ≤ k → ∀ i, |P.h2 i (x k)| ≤ ε k := by
          intro k hk i
          obtain ⟨⟨ε1, ε2, ε3, -, -, -, -, -, hε3, -, -, -, hh⟩, -⟩ := hstep k hk
          have := norm_le_pi_norm (P.h2vec (x k)) i
          rw [Real.norm_eq_abs] at this
          exact this.trans (hh.trans hε3)
        have hev_g1in : ∀ᶠ k in atTop, ∀ i, P.g1 i xs ≠ 0 →
            P.g1 i (x k) < 0 ∧ P.muNext x ρ muBar k i = 0 := by
          rw [eventually_all]
          intro i
          by_cases hi : P.g1 i xs = 0
          · exact Eventually.of_forall (fun k h => absurd hi h)
          have hneg : P.g1 i xs < 0 := lt_of_le_of_ne (hfe1.2 i) hi
          have h1 : ∀ᶠ k in atTop, P.g1 i (x k) < P.g1 i xs / 2 :=
            (hcont _ (hg1C i)).eventually (gt_mem_nhds (by linarith))
          have h2 : ∀ᶠ k in atTop, (muMax i + 1) / (-(P.g1 i xs) / 2) ≤ ρ k :=
            hρtop.eventually_ge_atTop _
          filter_upwards [h1, h2, eventually_ge_atTop 1] with k hk1 hk2 hk3 _
          refine ⟨by linarith, ?_⟩
          have hmb := (hmbAll k hk3 i).2
          have hc : 0 < -(P.g1 i xs) / 2 := by linarith
          rw [div_le_iff₀ hc] at hk2
          have hm := mul_lt_mul_of_pos_left hk1 (hρpos k hk3)
          simp only [AugLagLLC.Penalty.Problem.muNext]
          apply max_eq_left
          linarith
        have hev_g2in : ∀ᶠ k in atTop, ∀ i, P.g2 i xs ≠ 0 → P.g2 i (x k) < -ε k := by
          rw [eventually_all]
          intro i
          by_cases hi : P.g2 i xs = 0
          · exact Eventually.of_forall (fun k h => absurd hi h)
          have hneg : P.g2 i xs < 0 := lt_of_le_of_ne (hfe2.2 i) hi
          have := ((hcont _ (hg2C i)).add hεlim)
          rw [add_zero] at this
          filter_upwards [this.eventually (gt_mem_nhds hneg)] with k hk _
          linarith
        obtain ⟨r1, hr1def⟩ : ∃ r1 : ℕ → ℝ, r1 = fun k => ε k + ∑ i, |P.h1 i (x k)|
            + ∑ i, |P.g1 i (x k) - P.g1 i xs| + ∑ i, |P.h2 i (x k)|
            + ∑ i, |P.g2 i (x k) - P.g2 i xs| := ⟨_, rfl⟩
        have hr1 : Tendsto r1 atTop (𝓝 0) := by
          have e1 : Tendsto (fun k => ∑ i, |P.h1 i (x k)|) atTop (𝓝 0) := by
            have := tendsto_finset_sum (Finset.univ : Finset (Fin m1))
              (fun i _ => ((hcont _ (hh1C i)).abs))
            simp only [hfe1.1, abs_zero, Finset.sum_const_zero] at this
            exact this
          have e2 : Tendsto (fun k => ∑ i, |P.g1 i (x k) - P.g1 i xs|) atTop (𝓝 0) := by
            have := tendsto_finset_sum (Finset.univ : Finset (Fin p1))
              (fun i _ => (((hcont _ (hg1C i)).sub_const (P.g1 i xs)).abs))
            simp only [sub_self, abs_zero, Finset.sum_const_zero] at this
            exact this
          have e3 : Tendsto (fun k => ∑ i, |P.h2 i (x k)|) atTop (𝓝 0) := by
            have := tendsto_finset_sum (Finset.univ : Finset (Fin m2))
              (fun i _ => ((hcont _ (hh2C i)).abs))
            simp only [hfe2.1, abs_zero, Finset.sum_const_zero] at this
            exact this
          have e4 : Tendsto (fun k => ∑ i, |P.g2 i (x k) - P.g2 i xs|) atTop (𝓝 0) := by
            have := tendsto_finset_sum (Finset.univ : Finset (Fin p2))
              (fun i _ => (((hcont _ (hg2C i)).sub_const (P.g2 i xs)).abs))
            simp only [sub_self, abs_zero, Finset.sum_const_zero] at this
            exact this
          rw [hr1def]
          have := (((hεlim.add e1).add e2).add e3).add e4
          simp only [add_zero] at this
          exact this
        have hpass1 : ∀ᶠ k in atTop, (∀ i, |P.lamNext x ρ lamBar k i - lamS i| ≤ C * r1 k) ∧
            (∀ i, |P.muNext x ρ muBar k i - muS i| ≤ C * r1 k) ∧
            (∀ i, |u k i - uS i| ≤ C * r1 k) := by
          filter_upwards [hlim.eventually (Metric.ball_mem_nhds xs hδ), hev_g1in, hev_g2in,
            eventually_ge_atTop 1] with k hk1 hk2 hk3 hk4
          have hS1 : {i | P.g2 i xs = 0 ∧ 0 < uS i} ⊆
              {i | -ε k ≤ P.g2 i (x k)} ∪ {i | P.g2 i xs = 0 ∧ 0 < uS i} := Set.subset_union_right
          have hS2 : {i | -ε k ≤ P.g2 i (x k)} ∪ {i | P.g2 i xs = 0 ∧ 0 < uS i} ⊆
              {i | P.g2 i xs = 0} := by
            rintro i (hi | hi)
            · by_contra h
              exact absurd (show -ε k ≤ P.g2 i (x k) from hi) (not_le.2 (hk3 i h))
            · exact hi.1
          have hA1 : 0 ≤ ∑ i, |P.h1 i (x k)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          have hA2 : 0 ≤ ∑ i, |P.g1 i (x k) - P.g1 i xs| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          have hA3 : 0 ≤ ∑ i, |P.h2 i (x k)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          have hA4 : 0 ≤ ∑ i, |P.g2 i (x k) - P.g2 i xs| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          have hrk : r1 k = ε k + ∑ i, |P.h1 i (x k)|
            + ∑ i, |P.g1 i (x k) - P.g1 i xs| + ∑ i, |P.h2 i (x k)|
            + ∑ i, |P.g2 i (x k) - P.g2 i xs| := by rw [hr1def]
          have hεk := hε0 k
          refine hLb (x k) hk1 _ hS1 hS2 _ _ (v k) (u k) (r1 k) (fun i hi => (hk2 i hi).2) ?_ ?_ ?_ ?_ ?_ ?_
          · intro i hi
            apply hu0 k hk4 i
            simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at hi
            exact not_le.1 hi.1
          · rw [hrk]; linarith [hres k hk4]
          · intro i
            have := Finset.single_le_sum (f := fun j => |P.h1 j (x k)|) (fun j _ => abs_nonneg _)
              (Finset.mem_univ i)
            rw [hrk]; linarith
          · intro i hi
            have := Finset.single_le_sum (f := fun j => |P.g1 j (x k) - P.g1 j xs|)
              (fun j _ => abs_nonneg _) (Finset.mem_univ i)
            have e : |P.g1 i (x k)| = |P.g1 i (x k) - P.g1 i xs| := by rw [hi, sub_zero]
            rw [hrk]; linarith
          · intro i
            have := Finset.single_le_sum (f := fun j => |P.h2 j (x k)|) (fun j _ => abs_nonneg _)
              (Finset.mem_univ i)
            rw [hrk]; linarith
          · intro i hi
            have := Finset.single_le_sum (f := fun j => |P.g2 j (x k) - P.g2 j xs|)
              (fun j _ => abs_nonneg _) (Finset.mem_univ i)
            have e : |P.g2 i (x k)| = |P.g2 i (x k) - P.g2 i xs| := by
              rw [show P.g2 i xs = 0 from hS2 hi, sub_zero]
            rw [hrk]; linarith
        have hCr1 : Tendsto (fun k => C * r1 k) atTop (𝓝 0) := by
          have := hr1.const_mul C
          rw [mul_zero] at this
          exact this
        have hlamT : ∀ i, Tendsto (fun k => P.lamNext x ρ lamBar k i) atTop (𝓝 (lamS i)) := by
          intro i
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hCr1
          filter_upwards [hpass1] with k hk
          rw [Real.norm_eq_abs]; exact hk.1 i
        have hmuT : ∀ i, Tendsto (fun k => P.muNext x ρ muBar k i) atTop (𝓝 (muS i)) := by
          intro i
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hCr1
          filter_upwards [hpass1] with k hk
          rw [Real.norm_eq_abs]; exact hk.2.1 i
        have huT : ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (uS i)) := by
          intro i
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hCr1
          filter_upwards [hpass1] with k hk
          rw [Real.norm_eq_abs]; exact hk.2.2 i
        have hc1 : ∀ᶠ k in atTop, ∀ i, lamBar (k+1) i = P.lamNext x ρ lamBar k i := by
          refine eventually_all.2 (fun i => ?_)
          filter_upwards [(hlamT i).eventually (Ioo_mem_nhds (hbox i).1 (hbox i).2),
            eventually_ge_atTop 1] with k hk hk1
          rw [(hproj k hk1).1 i, min_eq_right hk.2.le, max_eq_right hk.1.le]
        have hc2 : ∀ᶠ k in atTop, ∀ i, muBar (k+1) i = P.muNext x ρ muBar k i := by
          refine eventually_all.2 (fun i => ?_)
          filter_upwards [(hmuT i).eventually (gt_mem_nhds (hmubox i).2),
            eventually_ge_atTop 1] with k hk hk1
          rw [(hproj k hk1).2 i, min_eq_right hk.le, max_eq_right (show (0:ℝ) ≤ P.muNext x ρ muBar k i from le_max_left _ _)]
        have hc3 : ∀ᶠ k in atTop, ∀ i, P.g1 i xs = 0 → 0 < P.muNext x ρ muBar k i := by
          refine eventually_all.2 (fun i => ?_)
          by_cases hi : P.g1 i xs = 0
          · filter_upwards [(hmuT i).eventually (lt_mem_nhds (hstrict i hi))] with k hk _
            exact hk
          · exact Eventually.of_forall (fun k h => absurd h hi)
        have hc4 : ∀ᶠ k in atTop, ∀ i, i ∈ {i | P.g2 i xs = 0 ∧ 0 < uS i} → 0 < u k i := by
          refine eventually_all.2 (fun i => ?_)
          by_cases hi : P.g2 i xs = 0 ∧ 0 < uS i
          · filter_upwards [(huT i).eventually (lt_mem_nhds hi.2)] with k hk _
            exact hk
          · exact Eventually.of_forall (fun k h => absurd h hi)
        obtain ⟨M, hMdef⟩ : ∃ M : ℕ → ℝ,
            M = fun k => max ‖P.h1vec (x k)‖ ‖P.sigma x ρ muBar k‖ := ⟨_, rfl⟩
        have hMk : ∀ k, M k = max ‖P.h1vec (x k)‖ ‖P.sigma x ρ muBar k‖ := fun k => by rw [hMdef]
        have hM0 : ∀ k, 0 ≤ M k := fun k => by rw [hMk]; exact le_max_of_le_left (norm_nonneg _)
        have hh1M : ∀ k i, |P.h1 i (x k)| ≤ M k := by
          intro k i
          have := norm_le_pi_norm (P.h1vec (x k)) i
          rw [Real.norm_eq_abs] at this
          exact this.trans (by rw [hMk]; exact le_max_left _ _)
        have hσM : ∀ k i, |P.sigma x ρ muBar k i| ≤ M k := by
          intro k i
          have := norm_le_pi_norm (P.sigma x ρ muBar k) i
          rw [Real.norm_eq_abs] at this
          exact this.trans (by rw [hMk]; exact le_max_right _ _)
        have hsig : ∀ k, 1 ≤ k → ∀ i, 0 < P.muNext x ρ muBar k i →
            P.sigma x ρ muBar k i = P.g1 i (x k) ∧
              P.muNext x ρ muBar k i = muBar k i + ρ k * P.g1 i (x k) := by
          intro k hk i hpos
          have h' : 0 < muBar k i + ρ k * P.g1 i (x k) := by
            simp only [AugLagLLC.Penalty.Problem.muNext] at hpos
            by_contra h
            push_neg at h
            rw [max_eq_left h] at hpos
            exact lt_irrefl _ hpos
          refine ⟨?_, ?_⟩
          · simp only [AugLagLLC.Penalty.Problem.sigma, if_neg (by omega : k ≠ 0)]
            apply max_eq_left
            rw [div_le_iff₀ (hρpos k hk)]
            linarith
          · simp only [AugLagLLC.Penalty.Problem.muNext]
            exact max_eq_right h'.le
        have hpass2 : ∀ᶠ k in atTop, (∀ i, |P.lamNext x ρ lamBar k i - lamS i| ≤ C * (ε k + M k)) ∧
            (∀ i, |P.muNext x ρ muBar k i - muS i| ≤ C * (ε k + M k)) := by
          filter_upwards [hlim.eventually (Metric.ball_mem_nhds xs hδ), hev_g1in, hev_g2in,
            eventually_ge_atTop 1, hc3, hc4] with k hk1 hk2 hk3 hk4 hk5 hk6
          have hS1 : {i | P.g2 i xs = 0 ∧ 0 < uS i} ⊆ {i | -ε k ≤ P.g2 i (x k)} :=
            fun i hi => hupos k hk4 i (hk6 i hi)
          have hS2 : {i | -ε k ≤ P.g2 i (x k)} ⊆ {i | P.g2 i xs = 0} := by
            intro i hi
            by_contra h
            exact absurd (show -ε k ≤ P.g2 i (x k) from hi) (not_le.2 (hk3 i h))
          have hεk := hε0 k
          have hMk0 := hM0 k
          have h := hLb (x k) hk1 _ hS1 hS2 _ _ (v k) (u k) (ε k + M k) (fun i hi => (hk2 i hi).2)
            (fun i hi => hu0 k hk4 i (not_le.1 hi)) (by linarith [hres k hk4])
            (fun i => by linarith [hh1M k i])
            (fun i hi => by
              rw [← (hsig k hk4 i (hk5 i hi)).1]; linarith [hσM k i])
            (fun i => by linarith [hh2le k hk4 i])
            (fun i hi => by
              have h1 := hg2le k hk4 i
              have h2 : -ε k ≤ P.g2 i (x k) := hi
              rw [abs_le]; constructor <;> linarith)
          exact ⟨h.1, h.2.1⟩
        have hfin : ∀ᶠ k in atTop, M k ≤ τ * M (k - 1) := by
          have hQ1 := (tendsto_sub_atTop_nat 1).eventually hpass2
          have hc1' := (tendsto_sub_atTop_nat 1).eventually hc1
          have hc2' := (tendsto_sub_atTop_nat 1).eventually hc2
          have hg1' := (tendsto_sub_atTop_nat 1).eventually hev_g1in
          have hη1 : ∀ᶠ k in atTop, η k ≤ 1 := (hη.eventually (gt_mem_nhds one_pos)).mono
            (fun k hk => hk.le)
          have hη1' := (tendsto_sub_atTop_nat 1).eventually hη1
          have hρbig : ∀ᶠ k in atTop, 2 * C + 2 * C / τ ≤ ρ k := hρtop.eventually_ge_atTop _
          filter_upwards [hpass2, hQ1, hc1', hc2', hev_g1in, hg1', hc3, hη1, hη1', hρbig,
            eventually_ge_atTop 2] with k hq hq' hl hm hgi hgi' hc3k hηk hηk' hρk hk2
          have hk1 : 1 ≤ k := by omega
          have hkk : k - 1 + 1 = k := Nat.sub_add_cancel hk1
          rw [hkk] at hl hm
          have hρp := hρpos k hk1
          set B := C * (ε k + M k) + C * (ε (k - 1) + M (k - 1)) with hB
          have hB0 : 0 ≤ B := by
            exact add_nonneg (mul_nonneg hC.le (add_nonneg (hε0 k) (hM0 k)))
              (mul_nonneg hC.le (add_nonneg (hε0 (k-1)) (hM0 (k-1))))
          have hh1B : ∀ i, |P.h1 i (x k)| ≤ B / ρ k := by
            intro i
            rw [le_div_iff₀ hρp]
            have e : |P.h1 i (x k)| * ρ k =
                |(P.lamNext x ρ lamBar k i - lamS i) - (P.lamNext x ρ lamBar (k-1) i - lamS i)| := by
              rw [← hl i]
              simp only [AugLagLLC.Penalty.Problem.lamNext]
              rw [show lamBar k i + ρ k * P.h1 i (x k) - lamS i - (lamBar k i - lamS i)
                = P.h1 i (x k) * ρ k by ring, abs_mul, abs_of_pos hρp]
            rw [e]
            exact (abs_sub _ _).trans (add_le_add (hq.1 i) (hq'.1 i))
          have hσB : ∀ i, |P.sigma x ρ muBar k i| ≤ B / ρ k := by
            intro i
            by_cases hi : P.g1 i xs = 0
            · rw [le_div_iff₀ hρp]
              obtain ⟨hs1, hs2⟩ := hsig k hk1 i (hc3k i hi)
              have e : |P.sigma x ρ muBar k i| * ρ k =
                  |(P.muNext x ρ muBar k i - muS i) - (P.muNext x ρ muBar (k-1) i - muS i)| := by
                rw [← hm i, hs1, hs2]
                rw [show muBar k i + ρ k * P.g1 i (x k) - muS i - (muBar k i - muS i)
                  = P.g1 i (x k) * ρ k by ring, abs_mul, abs_of_pos hρp]
              rw [e]
              exact (abs_sub _ _).trans (add_le_add (hq.2 i) (hq'.2 i))
            · have h0 : muBar k i = 0 := by rw [hm i]; exact (hgi' i hi).2
              have : P.sigma x ρ muBar k i = 0 := by
                simp only [AugLagLLC.Penalty.Problem.sigma, if_neg (by omega : k ≠ 0), h0, neg_zero,
                  zero_div]
                exact max_eq_right (hgi i hi).1.le
              rw [this, abs_zero]
              exact div_nonneg hB0 hρp.le
          have hMB : M k ≤ B / ρ k := by
            rw [hMk]
            apply max_le
            · exact (pi_norm_le_iff_of_nonneg (div_nonneg hB0 hρp.le)).2
                (fun i => by rw [Real.norm_eq_abs]; exact hh1B i)
            · exact (pi_norm_le_iff_of_nonneg (div_nonneg hB0 hρp.le)).2
                (fun i => by rw [Real.norm_eq_abs]; exact hσB i)
          have hρM : ρ k * M k ≤ B := by
            rw [le_div_iff₀ hρp] at hMB; linarith
          have hεM : ε k ≤ M k := by
            have := hεη k hk1
            rw [← hMk] at this
            exact this.trans (mul_le_of_le_one_left (hM0 k) hηk)
          have hεM' : ε (k-1) ≤ M (k-1) := by
            have := hεη (k-1) (by omega)
            rw [← hMk] at this
            exact this.trans (mul_le_of_le_one_left (hM0 (k-1)) hηk')
          have h1 : ρ k * M k ≤ 2 * C * M k + 2 * C * M (k - 1) := by
            have := mul_le_mul_of_nonneg_left hεM hC.le
            have := mul_le_mul_of_nonneg_left hεM' hC.le
            linarith
          have h2 : (2 * C + 2 * C / τ) * M k ≤ ρ k * M k := mul_le_mul_of_nonneg_right hρk (hM0 k)
          have h3 : 2 * C / τ * M k ≤ 2 * C * M (k - 1) := by linarith
          have h4 : 2 * C * M k ≤ τ * (2 * C * M (k - 1)) := by
            have := mul_le_mul_of_nonneg_left h3 hτ.le
            rw [← mul_assoc, mul_div_cancel₀ (2 * C) hτ.ne'] at this
            exact this
          have h5 : (2 * C) * M k ≤ (2 * C) * (τ * M (k - 1)) := by linarith
          exact le_of_mul_le_mul_left h5 (mul_pos two_pos hC)
        obtain ⟨K, hK⟩ := eventually_atTop.1 (hfin.and (eventually_ge_atTop 1))
        have hconst : ∀ k, K ≤ k → ρ k = ρ K := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => rfl
          | succ k hk ih =>
            have hc := (hK k hk).1
            rw [hMk, hMk] at hc
            rw [(hstep k (hK k hk).2).2.2.2, if_pos hc, ih]
        obtain ⟨k, hk⟩ := eventually_atTop.1 (hρtop.eventually_gt_atTop (ρ K))
        have := hk (max k K) (le_max_left _ _)
        rw [hconst _ (le_max_right _ _)] at this
        exact lt_irrefl _ this

      have gradDiffAt_of_C2 : ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ}
          {x : EuclideanSpace ℝ (Fin n)}, ContDiffAt ℝ 2 φ x →
          DifferentiableAt ℝ (gradient φ) x := by
        intro φ x h
        have h1 : ContDiffAt ℝ 1 (fderiv ℝ φ) x := h.fderiv_right (by norm_num)
        have h2 : DifferentiableAt ℝ (fderiv ℝ φ) x := h1.differentiableAt (by norm_num)
        have : gradient φ = fun y => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ y) := rfl
        rw [this]
        exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.differentiableAt).comp x h2
      have gradient_lagr_eq : ∀ (lam : Fin m1 → ℝ) (mu : Fin p1 → ℝ) (v : Fin m2 → ℝ) (u : Fin p2 → ℝ)
          (y : EuclideanSpace ℝ (Fin n)),
          gradient (P.lagr lam mu v u) y = gradient P.f y + ∑ i, lam i • gradient (P.h1 i) y
            + ∑ i, mu i • gradient (P.g1 i) y + ∑ i, v i • gradient (P.h2 i) y
            + ∑ i, u i • gradient (P.g2 i) y := by
        intro lam mu v u y
        obtain ⟨hf, hh1, hg1, hh2, hg2⟩ := hP
        have D : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ →
            HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ y)) y := fun φ hφ =>
          ((hφ.differentiable (by norm_num)) y).hasGradientAt.hasFDerivAt
        have key := ((((D _ hf).add (HasFDerivAt.sum (u := Finset.univ) fun i _ => (D _ (hh1 i)).const_mul (lam i))).add
          (HasFDerivAt.sum (u := Finset.univ) fun i _ => (D _ (hg1 i)).const_mul (mu i))).add
          (HasFDerivAt.sum (u := Finset.univ) fun i _ => (D _ (hh2 i)).const_mul (v i))).add
          (HasFDerivAt.sum (u := Finset.univ) fun i _ => (D _ (hg2 i)).const_mul (u i))
        have key2 : HasFDerivAt (P.lagr lam mu v u) (InnerProductSpace.toDual ℝ _ (gradient P.f y
            + ∑ i, lam i • gradient (P.h1 i) y
            + ∑ i, mu i • gradient (P.g1 i) y + ∑ i, v i • gradient (P.h2 i) y
            + ∑ i, u i • gradient (P.g2 i) y)) y := by
          refine key.congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
          · simp only [map_add, map_sum, map_smul]
          · refine Filter.Eventually.of_forall fun z => ?_
            simp [AugLagLLC.Penalty.Problem.lagr, Finset.sum_apply]
        exact (hasGradientAt_iff_hasFDerivAt.2 key2).gradient
      have family_est : ∀ {k : ℕ} (ψ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
          (x : EuclideanSpace ℝ (Fin n)), (∀ i, ContDiffAt ℝ 2 (ψ i) x) → ∀ {θ : ℝ}, 0 < θ →
          ∀ᶠ y in 𝓝 x, (∑ i, ‖gradient (ψ i) y - gradient (ψ i) x‖ < θ) ∧
            ∀ i, |ψ i y - ψ i x - inner ℝ (gradient (ψ i) x) (y - x)| ≤ θ * ‖y - x‖ := by
        intro k ψ x h θ hθ
        refine (Filter.Tendsto.eventually ?_ (gt_mem_nhds hθ)).and ?_
        · have : Tendsto (fun y => ∑ i, ‖gradient (ψ i) y - gradient (ψ i) x‖) (𝓝 x)
              (𝓝 (∑ i : Fin k, ‖gradient (ψ i) x - gradient (ψ i) x‖)) :=
            tendsto_finsetSum _ fun i _ =>
              (((gradDiffAt_of_C2 (h i)).continuousAt.tendsto).sub_const _).norm
          simpa using this
        · rw [Filter.eventually_all]
          intro i
          have hd : HasFDerivAt (ψ i) (InnerProductSpace.toDual ℝ _ (gradient (ψ i) x)) x :=
            ((h i).differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt
          filter_upwards [hd.isLittleO.def hθ] with y hy
          simpa [Real.norm_eq_abs] using hy
      have norm_sum_smul_le : ∀ {k : ℕ} (a : Fin k → ℝ) (w : Fin k → EuclideanSpace ℝ (Fin n)),
          ‖∑ i, a i • w i‖ ≤ ‖a‖ * ∑ i, ‖w i‖ := by
        intro k a w
        calc ‖∑ i, a i • w i‖ ≤ ∑ i, ‖a i • w i‖ := norm_sum_le _ _
          _ ≤ ∑ i, ‖a‖ * ‖w i‖ := by
              gcongr with i
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (norm_nonneg _)
          _ = ‖a‖ * ∑ i, ‖w i‖ := by rw [Finset.mul_sum]
      have abs_aux : ∀ {p q r s : ℝ}, |p| ≤ r → |p - q| ≤ s → |q| ≤ r + s := by
        intro p q r s h1 h2
        rw [abs_le] at *
        constructor <;> linarith
      classical
      obtain ⟨C1, hC1, hL⟩ := hL1
      obtain ⟨hf2, hh12, hg12, hh22, hg22⟩ := hC2
      obtain ⟨⟨hh1x, hg1x⟩, ⟨hh2x, hg2x⟩⟩ := hfeas
      obtain ⟨hstat, hmuS, huS, hcomp1, hcomp2⟩ := hKKT
      have hLC2 : ContDiffAt ℝ 2 (P.lagr lamS muS vS uS) xs := by
        show ContDiffAt ℝ 2 (fun x => P.f x + ∑ i, lamS i * P.h1 i x + ∑ i, muS i * P.g1 i x
          + ∑ i, vS i * P.h2 i x + ∑ i, uS i * P.g2 i x) xs
        exact (((hf2.add (ContDiffAt.sum fun i _ => contDiffAt_const.mul (hh12 i))).add
          (ContDiffAt.sum fun i _ => contDiffAt_const.mul (hg12 i))).add
          (ContDiffAt.sum fun i _ => contDiffAt_const.mul (hh22 i))).add
          (ContDiffAt.sum fun i _ => contDiffAt_const.mul (hg22 i))
      have hHd : HasFDerivAt (gradient (P.lagr lamS muS vS uS))
          (AugLagLLC.Penalty.hess (P.lagr lamS muS vS uS) xs) xs :=
        (gradDiffAt_of_C2 hLC2).hasFDerivAt
      set θ : ℝ := 1 / (10 * C1) with hθdef
      have hθ : 0 < θ := by positivity
      have hCθ : C1 * θ = 1 / 10 := by rw [hθdef]; field_simp
      have hev := (hHd.isLittleO.def hθ).and ((family_est P.h1 xs hh12 hθ).and
        ((family_est P.g1 xs hg12 hθ).and ((family_est P.h2 xs hh22 hθ).and
          (family_est P.g2 xs hg22 hθ))))
      obtain ⟨δ, hδ, hδy⟩ := Metric.eventually_nhds_iff.1 hev
      refine ⟨10 * C1, by positivity, δ, hδ, ?_⟩
      intro y hy S hS1 hS2 lam mu v u r hmu hu hG hrh1 hrg1 hrh2 hrg2
      obtain ⟨hT, ⟨sh1, th1⟩, ⟨sg1, tg1⟩, ⟨sh2, th2⟩, ⟨sg2, tg2⟩⟩ := hδy hy
      set H := AugLagLLC.Penalty.hess (P.lagr lamS muS vS uS) xs with hHdef
      set d := y - xs with hd
      set a : Fin m1 → ℝ := fun i => lam i - lamS i with ha
      set b : Fin p1 → ℝ := fun i => mu i - muS i with hb
      set c : Fin m2 → ℝ := fun i => v i - vS i with hc
      set e : Fin p2 → ℝ := fun i => u i - uS i with he
      set N := ‖d‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖e‖ with hN
      have hb0 : ∀ i, P.g1 i xs ≠ 0 → b i = 0 := by
        intro i hi
        have h1 : mu i = 0 := hmu i hi
        have h2 : muS i = 0 := hcomp1 i (lt_of_le_of_ne (hg1x i) hi)
        simp [hb, h1, h2]
      have he0 : ∀ i, i ∉ S → e i = 0 := by
        intro i hi
        have h1 : u i = 0 := hu i hi
        have h2 : uS i = 0 := by
          by_contra hne
          have hpos : 0 < uS i := lt_of_le_of_ne (huS i) (Ne.symm hne)
          have hz : P.g2 i xs = 0 := by
            rcases lt_or_eq_of_le (hg2x i) with hlt | heq
            · exact absurd (hcomp2 i hlt) hne
            · exact heq
          exact hi (hS1 ⟨hz, hpos⟩)
        simp [he, h1, h2]
      have hgy := gradient_lagr_eq lamS muS vS uS y
      set G := gradient P.f y + ∑ i, lam i • gradient (P.h1 i) y + ∑ i, mu i • gradient (P.g1 i) y
              + ∑ i, v i • gradient (P.h2 i) y + ∑ i, u i • gradient (P.g2 i) y with hGdef
      set V := H d + ∑ i, a i • gradient (P.h1 i) xs + ∑ i, b i • gradient (P.g1 i) xs
              + ∑ i, c i • gradient (P.h2 i) xs + ∑ i, e i • gradient (P.g2 i) xs with hVdef
      have hid : G - V = (gradient (P.lagr lamS muS vS uS) y - gradient (P.lagr lamS muS vS uS) xs - H d)
          + ∑ i, a i • (gradient (P.h1 i) y - gradient (P.h1 i) xs)
          + ∑ i, b i • (gradient (P.g1 i) y - gradient (P.g1 i) xs)
          + ∑ i, c i • (gradient (P.h2 i) y - gradient (P.h2 i) xs)
          + ∑ i, e i • (gradient (P.g2 i) y - gradient (P.g2 i) xs) := by
        rw [hstat, hgy]
        simp only [hGdef, hVdef, ha, hb, hc, he, sub_smul, smul_sub, Finset.sum_sub_distrib]
        abel
      have hGV : ‖G - V‖ ≤ θ * N := by
        rw [hid]
        have e1 := norm_sum_smul_le a (fun i => gradient (P.h1 i) y - gradient (P.h1 i) xs)
        have e2 := norm_sum_smul_le b (fun i => gradient (P.g1 i) y - gradient (P.g1 i) xs)
        have e3 := norm_sum_smul_le c (fun i => gradient (P.h2 i) y - gradient (P.h2 i) xs)
        have e4 := norm_sum_smul_le e (fun i => gradient (P.g2 i) y - gradient (P.g2 i) xs)
        have f1 : ‖a‖ * ∑ i, ‖gradient (P.h1 i) y - gradient (P.h1 i) xs‖ ≤ ‖a‖ * θ :=
          mul_le_mul_of_nonneg_left sh1.le (norm_nonneg _)
        have f2 : ‖b‖ * ∑ i, ‖gradient (P.g1 i) y - gradient (P.g1 i) xs‖ ≤ ‖b‖ * θ :=
          mul_le_mul_of_nonneg_left sg1.le (norm_nonneg _)
        have f3 : ‖c‖ * ∑ i, ‖gradient (P.h2 i) y - gradient (P.h2 i) xs‖ ≤ ‖c‖ * θ :=
          mul_le_mul_of_nonneg_left sh2.le (norm_nonneg _)
        have f4 : ‖e‖ * ∑ i, ‖gradient (P.g2 i) y - gradient (P.g2 i) xs‖ ≤ ‖e‖ * θ :=
          mul_le_mul_of_nonneg_left sg2.le (norm_nonneg _)
        beta_reduce at e1 e2 e3 e4
        generalize (∑ i, a i • (gradient (P.h1 i) y - gradient (P.h1 i) xs)) = S1 at e1 ⊢
        generalize (∑ i, b i • (gradient (P.g1 i) y - gradient (P.g1 i) xs)) = S2 at e2 ⊢
        generalize (∑ i, c i • (gradient (P.h2 i) y - gradient (P.h2 i) xs)) = S3 at e3 ⊢
        generalize (∑ i, e i • (gradient (P.g2 i) y - gradient (P.g2 i) xs)) = S4 at e4 ⊢
        generalize (gradient (P.lagr lamS muS vS uS) y - gradient (P.lagr lamS muS vS uS) xs - H d)
          = R0 at hT ⊢
        have n1 := norm_add_le (R0 + S1 + S2 + S3) S4
        have n2 := norm_add_le (R0 + S1 + S2) S3
        have n3 := norm_add_le (R0 + S1) S2
        have n4 := norm_add_le R0 S1
        rw [hN]
        have hexp : θ * (‖d‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖e‖) =
            θ * ‖d‖ + ‖a‖ * θ + ‖b‖ * θ + ‖c‖ * θ + ‖e‖ * θ := by ring
        rw [hexp]
        linarith
      have hr0 : 0 ≤ r := (norm_nonneg G).trans hG
      have hdN : ‖d‖ ≤ N := by
        rw [hN]; linarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg e]
      have hθd : θ * ‖d‖ ≤ θ * N := mul_le_mul_of_nonneg_left hdN hθ.le
      set t := r + θ * N with ht
      have hV : ‖V‖ ≤ t := by
        have := norm_sub_norm_le V G
        rw [norm_sub_rev] at this
        linarith
      have c1 : ∀ i, |inner ℝ (gradient (P.h1 i) xs) d| ≤ t := by
        intro i
        have := th1 i
        rw [hh1x i, sub_zero] at this
        have := abs_aux (hrh1 i) this
        linarith
      have c2 : ∀ i, P.g1 i xs = 0 → |inner ℝ (gradient (P.g1 i) xs) d| ≤ t := by
        intro i hi
        have := tg1 i
        rw [hi, sub_zero] at this
        have := abs_aux (hrg1 i hi) this
        linarith
      have c3 : ∀ i, |inner ℝ (gradient (P.h2 i) xs) d| ≤ t := by
        intro i
        have := th2 i
        rw [hh2x i, sub_zero] at this
        have := abs_aux (hrh2 i) this
        linarith
      have c4 : ∀ i ∈ S, |inner ℝ (gradient (P.g2 i) xs) d| ≤ t := by
        intro i hi
        have hz : P.g2 i xs = 0 := hS2 hi
        have := tg2 i
        rw [hz, sub_zero] at this
        have := abs_aux (hrg2 i hi) this
        linarith
      obtain ⟨kd, ka, kb, kc, ke⟩ := hL S hS1 hS2 d a b c e t hb0 he0 hV c1 c2 c3 c4
      have hCt : C1 * t = C1 * r + N / 10 := by
        rw [ht, mul_add, ← mul_assoc, hCθ]; ring
      have hNb : N ≤ 10 * C1 * r := by
        have : N ≤ 5 * (C1 * t) := by rw [hN]; linarith
        rw [hCt] at this
        linarith
      have hNa : ‖a‖ ≤ N := by
        rw [hN]; linarith [norm_nonneg d, norm_nonneg b, norm_nonneg c, norm_nonneg e]
      have hNbb : ‖b‖ ≤ N := by
        rw [hN]; linarith [norm_nonneg d, norm_nonneg a, norm_nonneg c, norm_nonneg e]
      have hNe : ‖e‖ ≤ N := by
        rw [hN]; linarith [norm_nonneg d, norm_nonneg a, norm_nonneg c, norm_nonneg b]
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
      · have := norm_le_pi_norm a i
        rw [Real.norm_eq_abs] at this
        exact this.trans (hNa.trans hNb)
      · have := norm_le_pi_norm b i
        rw [Real.norm_eq_abs] at this
        exact this.trans (hNbb.trans hNb)
      · have := norm_le_pi_norm e i
        rw [Real.norm_eq_abs] at this
        exact this.trans (hNe.trans hNb)
