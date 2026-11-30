-- Prove2me | solution 1 for ArapostathisAC.VanishingDiscount.Supplement.theorem_4_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:50.409324+00:00
-- url     : https://prove2.me/submissions/8d3d4e7d-c7d8-4e1a-8ac1-a274be4868c0

import Mathlib
import Definitions.hex_90.hex_14.Def_ArapostathisAC_CanonicalTriplet_CMP
import Definitions.hex_b6.hex_06.Def_ArapostathisAC_VanishingDiscount_Supplement_BorelCriteria
import Definitions.hex_6e.hex_7d.Def_ArapostathisAC_VanishingDiscount_Supplement_FiniteChain

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open ArapostathisAC.CanonicalTriplet

open ArapostathisAC
open ArapostathisAC.VanishingDiscount
open ArapostathisAC.VanishingDiscount.Supplement

/-- Theorem 4.5 (p. 298). Finite state space `S` (discrete topology), compact metric action space
`A`. Let Assumptions 2.1 and 2.2 hold, assume that the cost vector `f ↦ c(f)` is continuous on
`Π_SR` (product of weak topologies on `∏_i 𝒫(A)`), and that under every `f ∈ Π_SR` the chain is
unichain. Then there is an optimal `f ∈ Π_SD`: `J(μ, f) ≤ J*(μ) + ε` for every `ε > 0` and every
initial distribution `μ`. -/
theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] [StandardBorelSpace S]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (M : BorelCMP S A) (h22 : Assumption22 M)
    (hcont : ContinuousOn (srCost M) (srRules M))
    (huni : ∀ f : RandStationaryPolicy M, IsUnichain (srMatrix M f)) :
    ∃ f : StationaryPolicy M, IsAvgOptimalμ M f.toPolicy := by
      -- P1: regularity
      have hreg : ∀ x, ContinuousOn (fun a => M.c (x, a)) (M.U x) ∧
          ∀ y, ContinuousOn (fun a => (M.P (x, a) {y}).toReal) (M.U x) := by
        intro x
        constructor
        · choose a0 ha0 using M.U_nonempty
          let F : A → (S → ProbabilityMeasure A) := fun a i => if i = x then diracProba a else diracProba (a0 i)
          have hF : Continuous F := by
            refine continuous_pi fun i => ?_
            by_cases hi : i = x
            · simp only [F, hi, if_true]; exact continuous_diracProba
            · simp only [F, hi, if_false]; exact continuous_const
          have hmaps : Set.MapsTo F (M.U x) (srRules M) := by
            intro a ha i
            by_cases hi : i = x
            · subst hi; simp only [F, if_true]
              rw [diracProba_toMeasure_apply' _ (M.measurableSet_U i).compl]
              simp [ha]
            · simp only [F, hi, if_false]
              rw [diracProba_toMeasure_apply' _ (M.measurableSet_U i).compl]
              simp [ha0 i]
          have h1 : ContinuousOn (fun a => srCost M (F a) x) (M.U x) :=
            (continuous_apply x).comp_continuousOn (hcont.comp hF.continuousOn hmaps)
          have h2 : ∀ a, srCost M (F a) x = ENNReal.ofReal (M.c (x, a)) := by
            intro a
            have : ((F a x : ProbabilityMeasure A) : Measure A) = Measure.dirac a := by
              simp [F, diracProba]
            simp only [srCost, this]
            exact lintegral_dirac' _ (ENNReal.measurable_ofReal.comp
              (M.c_meas.comp (measurable_const.prodMk measurable_id)))
          have h3 : ContinuousOn (fun a => ENNReal.ofReal (M.c (x, a))) (M.U x) := by
            simpa only [h2] using h1
          have h4 : ContinuousOn (fun a => (ENNReal.ofReal (M.c (x, a))).toReal) (M.U x) := by
            intro a ha
            exact ContinuousAt.comp_continuousWithinAt (g := ENNReal.toReal) (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top) (h3 a ha)
          refine h4.congr fun a ha => ?_
          simp [ENNReal.toReal_ofReal (M.c_nonneg x a ha)]
        · intro y
          have hv := h22 (Set.indicator {y} (fun _ => (1:ℝ))) continuous_of_discreteTopology
            ⟨1, fun z => by by_cases hz : z = y <;> simp [Set.indicator, hz]⟩
          have hmaps : Set.MapsTo (fun a : A => (x, a)) (M.U x) (graphK M) := fun a ha => ha
          have h1 := hv.comp (Continuous.prodMk_right x).continuousOn hmaps
          refine h1.congr fun a ha => ?_
          simp only [Function.comp]
          rw [integral_indicator (measurableSet_singleton y)]
          simp [Measure.real]
      -- P3: harmonic functions of deterministic policies are constant
      have hharm : ∀ g : S → A, (∀ x, g x ∈ M.U x) → ∀ w : S → ℝ,
          (∀ x, w x = ∑ y, (M.P (x, g x) {y}).toReal * w y) → ∀ x y, w x = w y := by
        intro g hg w hw
        have key : ∀ P : Matrix S S ℝ, (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
            numClosedClasses P = 1 → ∀ w : S → ℝ, (∀ x, w x = ∑ y, P x y * w y) →
            ∀ x y, w x = w y := by
          intro P hP0 hP1 hU w hw
          classical
          have hpow0 : ∀ m i j, 0 ≤ (P ^ m) i j := by
            intro m
            induction m with
            | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
            | succ m ih =>
              intro i j; rw [pow_succ, Matrix.mul_apply]
              exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hP0 l j)
          have hrefl : ∀ i, Reaches P i i := fun i => ⟨0, by simp⟩
          have htrans : ∀ i j k, Reaches P i j → Reaches P j k → Reaches P i k := by
            rintro i j k ⟨m, hm⟩ ⟨n, hn⟩
            refine ⟨m + n, ?_⟩
            rw [pow_add, Matrix.mul_apply]
            exact lt_of_lt_of_le (mul_pos hm hn) (Finset.single_le_sum
              (f := fun l => (P ^ m) i l * (P ^ n) l k)
              (fun l _ => mul_nonneg (hpow0 m i l) (hpow0 n l k)) (Finset.mem_univ j))
          -- closure of maximizers of a harmonic function
          have hclose : ∀ u : S → ℝ, (∀ x, u x = ∑ y, P x y * u y) → ∀ W : ℝ, (∀ z, u z ≤ W) →
              ∀ x y, Reaches P x y → u x = W → u y = W := by
            intro u hu W hW
            have step : ∀ x y, 0 < P x y → u x = W → u y = W := by
              intro x y hxy hx
              have hsum : ∑ z, P x z * (W - u z) = 0 := by
                have : ∑ z, P x z * (W - u z) = W * ∑ z, P x z - ∑ z, P x z * u z := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun z _ => by ring
                rw [this, hP1, ← hu x, hx]; ring
              have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
                mul_nonneg (hP0 x z) (sub_nonneg.mpr (hW z)))).mp hsum y (Finset.mem_univ y)
              rcases mul_eq_zero.mp hz with h | h
              · exact absurd h hxy.ne'
              · linarith
            rintro x y ⟨m, hm⟩ hx
            induction m generalizing y with
            | zero =>
              rw [pow_zero, Matrix.one_apply] at hm
              split_ifs at hm with h
              · rw [← h]; exact hx
              · exact absurd hm (lt_irrefl 0)
            | succ m ih =>
              rw [pow_succ, Matrix.mul_apply] at hm
              obtain ⟨z, -, hz⟩ : ∃ z ∈ Finset.univ, 0 < (P ^ m) x z * P z y := by
                by_contra hcon
                push Not at hcon
                exact absurd (Finset.sum_nonpos hcon) (not_le.mpr hm)
              have hz1 : 0 < (P ^ m) x z := by
                rcases (hpow0 m x z).lt_or_eq with h | h
                · exact h
                · rw [← h, zero_mul] at hz; exact absurd hz (lt_irrefl 0)
              have hz2 : 0 < P z y := by
                rcases (hP0 z y).lt_or_eq with h | h
                · exact h
                · rw [← h, mul_zero] at hz; exact absurd hz (lt_irrefl 0)
              exact step z y hz2 (ih z hz1)
          -- every state reaches an essential state
          have hess : ∀ x, ∃ e, Reaches P x e ∧ IsEssential P e := by
            intro x
            obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (Reaches P x))
              (fun y => (Finset.univ.filter (Reaches P y)).card) ⟨x, by simpa using hrefl x⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hmin
            refine ⟨y, hy, fun z hz => ?_⟩
            have hsub : Finset.univ.filter (Reaches P z) ⊆ Finset.univ.filter (Reaches P y) := by
              intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              exact htrans _ _ _ hz hk
            have heq := Finset.eq_of_subset_of_card_le hsub (hmin z (htrans _ _ _ hy hz))
            have : y ∈ Finset.univ.filter (Reaches P z) := by rw [heq]; simp [hrefl y]
            simpa using this
          have hcomm : ∀ e1 e2, IsEssential P e1 → IsEssential P e2 → Reaches P e1 e2 := by
            intro e1 e2 h1 h2
            classical
            have hU' := hU
            unfold numClosedClasses at hU'
            obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (by convert hU')
            have m1 : Finset.univ.filter (Communicates P e1) ∈
                (Finset.univ.filter (IsEssential P)).image
                  (fun i => Finset.univ.filter (Communicates P i)) :=
              Finset.mem_image.mpr ⟨e1, by simp [h1], rfl⟩
            have m2 : Finset.univ.filter (Communicates P e2) ∈
                (Finset.univ.filter (IsEssential P)).image
                  (fun i => Finset.univ.filter (Communicates P i)) :=
              Finset.mem_image.mpr ⟨e2, by simp [h2], rfl⟩
            rw [hs, Finset.mem_singleton] at m1 m2
            have : e2 ∈ Finset.univ.filter (Communicates P e1) := by
              rw [m1, ← m2]; simp [Communicates, hrefl e2]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact this.1
          intro x y
          haveI : Nonempty S := ⟨x⟩
          obtain ⟨xM, hxM⟩ := Finite.exists_max w
          obtain ⟨xm, hxm⟩ := Finite.exists_min w
          obtain ⟨e1, hr1, he1⟩ := hess xM
          obtain ⟨e2, hr2, he2⟩ := hess xm
          have hw1 : w e2 = w xM := hclose w hw (w xM) hxM xM e2
            (htrans _ _ _ hr1 (hcomm e1 e2 he1 he2)) rfl
          have hneg : ∀ x, (-w) x = ∑ y, P x y * (-w) y := by
            intro x; simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; rw [← hw x]
          have hw2 : (-w) e2 = (-w) xm := hclose (-w) hneg ((-w) xm)
            (fun z => by simp only [Pi.neg_apply]; linarith [hxm z]) xm e2 hr2 rfl
          simp only [Pi.neg_apply, neg_inj] at hw2
          linarith [hxM x, hxM y, hxm x, hxm y]
        let R : RandStationaryPolicy M :=
          { rule := Kernel.deterministic g (measurable_of_countable g)
            adm := fun x => by
              rw [Kernel.deterministic_apply' _ _ (M.measurableSet_U x).compl]
              simp [hg x] }
        have hP : ∀ i j, srMatrix M R i j = (M.P (i, g i) {j}).toReal := by
          intro i j
          simp only [srMatrix, Matrix.of_apply, R, Kernel.deterministic_apply]
          rw [integral_dirac]
        have hrow : ∀ z : S × A, ∑ y, (M.P z {y}).toReal = 1 := by
          intro z
          rw [← ENNReal.toReal_sum (fun y _ => measure_ne_top _ _), sum_measure_singleton]
          simp
        refine key (srMatrix M R) (fun i j => by rw [hP]; exact ENNReal.toReal_nonneg)
          (fun i => by simp only [hP]; exact hrow _) (huni R) w (fun x => by simp only [hP]; exact hw x)
      -- P2: discounted optimality equation
      have hdisc : ∀ β : ℝ, 0 ≤ β → β < 1 → ∃ v : S → ℝ, ∃ g : S → A, (∀ x, g x ∈ M.U x) ∧
          ∀ x, v x = M.c (x, g x) + β * ∑ y, (M.P (x, g x) {y}).toReal * v y ∧
            ∀ a ∈ M.U x, v x ≤ M.c (x, a) + β * ∑ y, (M.P (x, a) {y}).toReal * v y := by
        intro β hβ0 hβ1
        have hrow : ∀ z : S × A, ∑ y, (M.P z {y}).toReal = 1 := by
          intro z
          rw [← ENNReal.toReal_sum (fun y _ => measure_ne_top _ _), sum_measure_singleton,
            Finset.coe_univ, measure_univ, ENNReal.toReal_one]
        let F : (S → ℝ) → S → A → ℝ := fun v x a =>
          M.c (x, a) + β * ∑ y, (M.P (x, a) {y}).toReal * v y
        have hFc : ∀ v x, ContinuousOn (F v x) (M.U x) := by
          intro v x
          refine (hreg x).1.add (continuousOn_const.mul ?_)
          exact continuousOn_finsetSum _ (fun y _ => ((hreg x).2 y).mul continuousOn_const)
        have hcpt : ∀ v x, IsCompact (F v x '' M.U x) := fun v x =>
          (M.U_compact x).image_of_continuousOn (hFc v x)
        have hmem : ∀ v x, sInf (F v x '' M.U x) ∈ F v x '' M.U x := fun v x =>
          (hcpt v x).sInf_mem ((M.U_nonempty x).image _)
        have hle : ∀ v x, ∀ a ∈ M.U x, sInf (F v x '' M.U x) ≤ F v x a := fun v x a ha =>
          csInf_le (hcpt v x).bddBelow ⟨a, ha, rfl⟩
        let T : (S → ℝ) → (S → ℝ) := fun v x => sInf (F v x '' M.U x)
        have hFL : ∀ u v x a, F u x a ≤ F v x a + β * dist u v := by
          intro u v x a
          have h1 : ∑ y, (M.P (x, a) {y}).toReal * u y ≤
              ∑ y, (M.P (x, a) {y}).toReal * v y + dist u v := by
            have : ∑ y, (M.P (x, a) {y}).toReal * u y ≤
                ∑ y, (M.P (x, a) {y}).toReal * (v y + dist u v) := by
              apply Finset.sum_le_sum
              intro y _
              apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
              have := dist_le_pi_dist u v y
              rw [Real.dist_eq] at this
              linarith [le_abs_self (u y - v y)]
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hrow, one_mul] at this
            exact this
          simp only [F]
          nlinarith
        have hTL : ∀ u v x, T u x ≤ T v x + β * dist u v := by
          intro u v x
          obtain ⟨a, ha, hav⟩ := hmem v x
          calc T u x ≤ F u x a := hle u x a ha
            _ ≤ F v x a + β * dist u v := hFL u v x a
            _ = T v x + β * dist u v := by rw [hav]
        let K : NNReal := ⟨β, hβ0⟩
        have hK : ContractingWith K T := by
          refine ⟨by exact_mod_cast hβ1, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
          refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun x => ?_
          rw [Real.dist_eq, abs_le]
          have h1 := hTL u v x
          have h2 := hTL v u x
          rw [dist_comm v u] at h2
          show _ ∧ _ ≤ (β : ℝ) * dist u v
          constructor <;> linarith
        obtain ⟨v, hv, -⟩ := hK.exists_fixedPoint (x := (0 : S → ℝ)) (edist_ne_top _ _)
        choose g hgU hgv using fun x => hmem v x
        refine ⟨v, g, hgU, fun x => ⟨?_, fun a ha => ?_⟩⟩
        · have : v x = T v x := (congrFun hv x).symm
          rw [this]; exact (hgv x).symm
        · have : v x = T v x := (congrFun hv x).symm
          rw [this]; exact hle v x a ha
      -- P4: ACOE
      have hacoe : ∃ ρ : ℝ, ∃ h : S → ℝ, ∃ g : S → A, (∀ x, g x ∈ M.U x) ∧ 0 ≤ ρ ∧
          (∀ x, 0 ≤ h x) ∧
          ∀ x, ρ + h x = M.c (x, g x) + ∑ y, (M.P (x, g x) {y}).toReal * h y ∧
            ∀ a ∈ M.U x, ρ + h x ≤ M.c (x, a) + ∑ y, (M.P (x, a) {y}).toReal * h y := by
        rcases isEmpty_or_nonempty S with hS | hS
        · exact ⟨0, fun _ => 0, fun x => isEmptyElim x, fun x => isEmptyElim x, le_rfl,
            fun x => isEmptyElim x, fun x => isEmptyElim x⟩
        have hp0 : ∀ z : S × A, ∀ y, 0 ≤ (M.P z {y}).toReal := fun _ _ => ENNReal.toReal_nonneg
        have hp1 : ∀ z : S × A, ∑ y, (M.P z {y}).toReal = 1 := by
          intro z
          rw [← ENNReal.toReal_sum (fun y _ => measure_ne_top _ _), sum_measure_singleton]
          simp
        have hsub : ∀ (z : S × A) (u : S → ℝ) (m : ℝ),
            ∑ y, (M.P z {y}).toReal * (u y - m) = ∑ y, (M.P z {y}).toReal * u y - m := by
          intro z u m
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
        have hle : ∀ (z : S × A) (u : S → ℝ) (m : ℝ), (∀ y, u y ≤ m) →
            ∑ y, (M.P z {y}).toReal * u y ≤ m := by
          intro z u m hu
          calc ∑ y, (M.P z {y}).toReal * u y ≤ ∑ y, (M.P z {y}).toReal * m :=
                Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hu y) (hp0 z y)
            _ = m := by rw [← Finset.sum_mul, hp1, one_mul]
        have hge : ∀ (z : S × A) (u : S → ℝ) (m : ℝ), (∀ y, m ≤ u y) →
            m ≤ ∑ y, (M.P z {y}).toReal * u y := by
          intro z u m hu
          calc m = ∑ y, (M.P z {y}).toReal * m := by rw [← Finset.sum_mul, hp1, one_mul]
            _ ≤ ∑ y, (M.P z {y}).toReal * u y :=
                Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hu y) (hp0 z y)
        obtain ⟨Cc, hCc0, hCc⟩ : ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ x, ∀ a ∈ M.U x, M.c (x, a) ≤ Cc := by
          have : ∀ x, ∃ C, ∀ a ∈ M.U x, M.c (x, a) ≤ C := by
            intro x
            obtain ⟨C, hC⟩ := (M.U_compact x).bddAbove_image (hreg x).1
            exact ⟨C, fun a ha => hC ⟨a, ha, rfl⟩⟩
          choose C hC using this
          refine ⟨∑ x, |C x|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x a ha => ?_⟩
          exact (hC x a ha).trans ((le_abs_self _).trans (Finset.single_le_sum
            (f := fun x => |C x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)))
        -- bounds on discounted solutions
        have hbnd : ∀ β : ℝ, 0 ≤ β → β < 1 → ∀ (v : S → ℝ) (g : S → A), (∀ x, g x ∈ M.U x) →
            (∀ x, v x = M.c (x, g x) + β * ∑ y, (M.P (x, g x) {y}).toReal * v y) →
            0 ≤ (1 - β) * Finset.univ.inf' Finset.univ_nonempty v ∧
            (1 - β) * Finset.univ.sup' Finset.univ_nonempty v ≤ Cc := by
          intro β hβ0 hβ1 v g hg hv
          constructor
          · obtain ⟨x0, -, hx0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
            have h1 := hge (x0, g x0) v (Finset.univ.inf' Finset.univ_nonempty v)
              (fun y => Finset.inf'_le _ (Finset.mem_univ y))
            have h2 := hv x0
            have h3 := M.c_nonneg x0 (g x0) (hg x0)
            have h4 := mul_le_mul_of_nonneg_left h1 hβ0
            rw [← hx0] at h2
            nlinarith
          · obtain ⟨x0, -, hx0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
            have h1 := hle (x0, g x0) v (Finset.univ.sup' Finset.univ_nonempty v)
              (fun y => Finset.le_sup' _ (Finset.mem_univ y))
            have h2 := hv x0
            have h3 := hCc x0 (g x0) (hg x0)
            have h4 := mul_le_mul_of_nonneg_left h1 hβ0
            rw [← hx0] at h2
            nlinarith
        -- uniform span bound
        have hspan : ∃ C : ℝ, ∀ β : ℝ, 0 ≤ β → β < 1 → ∀ (v : S → ℝ) (g : S → A),
            (∀ x, g x ∈ M.U x) →
            (∀ x, v x = M.c (x, g x) + β * ∑ y, (M.P (x, g x) {y}).toReal * v y) →
            ∀ x y, v x - v y ≤ C := by
          by_contra hcon
          push_neg at hcon
          have hk : ∀ k : ℕ, ∃ β : ℝ, ∃ v : S → ℝ, ∃ g : S → A, 0 ≤ β ∧ β < 1 ∧
              (∀ x, g x ∈ M.U x) ∧
              (∀ x, v x = M.c (x, g x) + β * ∑ y, (M.P (x, g x) {y}).toReal * v y) ∧
              ∃ x y, (k : ℝ) + 1 < v x - v y := by
            intro k
            obtain ⟨β, h0, h1, v, g, hg, hv, x, y, hxy⟩ := hcon ((k : ℝ) + 1)
            exact ⟨β, v, g, h0, h1, hg, hv, x, y, hxy⟩
          choose β v g hβ0 hβ1 hg hv x y hxy using hk
          set m : ℕ → ℝ := fun k => Finset.univ.inf' Finset.univ_nonempty (v k) with hm
          set Mx : ℕ → ℝ := fun k => Finset.univ.sup' Finset.univ_nonempty (v k) with hMx
          have hmv : ∀ k z, m k ≤ v k z := fun k z => Finset.inf'_le _ (Finset.mem_univ z)
          have hMv : ∀ k z, v k z ≤ Mx k := fun k z => Finset.le_sup' _ (Finset.mem_univ z)
          have hs : ∀ k : ℕ, (k : ℝ) + 1 < Mx k - m k := fun k => by
            have := hxy k; have := hMv k (x k); have := hmv k (y k); linarith
          have hspos : ∀ k : ℕ, 0 < Mx k - m k := fun k => by
            have := hs k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
          set w : ℕ → S → ℝ := fun k z => (v k z - m k) / (Mx k - m k) with hw
          have hw01 : ∀ k z, w k z ∈ Set.Icc (0 : ℝ) 1 := by
            intro k z
            refine ⟨div_nonneg (by linarith [hmv k z]) (hspos k).le, ?_⟩
            rw [div_le_one (hspos k)]; linarith [hMv k z]
          have hxM : ∀ k, ∃ z, w k z = 1 := by
            intro k
            obtain ⟨z, -, hz⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (v k)
            refine ⟨z, ?_⟩
            simp only [hw]
            rw [← hz, div_self (hspos k).ne']
          have hxm : ∀ k, ∃ z, w k z = 0 := by
            intro k
            obtain ⟨z, -, hz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (v k)
            refine ⟨z, ?_⟩
            simp only [hw]
            rw [← hz, sub_self, zero_div]
          choose xM hxM using hxM
          choose xm hxm using hxm
          set e : ℕ → S → ℝ := fun k z => M.c (z, g k z) - (1 - β k) * m k with he
          have hweq : ∀ k z, w k z = e k z / (Mx k - m k) +
              β k * ∑ y, (M.P (z, g k z) {y}).toReal * w k y := by
            intro k z
            have hsum : ∑ y, (M.P (z, g k z) {y}).toReal * w k y =
                (∑ y, (M.P (z, g k z) {y}).toReal * v k y - m k) / (Mx k - m k) := by
              rw [← hsub, Finset.sum_div]
              refine Finset.sum_congr rfl fun y _ => ?_
              simp only [hw]; ring
            rw [hsum]
            simp only [hw, he]
            have := hv k z
            have hne := (hspos k).ne'
            field_simp
            rw [this]; ring
          have he_bd : ∀ k z, |e k z| ≤ Cc := by
            intro k z
            obtain ⟨b1, b2⟩ := hbnd (β k) (hβ0 k) (hβ1 k) (v k) (g k) (hg k) (hv k)
            have h3 := M.c_nonneg z (g k z) (hg k z)
            have h4 := hCc z (g k z) (hg k z)
            have h5 : (1 - β k) * m k ≤ (1 - β k) * Mx k :=
              mul_le_mul_of_nonneg_left (by linarith [hmv k z, hMv k z]) (by linarith [hβ1 k])
            simp only [he]
            rw [abs_le]; constructor <;> nlinarith
          -- compactness
          have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.pi Set.univ M.U ×ˢ
              (Set.pi Set.univ (fun _ : S => Set.Icc (0 : ℝ) 1) ×ˢ
                ((Set.univ : Set S) ×ˢ (Set.univ : Set S))))) :=
            isCompact_Icc.prod ((isCompact_univ_pi fun z => M.U_compact z).prod
              ((isCompact_univ_pi fun _ => isCompact_Icc).prod ((isCompact_univ (X := S)).prod (isCompact_univ (X := S)))))
          obtain ⟨⟨β', g', w', xM', xm'⟩, hmem, φ, hφ, hlim⟩ := hK.tendsto_subseq
            (x := fun k => (β k, g k, w k, xM k, xm k)) (fun k =>
              ⟨⟨hβ0 k, (hβ1 k).le⟩, fun z _ => hg k z, fun z _ => hw01 k z, trivial, trivial⟩)
          have hβl : Tendsto (fun k => β (φ k)) atTop (𝓝 β') := (continuous_fst.tendsto _).comp hlim
          have hgl : Tendsto (fun k => g (φ k)) atTop (𝓝 g') :=
            (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
          have hwl : Tendsto (fun k => w (φ k)) atTop (𝓝 w') :=
            (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp
              ((continuous_snd.tendsto _).comp hlim))
          have hxMl : Tendsto (fun k => xM (φ k)) atTop (𝓝 xM') :=
            (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp
              ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)))
          have hxml : Tendsto (fun k => xm (φ k)) atTop (𝓝 xm') :=
            (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp
              ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)))
          obtain ⟨hβ'mem, hg'mem, hw'mem, -, -⟩ := hmem
          have hg' : ∀ z, g' z ∈ M.U z := fun z => hg'mem z (Set.mem_univ z)
          have hw' : ∀ z, w' z ∈ Set.Icc (0 : ℝ) 1 := fun z => hw'mem z (Set.mem_univ z)
          rw [nhds_discrete, tendsto_pure] at hxMl hxml
          have hwz : ∀ z, Tendsto (fun k => w (φ k) z) atTop (𝓝 (w' z)) :=
            fun z => tendsto_pi_nhds.1 hwl z
          have hwM : w' xM' = 1 := by
            refine tendsto_nhds_unique (hwz xM') ?_
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hxMl] with k hk
            rw [← hk, hxM]
          have hwm : w' xm' = 0 := by
            refine tendsto_nhds_unique (hwz xm') ?_
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hxml] with k hk
            rw [← hk, hxm]
          have hpl : ∀ z y, Tendsto (fun k => (M.P (z, g (φ k) z) {y}).toReal) atTop
              (𝓝 (M.P (z, g' z) {y}).toReal) := by
            intro z y
            exact ((hreg z).2 y (g' z) (hg' z)).tendsto.comp
              (tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.1 hgl z,
                Eventually.of_forall fun k => hg (φ k) z⟩)
          have hel : ∀ z, Tendsto (fun k => e (φ k) z / (Mx (φ k) - m (φ k))) atTop (𝓝 0) := by
            intro z
            have ht : Tendsto (fun k => Cc * (1 / ((φ k : ℝ) + 1))) atTop (𝓝 0) := by
              simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
                hφ.tendsto_atTop).const_mul Cc
            refine squeeze_zero_norm (fun k => ?_) ht
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (hspos _)]
            have hpos : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
            calc |e (φ k) z| / (Mx (φ k) - m (φ k)) ≤ Cc / (Mx (φ k) - m (φ k)) :=
                  div_le_div_of_nonneg_right (he_bd _ _) (hspos _).le
              _ ≤ Cc / ((φ k : ℝ) + 1) :=
                  div_le_div_of_nonneg_left hCc0 hpos (hs _).le
              _ = Cc * (1 / ((φ k : ℝ) + 1)) := by ring
          have hlimeq : ∀ z, w' z = β' * ∑ y, (M.P (z, g' z) {y}).toReal * w' y := by
            intro z
            refine tendsto_nhds_unique (hwz z) ?_
            have : Tendsto (fun k => e (φ k) z / (Mx (φ k) - m (φ k)) +
                β (φ k) * ∑ y, (M.P (z, g (φ k) z) {y}).toReal * w (φ k) y) atTop
                (𝓝 (0 + β' * ∑ y, (M.P (z, g' z) {y}).toReal * w' y)) :=
              (hel z).add (hβl.mul (tendsto_finsetSum _ fun y _ => (hpl z y).mul (hwz y)))
            rw [zero_add] at this
            exact this.congr fun k => (hweq _ _).symm
          rcases lt_or_eq_of_le hβ'mem.2 with hlt | heq
          · have h1 := hlimeq xM'
            have h2 := hle (xM', g' xM') w' 1 (fun y => (hw' y).2)
            rw [hwM] at h1
            have h3 := mul_le_mul_of_nonneg_left h2 hβ'mem.1
            linarith
          · subst heq
            have := hharm g' hg' w' (fun z => by simpa using hlimeq z) xM' xm'
            rw [hwM, hwm] at this
            exact one_ne_zero this
        obtain ⟨C, hC⟩ := hspan
        set b : ℕ → ℝ := fun n => 1 - (1 / 2) * (1 / ((n : ℝ) + 1)) with hb
        have hb01 : ∀ n : ℕ, 0 ≤ b n ∧ b n < 1 := by
          intro n
          have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
          have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
          simp only [hb]; constructor <;> linarith
        have hbl : Tendsto b atTop (𝓝 1) := by
          have := (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ))
          rw [mul_zero, sub_zero] at this
          exact this
        choose v g hg hv using fun n : ℕ => hdisc (b n) (hb01 n).1 (hb01 n).2
        set m : ℕ → ℝ := fun n => Finset.univ.inf' Finset.univ_nonempty (v n) with hm
        set hh : ℕ → S → ℝ := fun n z => v n z - m n with hhh
        set r : ℕ → ℝ := fun n => (1 - b n) * m n with hr
        have hmv : ∀ n z, m n ≤ v n z := fun n z => Finset.inf'_le _ (Finset.mem_univ z)
        have hh_mem : ∀ n z, hh n z ∈ Set.Icc 0 C := by
          intro n z
          obtain ⟨z0, -, hz0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (v n)
          have := hC (b n) (hb01 n).1 (hb01 n).2 (v n) (g n) (hg n) (fun x => (hv n x).1) z z0
          refine ⟨sub_nonneg.2 (hmv n z), ?_⟩
          simp only [hhh, hm]; rw [hz0]; exact this
        have hr_mem : ∀ n, r n ∈ Set.Icc 0 Cc := by
          intro n
          obtain ⟨b1, b2⟩ := hbnd (b n) (hb01 n).1 (hb01 n).2 (v n) (g n) (hg n) (fun x => (hv n x).1)
          refine ⟨b1, le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith [(hb01 n).2])) b2⟩
          exact (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary S))).trans
            (Finset.le_sup' _ (Finset.mem_univ _))
        have heqn : ∀ n x, hh n x + r n =
            M.c (x, g n x) + b n * ∑ y, (M.P (x, g n x) {y}).toReal * hh n y := by
          intro n x
          simp only [hhh, hr]
          rw [hsub]
          have := (hv n x).1
          rw [this]; ring
        have hineq : ∀ n x, ∀ a ∈ M.U x, hh n x + r n ≤
            M.c (x, a) + b n * ∑ y, (M.P (x, a) {y}).toReal * hh n y := by
          intro n x a ha
          simp only [hhh, hr]
          rw [hsub]
          have := (hv n x).2 a ha
          nlinarith
        have hK : IsCompact (Set.Icc (0 : ℝ) Cc ×ˢ (Set.pi Set.univ M.U ×ˢ
            Set.pi Set.univ (fun _ : S => Set.Icc (0 : ℝ) C))) :=
          isCompact_Icc.prod ((isCompact_univ_pi fun z => M.U_compact z).prod
            (isCompact_univ_pi fun _ => isCompact_Icc))
        obtain ⟨⟨ρ, g', h'⟩, hmem, φ, hφ, hlim⟩ := hK.tendsto_subseq
          (x := fun n => (r n, g n, hh n)) (fun n =>
            ⟨hr_mem n, fun z _ => hg n z, fun z _ => hh_mem n z⟩)
        have hrl : Tendsto (fun n => r (φ n)) atTop (𝓝 ρ) := (continuous_fst.tendsto _).comp hlim
        have hgl : Tendsto (fun n => g (φ n)) atTop (𝓝 g') :=
          (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
        have hhl : Tendsto (fun n => hh (φ n)) atTop (𝓝 h') :=
          (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
        obtain ⟨hρmem, hg'mem, hh'mem⟩ := hmem
        have hg' : ∀ z, g' z ∈ M.U z := fun z => hg'mem z (Set.mem_univ z)
        have hh' : ∀ z, h' z ∈ Set.Icc (0 : ℝ) C := fun z => hh'mem z (Set.mem_univ z)
        have hhz : ∀ z, Tendsto (fun n => hh (φ n) z) atTop (𝓝 (h' z)) :=
          fun z => tendsto_pi_nhds.1 hhl z
        have hbφ : Tendsto (fun n => b (φ n)) atTop (𝓝 1) := hbl.comp hφ.tendsto_atTop
        have hgz : ∀ z, Tendsto (fun n => g (φ n) z) atTop (𝓝[M.U z] (g' z)) := fun z =>
          tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.1 hgl z, Eventually.of_forall fun n => hg (φ n) z⟩
        refine ⟨ρ, h', g', hg', hρmem.1, fun z => (hh' z).1, fun x => ⟨?_, fun a ha => ?_⟩⟩
        · have hL : Tendsto (fun n => hh (φ n) x + r (φ n)) atTop (𝓝 (h' x + ρ)) := (hhz x).add hrl
          have hR : Tendsto (fun n => M.c (x, g (φ n) x) +
              b (φ n) * ∑ y, (M.P (x, g (φ n) x) {y}).toReal * hh (φ n) y) atTop
              (𝓝 (M.c (x, g' x) + 1 * ∑ y, (M.P (x, g' x) {y}).toReal * h' y)) :=
            (((hreg x).1 (g' x) (hg' x)).tendsto.comp (hgz x)).add (hbφ.mul
              (tendsto_finsetSum _ fun y _ =>
                ((((hreg x).2 y (g' x) (hg' x)).tendsto.comp (hgz x))).mul (hhz y)))
          have := tendsto_nhds_unique hL (hR.congr fun n => (heqn _ _).symm)
          rw [one_mul] at this
          linarith
        · have hL : Tendsto (fun n => hh (φ n) x + r (φ n)) atTop (𝓝 (h' x + ρ)) := (hhz x).add hrl
          have hR : Tendsto (fun n => M.c (x, a) +
              b (φ n) * ∑ y, (M.P (x, a) {y}).toReal * hh (φ n) y) atTop
              (𝓝 (M.c (x, a) + 1 * ∑ y, (M.P (x, a) {y}).toReal * h' y)) :=
            tendsto_const_nhds.add (hbφ.mul
              (tendsto_finsetSum _ fun y _ => tendsto_const_nhds.mul (hhz y)))
          have := le_of_tendsto_of_tendsto' hL hR fun n => hineq _ _ a ha
          rw [one_mul] at this
          linarith
      obtain ⟨ρ, h, g, hgU, hρ, hh0, hE⟩ := hacoe
      let f : StationaryPolicy M := ⟨g, measurable_of_countable g, hgU⟩
      -- P5: verification
      have hver : ∀ μ : Measure S, IsProbabilityMeasure μ → avgCostμ M f.toPolicy μ ≤ ENNReal.ofReal ρ ∧ ∀ π : Policy M,
          ENNReal.ofReal ρ ≤ avgCostμ M π μ := by
        have hlpm : ∀ t, Measurable (lastPair (S := S) (A := A) t) := fun t => measurable_pi_apply _
        have hstep : ∀ (π : Policy M) t, stepKernel M π t =
            (M.P.comap (lastPair t) (hlpm t)) ⊗ₖ ((π.rule (t + 1)).comap
              (fun p => (histFin t p.1, p.2))
              (((measurable_histFin t).comp measurable_fst).prodMk measurable_snd)) := fun _ _ => rfl
        have hAS : ∀ (π : Policy M) (Q : S → Set A), (∀ x, MeasurableSet (Q x)) →
            (∀ t hist, π.rule t hist (Q hist.2)ᶜ = 0) → ∀ μ : Measure S, IsProbabilityMeasure μ →
            ∀ t, ∀ᵐ ω ∂pathLaw M π μ, (ω t).2 ∈ Q (ω t).1 := by
          intro π Q hQ hπ μ hμ t
          have hE : MeasurableSet {z : S × A | z.2 ∈ Q z.1} := by
            have : {z : S × A | z.2 ∈ Q z.1} = ⋃ x, ({x} : Set S) ×ˢ Q x := by
              ext z; simp
            rw [this]; exact MeasurableSet.iUnion fun x => (measurableSet_singleton x).prod (hQ x)
          rw [ae_iff]
          cases t with
          | zero =>
            have hmap : (pathLaw M π μ).map (fun ω => ω 0) = initKernel π ∘ₘ μ := by
              unfold pathLaw Kernel.trajMeasure
              have h1 : (fun ω : ℕ → S × A => ω 0) =
                  (fun x : (Π i : Finset.Iic 0, S × A) => x ⟨0, by simp⟩) ∘ Preorder.frestrictLe 0 := rfl
              rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_comp _ _ (by fun_prop),
                Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
                Measure.map_map (by fun_prop) (by fun_prop)]
              have : ((fun x : (Π i : Finset.Iic 0, S × A) => x ⟨0, by simp⟩) ∘
                (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 => S × A)).symm) = id := by
                funext z; rfl
              rw [this, Measure.map_id]
            have : (pathLaw M π μ) {ω | ¬ (ω 0).2 ∈ Q (ω 0).1} =
                ((pathLaw M π μ).map (fun ω => ω 0)) {z | z.2 ∈ Q z.1}ᶜ := by
              rw [Measure.map_apply (by fun_prop) hE.compl]; rfl
            rw [this, hmap, Measure.bind_apply hE.compl (Kernel.aemeasurable _)]
            have h0 : ∀ x, initKernel π x {z : S × A | z.2 ∈ Q z.1}ᶜ = 0 := by
              intro x
              unfold initKernel
              rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod,
                Measure.map_apply measurable_prodMk_left hE.compl, Kernel.comap_apply]
              have := hπ 0 ((fun j : Fin 0 => j.elim0), x)
              convert this using 2
              ext; simp
            simp [h0]
          | succ t =>
            have : IsMarkovKernel (initKernel π) := by unfold initKernel; infer_instance
            have hcp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
              (X := fun _ => S × A) (μ₀ := ⇑(initKernel π) ∘ₘ μ) (κ := stepKernel M π) (a := t)
            have : (pathLaw M π μ) {ω | ¬ (ω (t+1)).2 ∈ Q (ω (t+1)).1} =
                ((pathLaw M π μ).map (fun ω => (Preorder.frestrictLe t ω, ω (t+1))))
                  (Set.univ ×ˢ {z : S × A | z.2 ∈ Q z.1}ᶜ) := by
              rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ.prod hE.compl)]
              congr 1; ext ω; simp
            rw [this]
            unfold pathLaw
            rw [← hcp, Measure.compProd_apply (MeasurableSet.univ.prod hE.compl)]
            have h0 : ∀ hst, stepKernel M π t hst {z : S × A | z.2 ∈ Q z.1}ᶜ = 0 := by
              intro hst
              rw [hstep, Kernel.compProd_apply hE.compl]
              simp
              exact (lintegral_congr fun b => hπ (t+1) (histFin t hst, b)).trans lintegral_zero
            have : ∀ hst : (Π _ : Finset.Iic t, S × A), (Prod.mk hst ⁻¹' (Set.univ ×ˢ {z : S × A | z.2 ∈ Q z.1}ᶜ)) =
                {z : S × A | z.2 ∈ Q z.1}ᶜ := by intro hst; ext; simp
            simp only [this, h0, lintegral_zero]
        have hstepI : ∀ (π : Policy M) (μ : Measure S), IsProbabilityMeasure μ →
            ∀ (F : S → ℝ≥0∞) t, ∫⁻ ω, F (ω (t+1)).1 ∂pathLaw M π μ =
              ∫⁻ ω, ∑ y, M.P (ω t) {y} * F y ∂pathLaw M π μ := by
          intro π μ hμ F t
          have : IsMarkovKernel (initKernel π) := by unfold initKernel; infer_instance
          have hcp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
              (X := fun _ => S × A) (μ₀ := ⇑(initKernel π) ∘ₘ μ) (κ := stepKernel M π) (a := t)
          have hFm : Measurable F := measurable_of_countable F
          have e1 : ∫⁻ ω, F (ω (t+1)).1 ∂pathLaw M π μ = ∫⁻ p, F p.2.1 ∂((pathLaw M π μ).map
              (fun ω => (Preorder.frestrictLe t ω, ω (t+1)))) := by
            rw [lintegral_map (f := fun p : (Π _ : Finset.Iic t, S × A) × (S × A) => F p.2.1)
              (by fun_prop) (by fun_prop)]
          have hsm : Measurable (fun hst : (Π _ : Finset.Iic t, S × A) =>
              ∑ y, M.P (lastPair t hst) {y} * F y) := by
            refine Finset.measurable_sum _ fun y _ => ?_
            exact ((Kernel.measurable_coe _ (measurableSet_singleton y)).comp (hlpm t)).mul_const _
          rw [e1]; unfold pathLaw; rw [← hcp,
            Measure.lintegral_compProd (f := fun p : (Π _ : Finset.Iic t, S × A) × (S × A) => F p.2.1)
              (by fun_prop)]
          have e2 : ∀ hst, ∫⁻ z, F z.1 ∂stepKernel M π t hst = ∑ y, M.P (lastPair t hst) {y} * F y := by
            intro hst
            rw [hstep, Kernel.lintegral_compProd _ _ _ (f := fun z : S × A => F z.1) (by fun_prop)]
            simp [lintegral_fintype, mul_comm]
          simp_rw [e2]
          rw [lintegral_map hsm (by fun_prop)]
          rfl
        have hconv : ∀ z : S × A, z.2 ∈ M.U z.1 → ENNReal.ofReal (M.c z) +
            ∑ y, M.P z {y} * ENNReal.ofReal (h y) =
            ENNReal.ofReal (M.c z + ∑ y, (M.P z {y}).toReal * h y) := by
          intro z hz
          rw [ENNReal.ofReal_add (M.c_nonneg z.1 z.2 hz)
            (Finset.sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (hh0 y)),
            ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg ENNReal.toReal_nonneg (hh0 y))]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        have hG : ∀ z : S × A, z.2 ∈ M.U z.1 → ENNReal.ofReal ρ + ENNReal.ofReal (h z.1) ≤
            ENNReal.ofReal (M.c z) + ∑ y, M.P z {y} * ENNReal.ofReal (h y) := by
          intro z hz
          rw [hconv z hz, ← ENNReal.ofReal_add hρ (hh0 _)]
          exact ENNReal.ofReal_le_ofReal ((hE z.1).2 z.2 hz)
        have hGf : ∀ z : S × A, z.2 = g z.1 → ENNReal.ofReal ρ + ENNReal.ofReal (h z.1) =
            ENNReal.ofReal (M.c z) + ∑ y, M.P z {y} * ENNReal.ofReal (h y) := by
          intro z hz
          obtain ⟨x, a⟩ := z
          simp only at hz; subst hz
          rw [hconv _ (hgU x), ← ENNReal.ofReal_add hρ (hh0 _)]
          exact congrArg ENNReal.ofReal (hE x).1
        have hcm : Measurable (fun z : S × A => ENNReal.ofReal (M.c z)) :=
          ENNReal.measurable_ofReal.comp M.c_meas
        have hhm : Measurable (fun x : S => ENNReal.ofReal (h x)) := measurable_of_countable _
        have hPm : Measurable (fun z : S × A => ∑ y, M.P z {y} * ENNReal.ofReal (h y)) :=
          Finset.measurable_sum _ fun y _ => (Kernel.measurable_coe _ (measurableSet_singleton y)).mul_const _
        set Hm : ℝ≥0∞ := ENNReal.ofReal (∑ x, h x) with hHm
        -- one-step inequality and its summed form
        have hsum : ∀ (π : Policy M) (μ : Measure S), IsProbabilityMeasure μ →
            (∀ t, ∀ᵐ ω ∂pathLaw M π μ, (ω t).2 ∈ M.U (ω t).1) →
            (∀ N : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal ρ ≤ costNμ M π N μ + Hm) ∧
            ((∀ t, ∀ᵐ ω ∂pathLaw M π μ, (ω t).2 = g (ω t).1) →
              ∀ N : ℕ, costNμ M π N μ ≤ (N : ℝ≥0∞) * ENNReal.ofReal ρ + Hm) := by
          intro π μ hμ hadm
          have hL : IsProbabilityMeasure (pathLaw M π μ) := by
            have : IsMarkovKernel (initKernel π) := by unfold initKernel; infer_instance
            unfold pathLaw; infer_instance
          let e : ℕ → ℝ≥0∞ := fun t => ∫⁻ ω, ENNReal.ofReal (M.c (ω t)) ∂(pathLaw M π μ)
          let H : ℕ → ℝ≥0∞ := fun t => ∫⁻ ω, ENNReal.ofReal (h (ω t).1) ∂(pathLaw M π μ)
          have hct : ∀ t, Measurable (fun ω : ℕ → S × A => ENNReal.ofReal (M.c (ω t))) :=
            fun t => hcm.comp (measurable_pi_apply t)
          have hcost : ∀ N, costNμ M π N μ = ∑ t ∈ Finset.range N, e t := by
            intro N
            unfold costNμ
            exact lintegral_finsetSum _ fun t _ => hcm.comp (measurable_pi_apply t)
          have hstep1 : ∀ t, e t + H (t+1) =
              ∫⁻ ω, (ENNReal.ofReal (M.c (ω t)) + ∑ y, M.P (ω t) {y} * ENNReal.ofReal (h y)) ∂(pathLaw M π μ) := by
            intro t
            simp only [e, H]
            have h1 := hstepI π μ hμ (fun x => ENNReal.ofReal (h x)) t
            rw [h1, lintegral_add_left (hct t)]
          have hstep0 : ∀ t, ENNReal.ofReal ρ + H t =
              ∫⁻ ω, (ENNReal.ofReal ρ + ENNReal.ofReal (h (ω t).1)) ∂(pathLaw M π μ) := by
            intro t
            rw [lintegral_add_left measurable_const]
            simp [H]
          have hHle : ∀ t, H t ≤ Hm := by
            intro t
            calc H t ≤ ∫⁻ _ω, Hm ∂(pathLaw M π μ) := lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
                    (Finset.single_le_sum (f := h) (fun x _ => hh0 x) (Finset.mem_univ _))
              _ = Hm := by simp
          refine ⟨fun N => ?_, fun hdet N => ?_⟩
          · have key : ∀ N : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal ρ + H 0 ≤
                ∑ t ∈ Finset.range N, e t + H N := by
              intro N
              induction N with
              | zero => simp
              | succ n ih =>
                have h1 : ENNReal.ofReal ρ + H n ≤ e n + H (n+1) := by
                  rw [hstep0, hstep1]
                  exact lintegral_mono_ae ((hadm n).mono fun ω hω => hG _ hω)
                calc ((n+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ρ + H 0
                    = ((n : ℝ≥0∞) * ENNReal.ofReal ρ + H 0) + ENNReal.ofReal ρ := by
                      push_cast; ring
                  _ ≤ (∑ t ∈ Finset.range n, e t + H n) + ENNReal.ofReal ρ := by gcongr
                  _ = ∑ t ∈ Finset.range n, e t + (ENNReal.ofReal ρ + H n) := by ring
                  _ ≤ ∑ t ∈ Finset.range n, e t + (e n + H (n+1)) := by gcongr
                  _ = ∑ t ∈ Finset.range (n+1), e t + H (n+1) := by
                      rw [Finset.sum_range_succ]; ring
            calc (N : ℝ≥0∞) * ENNReal.ofReal ρ ≤ (N : ℝ≥0∞) * ENNReal.ofReal ρ + H 0 := le_self_add
              _ ≤ ∑ t ∈ Finset.range N, e t + H N := key N
              _ ≤ costNμ M π N μ + Hm := by rw [hcost]; gcongr; exact hHle N
          · have key : ∀ N : ℕ, ∑ t ∈ Finset.range N, e t + H N =
                (N : ℝ≥0∞) * ENNReal.ofReal ρ + H 0 := by
              intro N
              induction N with
              | zero => simp
              | succ n ih =>
                have h1 : ENNReal.ofReal ρ + H n = e n + H (n+1) := by
                  rw [hstep0, hstep1]
                  exact lintegral_congr_ae ((hdet n).mono fun ω hω => hGf _ hω)
                calc ∑ t ∈ Finset.range (n+1), e t + H (n+1)
                    = ∑ t ∈ Finset.range n, e t + (e n + H (n+1)) := by
                      rw [Finset.sum_range_succ]; ring
                  _ = ∑ t ∈ Finset.range n, e t + (ENNReal.ofReal ρ + H n) := by rw [h1]
                  _ = (∑ t ∈ Finset.range n, e t + H n) + ENNReal.ofReal ρ := by ring
                  _ = ((n : ℝ≥0∞) * ENNReal.ofReal ρ + H 0) + ENNReal.ofReal ρ := by rw [ih]
                  _ = ((n+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ρ + H 0 := by push_cast; ring
            calc costNμ M π N μ = ∑ t ∈ Finset.range N, e t := hcost N
              _ ≤ ∑ t ∈ Finset.range N, e t + H N := le_self_add
              _ = (N : ℝ≥0∞) * ENNReal.ofReal ρ + H 0 := key N
              _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal ρ + Hm := by gcongr; exact hHle 0
        intro μ hμ
        have hUπ : ∀ π : Policy M, ∀ t, ∀ᵐ ω ∂pathLaw M π μ, (ω t).2 ∈ M.U (ω t).1 :=
          fun π => hAS π M.U M.measurableSet_U π.adm μ hμ
        have hfdet : ∀ t, ∀ᵐ ω ∂pathLaw M f.toPolicy μ, (ω t).2 = g (ω t).1 := by
          intro t
          have := hAS f.toPolicy (fun x => {g x}) (fun x => measurableSet_singleton _) ?_ μ hμ t
          · simpa using this
          · intro t hist
            simp only [StationaryPolicy.toPolicy]
            rw [Kernel.deterministic_apply' _ _ (measurableSet_singleton _).compl]
            simp [f]
        have hinv : ∀ N : ℕ, 1 ≤ N → (N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) = 1 := fun N hN =>
          ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : N ≠ 0)) (ENNReal.natCast_ne_top N)
        have htend : Tendsto (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * Hm) atTop (𝓝 0) := by
          simpa using ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero
            (Or.inr (ENNReal.ofReal_ne_top : Hm ≠ ∞))
        constructor
        · unfold avgCostμ
          have hb := (hsum f.toPolicy μ hμ (hUπ _)).2 hfdet
          calc limsup (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * costNμ M f.toPolicy N μ) atTop
              ≤ limsup (fun N : ℕ => ENNReal.ofReal ρ + (N : ℝ≥0∞)⁻¹ * Hm) atTop := by
                refine limsup_le_limsup ?_
                filter_upwards [eventually_ge_atTop 1] with N hN
                calc (N : ℝ≥0∞)⁻¹ * costNμ M f.toPolicy N μ
                    ≤ (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * ENNReal.ofReal ρ + Hm) := by
                      gcongr; exact hb N
                  _ = _ := by rw [mul_add, ← mul_assoc, hinv N hN, one_mul]
            _ = ENNReal.ofReal ρ := by
                have := (tendsto_const_nhds (x := ENNReal.ofReal ρ)).add htend
                simp only [add_zero] at this
                exact this.limsup_eq
        · intro π
          unfold avgCostμ
          have hb := (hsum π μ hμ (hUπ _)).1
          calc ENNReal.ofReal ρ
              = limsup (fun N : ℕ => ENNReal.ofReal ρ - (N : ℝ≥0∞)⁻¹ * Hm) atTop := by
                have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ENNReal.ofReal ρ)) htend
                  (Or.inl ENNReal.ofReal_ne_top)
                simp only [tsub_zero] at this
                exact this.limsup_eq.symm
            _ ≤ _ := by
                refine limsup_le_limsup ?_
                filter_upwards [eventually_ge_atTop 1] with N hN
                rw [tsub_le_iff_right]
                calc ENNReal.ofReal ρ = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * ENNReal.ofReal ρ) := by
                      rw [← mul_assoc, hinv N hN, one_mul]
                  _ ≤ (N : ℝ≥0∞)⁻¹ * (costNμ M π N μ + Hm) := by gcongr; exact hb N
                  _ = _ := mul_add _ _ _
      refine ⟨f, fun ε hε μ hμ => ?_⟩
      obtain ⟨h1, h2⟩ := hver μ hμ
      calc avgCostμ M f.toPolicy μ ≤ ENNReal.ofReal ρ := h1
        _ ≤ optAvgμ M μ := le_iInf h2
        _ ≤ optAvgμ M μ + ENNReal.ofReal ε := le_self_add
