-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem64
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:19:14.618538+00:00
-- url     : https://prove2.me/submissions/5b663c6c-cd3d-4511-bca0-57cb93e9d1ab

import Mathlib
import Definitions.hex_04.hex_f9.Def_DiscountedDP_Stationary_Model
import Definitions.hex_6d.hex_4d.Def_DiscountedDP_Stationary_Return
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_65.hex_fd.Def_NegativeDP_EssFinite_Supplement_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan Problem I T Ta U optReturn IsOptimal IsBM supNorm stationary IsGenerated IsGeneratedPlan)

open NegativeDP
open NegativeDP.EssFinite
open NegativeDP.EssFinite.Supplement

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Theorem 6.4 (p. 883), discounted case: if `π* ∈ G(π̂)` attains
`sup {I(π) | π ∈ G(π̂)}`, then `I(f^(∞)) = I(π*)`, where `f` is the first rule of `π*`.
The negative case is the published `NegativeDP.OptEq.theorem64`. -/
theorem solution (P : Problem S A) (πhat πstar : MarkovPlan S A)
    (hstar : IsGeneratedPlan πhat πstar)
    (hopt : ∀ s, I P πstar.toPlan s =
      ⨆ π : {π : MarkovPlan S A // IsGeneratedPlan πhat π}, I P π.1.toPlan s) :
    ∀ s, I P (stationary (πstar 0)).toPlan s = I P πstar.toPlan s := by
      classical
      obtain ⟨Cr, hCr⟩ := P.r_bounded
      haveI : IsMarkovKernel P.q := P.q_markov
      have hβ0 := P.β_nonneg
      have hβ1 := P.β_lt_one
      have hCr0 : 0 ≤ Cr := le_trans (abs_nonneg _) (hCr (Classical.arbitrary _))
      obtain ⟨K, hK, hKm⟩ : ∃ K : {g : S → A // Measurable g} → Kernel S S,
          (∀ f x, K f x = P.q (x, f.1 x)) ∧ ∀ f, IsMarkovKernel (K f) :=
        ⟨fun f => P.q.comap (fun x => (x, f.1 x)) (measurable_id.prodMk f.2),
         fun f x => Kernel.comap_apply _ _ _, fun f => by infer_instance⟩
      obtain ⟨M, hM0, hMs⟩ : ∃ M : MarkovPlan S A → ℕ → Kernel S S,
          (∀ π, M π 0 = Kernel.id) ∧ ∀ π n, M π (n+1) = K (π n) ∘ₖ M π n :=
        ⟨fun π n => Nat.rec Kernel.id (fun k Mk => K (π k) ∘ₖ Mk) n, fun _ => rfl, fun _ _ => rfl⟩
      have hMm : ∀ π n, IsMarkovKernel (M π n) := by
        intro π n; induction n with
        | zero => rw [hM0]; infer_instance
        | succ n ih => rw [hMs]; haveI := hKm (π n); infer_instance
      obtain ⟨g, hg⟩ : ∃ g : {g : S → A // Measurable g} → S → ℝ,
          ∀ f x, g f x = ∫ y, P.r (x, f.1 x, y) ∂P.q (x, f.1 x) := ⟨_, fun _ _ => rfl⟩
      have hgm : ∀ f, Measurable (g f) := by
        intro f
        have hF : StronglyMeasurable (fun p : S × S => P.r (p.1, f.1 p.1, p.2)) := by
          apply Measurable.stronglyMeasurable
          exact P.r_measurable.comp (measurable_fst.prodMk ((f.2.comp measurable_fst).prodMk
            measurable_snd))
        have := (hF.integral_kernel_prod_right' (κ := K f)).measurable
        have e : g f = fun x => ∫ y, P.r (x, f.1 x, y) ∂K f x := by
          funext x; rw [hg, hK]
        rw [e]; exact this
      have hgb : ∀ f x, |g f x| ≤ Cr := by
        intro f x
        rw [hg]
        have := norm_integral_le_of_norm_le_const (μ := P.q (x, f.1 x))
          (f := fun y => P.r (x, f.1 x, y)) (C := Cr)
          (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hCr _)
        simpa using this
      have hnkapp : ∀ n (h : Hist S A n) (a : A),
          DiscountedDP.Stationary.nextKernel P n (h, a) = P.q (h.2, a) := by
        intro n h a
        unfold DiscountedDP.Stationary.nextKernel
        rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
      have hnk : ∀ n, IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := fun n => by
        unfold DiscountedDP.Stationary.nextKernel; infer_instance
      have hκ : ∀ (π : MarkovPlan S A) n (h : Hist S A n),
          π.toPlan.κ n h = Measure.dirac ((π n).1 h.2) := fun π n h => by
        simp [DiscountedDP.Stationary.MarkovPlan.toPlan, Kernel.deterministic_apply]
      have hprob : ∀ (π : MarkovPlan S A) s n,
          IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P π.toPlan s n) := by
        intro π s n; induction n with
        | zero => rw [DiscountedDP.Stationary.historyLaw]; exact Measure.dirac.isProbabilityMeasure
        | succ n ih =>
          haveI := ih
          haveI := π.toPlan.κ_markov n
          haveI := hnk n
          rw [DiscountedDP.Stationary.historyLaw]
          exact Measure.isProbabilityMeasure_map (by fun_prop)
      have hsndm : ∀ n, Measurable (fun h : Hist S A n => h.2) := fun n => measurable_snd
      have hmarg : ∀ (π : MarkovPlan S A) s n,
          (DiscountedDP.Stationary.historyLaw P π.toPlan s n).map (fun h : Hist S A n => h.2) =
            M π n s := by
        intro π s n
        induction n with
        | zero =>
          rw [DiscountedDP.Stationary.historyLaw, hM0, Kernel.id_apply]
          exact Measure.map_dirac' (hsndm 0) _
        | succ n ih =>
          haveI := hprob π s n
          haveI := hnk n
          haveI := π.toPlan.κ_markov n
          rw [hMs, Kernel.comp_apply, ← ih]
          ext B hB
          have happ : Measurable (fun x : (Hist S A n × A) × S =>
              ((((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S × A)
                (Fin.last n)).symm ((x.1.1.2, x.1.2), x.1.1.1), x.2) : Hist S A (n+1)))) := by
            fun_prop
          have e1 : (DiscountedDP.Stationary.historyLaw P π.toPlan s (n+1)).map
                (fun h : Hist S A (n+1) => h.2) =
              (((DiscountedDP.Stationary.historyLaw P π.toPlan s n) ⊗ₘ π.toPlan.κ n) ⊗ₘ
                DiscountedDP.Stationary.nextKernel P n).snd := by
            rw [DiscountedDP.Stationary.historyLaw, Measure.map_map (hsndm _) happ]
            rfl
          rw [e1, Measure.snd_compProd, Measure.bind_apply hB (Kernel.aemeasurable _),
            Measure.bind_apply hB (Kernel.aemeasurable _),
            Measure.lintegral_compProd (Kernel.measurable_coe _ hB),
            lintegral_map (Kernel.measurable_coe _ hB) (hsndm n)]
          refine lintegral_congr fun h => ?_
          rw [hκ, lintegral_dirac, hnkapp, hK]
      have hstage : ∀ (π : MarkovPlan S A) s n,
          DiscountedDP.Stationary.stageReward P π.toPlan s n = ∫ x, g (π n) x ∂(M π n s) := by
        intro π s n
        haveI := hprob π s n
        haveI := hnk n
        haveI := π.toPlan.κ_markov n
        rw [← hmarg, integral_map (hsndm n).aemeasurable (hgm _).aestronglyMeasurable]
        have hG1 : Integrable (fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2))
            (((DiscountedDP.Stationary.historyLaw P π.toPlan s n) ⊗ₘ π.toPlan.κ n) ⊗ₘ
                DiscountedDP.Stationary.nextKernel P n) := by
          refine Integrable.of_bound (P.r_measurable.comp (by fun_prop)).aestronglyMeasurable Cr
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs]; exact hCr _
        have hG2m : StronglyMeasurable (fun ha : Hist S A n × A =>
            ∫ y, P.r (ha.1.2, ha.2, y) ∂DiscountedDP.Stationary.nextKernel P n ha) := by
          have : StronglyMeasurable (fun p : (Hist S A n × A) × S => P.r (p.1.1.2, p.1.2, p.2)) :=
            (P.r_measurable.comp (by fun_prop)).stronglyMeasurable
          exact this.integral_kernel_prod_right'
        have hG2 : Integrable (fun ha : Hist S A n × A =>
            ∫ y, P.r (ha.1.2, ha.2, y) ∂DiscountedDP.Stationary.nextKernel P n ha)
            ((DiscountedDP.Stationary.historyLaw P π.toPlan s n) ⊗ₘ π.toPlan.κ n) := by
          refine Integrable.of_bound hG2m.aestronglyMeasurable Cr (Eventually.of_forall fun x => ?_)
          have := norm_integral_le_of_norm_le_const
            (μ := DiscountedDP.Stationary.nextKernel P n x)
            (f := fun y => P.r (x.1.2, x.2, y)) (C := Cr)
            (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hCr _)
          simpa using this
        have hst : DiscountedDP.Stationary.stageLaw P π.toPlan s n =
            ((DiscountedDP.Stationary.historyLaw P π.toPlan s n) ⊗ₘ π.toPlan.κ n) ⊗ₘ
              DiscountedDP.Stationary.nextKernel P n := rfl
        unfold DiscountedDP.Stationary.stageReward
        rw [hst, Measure.integral_compProd hG1, Measure.integral_compProd hG2]
        refine integral_congr_ae (Eventually.of_forall fun h => ?_)
        simp only
        rw [hκ, integral_dirac, hnkapp, hg]
      have hI : ∀ (π : MarkovPlan S A) s,
          I P π.toPlan s = ∑' n, P.β ^ n * ∫ x, g (π n) x ∂(M π n s) := by
        intro π s
        simp only [DiscountedDP.Stationary.I, hstage]
      have hgI : ∀ f (μ : Measure S) [IsFiniteMeasure μ], Integrable (g f) μ := by
        intro f μ _
        refine Integrable.of_bound (hgm f).aestronglyMeasurable Cr (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs]; exact hgb f x
      have hint_b : ∀ (π : MarkovPlan S A) n s, |∫ x, g (π n) x ∂(M π n s)| ≤ Cr := by
        intro π n s
        haveI := hMm π n
        have := norm_integral_le_of_norm_le_const (μ := M π n s) (f := g (π n)) (C := Cr)
          (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hgb _ _)
        simpa using this
      have hint_m : ∀ (π : MarkovPlan S A) n, Measurable (fun s => ∫ x, g (π n) x ∂(M π n s)) := by
        intro π n
        haveI := hMm π n
        have : StronglyMeasurable (fun p : S × S => g (π n) p.2) :=
          ((hgm _).comp measurable_snd).stronglyMeasurable
        exact (this.integral_kernel_prod_right' (κ := M π n)).measurable
      have hsum : ∀ (π : MarkovPlan S A) s,
          Summable (fun n => P.β ^ n * ∫ x, g (π n) x ∂(M π n s)) := by
        intro π s
        refine Summable.of_norm_bounded (g := fun j => Cr * P.β ^ j)
          ((summable_geometric_of_lt_one hβ0 hβ1).mul_left Cr) (fun j => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 j), mul_comm]
        exact mul_le_mul_of_nonneg_right (hint_b π j s) (pow_nonneg hβ0 j)
      have hIb : ∀ (π : MarkovPlan S A) s, |I P π.toPlan s| ≤ Cr / (1 - P.β) := by
        intro π s
        rw [hI]
        have h1 := norm_tsum_le_tsum_norm (hsum π s).norm
        have h2 : ∑' n, ‖P.β ^ n * ∫ x, g (π n) x ∂(M π n s)‖ ≤ ∑' n, Cr * P.β ^ n := by
          refine Summable.tsum_le_tsum (fun j => ?_) (hsum π s).norm
            ((summable_geometric_of_lt_one hβ0 hβ1).mul_left Cr)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 j), mul_comm]
          exact mul_le_mul_of_nonneg_right (hint_b π j s) (pow_nonneg hβ0 j)
        rw [tsum_mul_left, tsum_geometric_of_lt_one hβ0 hβ1] at h2
        rw [Real.norm_eq_abs] at h1
        calc _ ≤ _ := h1
          _ ≤ _ := h2
          _ = Cr / (1 - P.β) := by rw [div_eq_mul_inv]
      have hIm : ∀ (π : MarkovPlan S A), Measurable (I P π.toPlan) := by
        intro π
        have e : I P π.toPlan = fun s => ∑' n, P.β ^ n * ∫ x, g (π n) x ∂(M π n s) := funext (hI π)
        rw [e]
        refine measurable_of_tendsto_metrizable
          (f := fun N s => ∑ n ∈ Finset.range N, P.β ^ n * ∫ x, g (π n) x ∂(M π n s))
          (fun N => Finset.measurable_sum _ (fun n _ => measurable_const.mul (hint_m π n)))
          (tendsto_pi_nhds.2 fun s => (hsum π s).hasSum.tendsto_sum_nat)
      have hcons : ∀ f (π : MarkovPlan S A) n,
          M (DiscountedDP.Stationary.MarkovPlan.cons f π) (n+1) = M π n ∘ₖ K f := by
        intro f π n
        induction n with
        | zero =>
          rw [hMs, hM0, hM0, Kernel.comp_id, Kernel.id_comp]
          simp [DiscountedDP.Stationary.MarkovPlan.cons]
        | succ n ih =>
          rw [hMs, ih, hMs, Kernel.comp_assoc]
          simp [DiscountedDP.Stationary.MarkovPlan.cons]
      have hbdI : ∀ (π : MarkovPlan S A) (μ : Measure S) [IsFiniteMeasure μ],
          Integrable (I P π.toPlan) μ := by
        intro π μ _
        refine Integrable.of_bound (hIm π).aestronglyMeasurable (Cr / (1 - P.β))
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs]; exact hIb π x
      have hrI : ∀ (f : {g : S → A // Measurable g}) s, Integrable (fun t => P.r (s, f.1 s, t)) (P.q (s, f.1 s)) := by
        intro f s
        refine Integrable.of_bound
          (P.r_measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          Cr (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs]; exact hCr _
      have hprefix : ∀ (f : {g : S → A // Measurable g}) (π : MarkovPlan S A) s,
          I P (DiscountedDP.Stationary.MarkovPlan.cons f π).toPlan s = T P f (I P π.toPlan) s := by
        intro f π s
        haveI := hKm f
        have h0 : DiscountedDP.Stationary.MarkovPlan.cons f π 0 = f := by
          simp [DiscountedDP.Stationary.MarkovPlan.cons]
        have hs : ∀ n, DiscountedDP.Stationary.MarkovPlan.cons f π (n+1) = π n := fun n => by
          simp [DiscountedDP.Stationary.MarkovPlan.cons]
        rw [hI, (hsum _ s).tsum_eq_zero_add]
        have e0 : P.β ^ 0 * ∫ x, g (DiscountedDP.Stationary.MarkovPlan.cons f π 0) x
            ∂(M (DiscountedDP.Stationary.MarkovPlan.cons f π) 0 s) = g f s := by
          rw [h0, hM0, Kernel.id_apply, integral_dirac, pow_zero, one_mul]
        have e1 : ∀ n, P.β ^ (n+1) * ∫ x, g (DiscountedDP.Stationary.MarkovPlan.cons f π (n+1)) x
            ∂(M (DiscountedDP.Stationary.MarkovPlan.cons f π) (n+1) s) =
            P.β * ∫ t, P.β ^ n * ∫ x, g (π n) x ∂(M π n t) ∂(P.q (s, f.1 s)) := by
          intro n
          haveI := hMm π n
          rw [hs, hcons, Kernel.integral_comp (hgI _ _), hK, integral_const_mul, pow_succ]; ring
        have hFint : ∀ n, Integrable (fun t => P.β ^ n * ∫ x, g (π n) x ∂(M π n t))
            (P.q (s, f.1 s)) := by
          intro n
          refine Integrable.of_bound (measurable_const.mul (hint_m π n)).aestronglyMeasurable
            (P.β ^ n * Cr) (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 n)]
          exact mul_le_mul_of_nonneg_left (hint_b π n x) (pow_nonneg hβ0 n)
        have hFsum : Summable (fun n => ∫ t, ‖P.β ^ n * ∫ x, g (π n) x ∂(M π n t)‖
            ∂(P.q (s, f.1 s))) := by
          refine Summable.of_norm_bounded (g := fun j => Cr * P.β ^ j)
            ((summable_geometric_of_lt_one hβ0 hβ1).mul_left Cr) (fun j => ?_)
          have := norm_integral_le_of_norm_le_const (μ := P.q (s, f.1 s))
            (f := fun t => ‖P.β ^ j * ∫ x, g (π j) x ∂(M π j t)‖) (C := Cr * P.β ^ j)
            (Eventually.of_forall fun y => by
              rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 j), mul_comm]
              exact mul_le_mul_of_nonneg_right (hint_b π j y) (pow_nonneg hβ0 j))
          simpa using this
        rw [e0, tsum_congr e1, tsum_mul_left,
          integral_tsum_of_summable_integral_norm (F := fun n t => P.β ^ n * ∫ x, g (π n) x ∂(M π n t))
            hFint hFsum]
        unfold T
        rw [integral_add (hrI f s) ((hbdI π _).const_mul _), integral_const_mul, ← hg]
        congr 2
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only
        rw [hI]
      have hTdiff : ∀ (f : {g : S → A // Measurable g}) (u w : S → ℝ), Measurable u → Measurable w →
          (∃ C, ∀ t, |u t| ≤ C) → (∃ C, ∀ t, |w t| ≤ C) → ∀ s,
          T P f u s - T P f w s = P.β * ∫ t, (u t - w t) ∂P.q (s, f.1 s) := by
        intro f u w hu hw ⟨Cu, hCu⟩ ⟨Cw, hCw⟩ s
        have hiu : Integrable u (P.q (s, f.1 s)) := Integrable.of_bound hu.aestronglyMeasurable Cu
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hCu x)
        have hiw : Integrable w (P.q (s, f.1 s)) := Integrable.of_bound hw.aestronglyMeasurable Cw
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hCw x)
        have hA : Integrable (fun t => P.r (s, f.1 s, t) + P.β * u t) (P.q (s, f.1 s)) :=
          (hrI f s).add (hiu.const_mul _)
        have hB : Integrable (fun t => P.r (s, f.1 s, t) + P.β * w t) (P.q (s, f.1 s)) :=
          (hrI f s).add (hiw.const_mul _)
        unfold T
        rw [← integral_sub hA hB, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only
        ring
      have hle : ∀ π : MarkovPlan S A, IsGeneratedPlan πhat π → ∀ s,
          I P π.toPlan s ≤ I P πstar.toPlan s := by
        intro π hπ s
        rw [hopt s]
        exact le_ciSup (f := fun π : {π : MarkovPlan S A // IsGeneratedPlan πhat π} => I P π.1.toPlan s)
          ⟨Cr / (1 - P.β), by rintro _ ⟨π, rfl⟩; exact (abs_le.1 (hIb π.1 s)).2⟩ ⟨π, hπ⟩
      have hBd : ∀ π : MarkovPlan S A, ∃ C, ∀ t, |I P π.toPlan t| ≤ C := fun π => ⟨_, hIb π⟩
      set f0 := πstar 0 with hf0
      let sh : MarkovPlan S A := fun n => πstar (n+1)
      have hcs : DiscountedDP.Stationary.MarkovPlan.cons f0 sh = πstar := by
        funext n; cases n <;> simp [DiscountedDP.Stationary.MarkovPlan.cons, sh, hf0]
      have hgsh : IsGeneratedPlan πhat sh := fun n => hstar (n+1)
      have hgc : IsGeneratedPlan πhat (DiscountedDP.Stationary.MarkovPlan.cons f0 πstar) := by
        intro n; cases n with
        | zero => simpa [DiscountedDP.Stationary.MarkovPlan.cons, hf0] using hstar 0
        | succ n => simpa [DiscountedDP.Stationary.MarkovPlan.cons] using hstar n
      have hfix : ∀ s, T P f0 (I P πstar.toPlan) s = I P πstar.toPlan s := by
        intro s
        apply le_antisymm
        · rw [← hprefix]; exact hle _ hgc s
        · have h1 : I P πstar.toPlan s = T P f0 (I P sh.toPlan) s := by
            rw [← hprefix, hcs]
          have h2 := hTdiff f0 (I P sh.toPlan) (I P πstar.toPlan) (hIm _) (hIm _) (hBd _) (hBd _) s
          have h3 : ∫ t, (I P sh.toPlan t - I P πstar.toPlan t) ∂P.q (s, f0.1 s) ≤ 0 :=
            integral_nonpos fun t => sub_nonpos.2 (hle sh hgsh t)
          have h4 := mul_nonpos_of_nonneg_of_nonpos hβ0 h3
          linarith
      have hstat : DiscountedDP.Stationary.MarkovPlan.cons f0 (stationary f0) = stationary f0 := by
        funext n; cases n <;> simp [DiscountedDP.Stationary.MarkovPlan.cons, stationary]
      have hwfix : ∀ s, T P f0 (I P (stationary f0).toPlan) s = I P (stationary f0).toPlan s := by
        intro s; rw [← hprefix, hstat]
      have hD : ∀ n s, |I P πstar.toPlan s - I P (stationary f0).toPlan s| ≤
          P.β ^ n * (2 * (Cr / (1 - P.β))) := by
        intro n
        induction n with
        | zero =>
          intro s
          have := hIb πstar s
          have := hIb (stationary f0) s
          rw [pow_zero, one_mul]
          calc _ ≤ |I P πstar.toPlan s| + |I P (stationary f0).toPlan s| := abs_sub _ _
            _ ≤ _ := by linarith
        | succ n ih =>
          intro s
          have h2 := hTdiff f0 (I P πstar.toPlan) (I P (stationary f0).toPlan) (hIm _) (hIm _)
            (hBd _) (hBd _) s
          rw [hfix, hwfix] at h2
          rw [h2, abs_mul, abs_of_nonneg hβ0, pow_succ]
          have := norm_integral_le_of_norm_le_const (μ := P.q (s, f0.1 s))
            (f := fun t => I P πstar.toPlan t - I P (stationary f0).toPlan t)
            (C := P.β ^ n * (2 * (Cr / (1 - P.β))))
            (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact ih y)
          simp only [Real.norm_eq_abs, probReal_univ, mul_one] at this
          calc P.β * |∫ t, (I P πstar.toPlan t - I P (stationary f0).toPlan t) ∂P.q (s, f0.1 s)|
              ≤ P.β * (P.β ^ n * (2 * (Cr / (1 - P.β)))) := mul_le_mul_of_nonneg_left this hβ0
            _ = _ := by ring
      intro s
      have hlim : Tendsto (fun n => P.β ^ n * (2 * (Cr / (1 - P.β)))) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const (2 * (Cr / (1 - P.β)))
      have h0 := ge_of_tendsto' hlim (fun n => hD n s)
      have := abs_nonneg (I P πstar.toPlan s - I P (stationary f0).toPlan s)
      have heq : |I P πstar.toPlan s - I P (stationary f0).toPlan s| = 0 := le_antisymm h0 this
      rw [abs_eq_zero, sub_eq_zero] at heq
      exact heq.symm
