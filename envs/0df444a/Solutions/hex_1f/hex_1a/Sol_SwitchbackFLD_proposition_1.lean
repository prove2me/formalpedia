-- Prove2me | solution 1 for SwitchbackFLD.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:46:59.065561+00:00
-- url     : https://prove2.me/submissions/4c477d12-c280-4070-9878-10d5ef066cc0

import Theorems.hex_ad.hex_8d.Thm_SwitchbackFLD_three_price_average_cutoff_bias
import Theorems.hex_cc.hex_08.Thm_SwitchbackFLD_three_price_reconstruction_limit
import Definitions.hex_f0.hex_be.Def_SwitchbackFLD_CutoffDemand
import Theorems.hex_b9.hex_bc.Thm_SwitchbackFLD_lemma_2
import Theorems.hex_0b.hex_5a.Thm_SwitchbackFLD_expected_price_normalized_average
import Theorems.hex_c1.hex_64.Thm_SwitchbackFLD_geometric_horizon_limit
open SwitchbackFLD Filter Topology MeasureTheory
private theorem geosum_bound (d : ℝ) (hd : 0 < d) (hd' : d < 1) {f : ℕ → ℝ} {M : ℝ}
    (hf : ∀ k, |f k| ≤ M) : Summable (fun k => d*(1-d)^k * f k) :=
  Summable.of_norm_bounded (((summable_geometric_of_lt_one (sub_nonneg.mpr hd'.le) (sub_lt_self 1 hd)).mul_left d).mul_right M)
    (fun k => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hd.le (pow_nonneg (sub_nonneg.mpr hd'.le) _))]
                 exact mul_le_mul_of_nonneg_left (hf k) (mul_nonneg hd.le (pow_nonneg (sub_nonneg.mpr hd'.le) _)))

private theorem squeeze_param {f : ℝ → ℝ} {L : ℝ} {g h : ℝ → ℝ → ℝ} {l u : ℝ → ℝ}
    (lo : Tendsto l (𝓝[>] 0) (𝓝 L)) (hi : Tendsto u (𝓝[>] 0) (𝓝 L))
    (hl : ∀ r > 0, Tendsto (g r) (𝓝[>] 0) (𝓝 (l r)))
    (hu : ∀ r > 0, Tendsto (h r) (𝓝[>] 0) (𝓝 (u r)))
    (hb : ∀ r > 0, ∀ᶠ d in 𝓝[>] 0, g r d ≤ f d ∧ f d ≤ h r d) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (lo.eventually_const_lt ha)).exists
    filter_upwards [(hl r hr).eventually_const_lt hr', hb r hr] with d hd hb'
    exact hd.trans_le hb'.1
  · intro a ha
    obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (hi.eventually_lt_const ha)).exists
    filter_upwards [(hu r hr).eventually_lt_const hr', hb r hr] with d hd hb'
    exact hb'.2.trans_lt hd

private theorem random_sandwich (f : ℝ → ℕ → ℝ) (A B : ℝ → ℕ → ℝ) (l u : ℝ → ℝ) (L : ℝ)
    (hl : Tendsto l (𝓝[>] 0) (𝓝 L)) (hu : Tendsto u (𝓝[>] 0) (𝓝 L))
    (ha : ∀ r > 0, Tendsto (A r) atTop (𝓝 (l r))) (hb : ∀ r > 0, Tendsto (B r) atTop (𝓝 (u r)))
    (hbound : ∀ r > 0, ∀ᶠ d in 𝓝[>] 0, ∀ k, A r k ≤ f d k ∧ f d k ≤ B r k) :
    Tendsto (fun d => ∑' k : ℕ, d*(1-d)^k*f d k) (𝓝[>] 0) (𝓝 L) := by
  apply squeeze_param (g := fun r d => ∑' k, d*(1-d)^k*A r k) (h := fun r d => ∑' k, d*(1-d)^k*B r k) hl hu
    (fun r hr => geometric_horizon_limit _ _ (ha r hr)) (fun r hr => geometric_horizon_limit _ _ (hb r hr))
  intro r hr
  obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto _ (ha r hr)).exists_norm_le
  obtain ⟨N,hN⟩ := (Metric.isBounded_range_of_tendsto _ (hb r hr)).exists_norm_le
  filter_upwards [hbound r hr,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with d H hd hd'
  change 0 < d at hd; change d < 1 at hd'
  have s := geosum_bound d hd hd' (f:=f d) (M:=max M N) (fun k => abs_le.mpr
    ⟨by have := hM _ ⟨k,rfl⟩; rw [Real.norm_eq_abs,abs_le] at this; grind,
     by have := hN _ ⟨k,rfl⟩; rw [Real.norm_eq_abs,abs_le] at this; grind⟩)
  exact ⟨(geosum_bound d hd hd' (fun k => hM _ ⟨k,rfl⟩)).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (H k).1 (by positivity)) s,
    s.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (H k).2 (by positivity)) (geosum_bound d hd hd' (fun k => hN _ ⟨k,rfl⟩))⟩

private theorem sale_bounds {K : ℕ} (S q : Fin (K+1) → ℝ) (V pbar Γ : ℝ) (P : Population)
    (hP : IsModel V P) (hA : Assumption1 Γ P)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ pbar) (hanti : StrictAnti S) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, q i = 1) (i : Fin (K+1)) (d r : ℝ) (hd : 0 < d) (hd' : d < 1)
    (hsmall : Γ * max V pbar / (1-Γ)^2 * d < r) (t : ℕ) (ht : 1 ≤ t) (ι : ℕ → Fin (K+1)) (hi : ι (t-1) = i) :
      cutoffDemand P t (fun g => (S i + optionValue S q g (S i))+r) ≤ sameDaySales S q d P ι t ∧
      sameDaySales S q d P ι t ≤ cutoffDemand P t (fun g => (S i + optionValue S q g (S i))-r) := by
    let z (ω : P.Ω) := S i + optionValue S q (P.pat ω) (S i)
    let C := Γ * max V pbar / (1-Γ)^2
    change C*d < r at hsmall
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    change ι m = i at hi
    let buys := {ω | P.arr ω = m+1 ∧ BuysAt S q d P ι ω (m+1)}
    have dec (ω : P.Ω) := lemma_2 S q V pbar Γ hS hanti hq hs hA.1 (P.val ω) (P.pat ω)
        (hP.2.2.2.2.2.2.1 ω) ⟨(hP.2.2.2.2.2.2.2 ω).1, hA.2 ω⟩ (P.post ω K S q d) d ⟨hd,hd'⟩
        (fun j : Fin (m+1) => ι j)
    have rule (ω : P.Ω) : (z ω+C*d ≤ P.val ω → BuysAt S q d P ι ω (m+1)) ∧
        (P.val ω < z ω-C*d → ¬ BuysAt S q d P ι ω (m+1)) := by
      simpa only [BuysAt, show expHist S (fun j : Fin (m+1) => ι j) = pathHist S ι (m+1) from rfl, Fin.val_last,hi,z,C] using dec ω
    have mf {s : Set P.Ω} (hsub : s ⊆ {ω | P.arr ω = m+1}) : P.μ s ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hP.2.2.2.2.2.1 _ (by omega)]; exact ENNReal.one_ne_top) (measure_mono hsub)
    constructor
    · apply ENNReal.toReal_mono (mf (fun _ h => h.1)) (measure_mono ?_)
      exact fun ω h => ⟨h.1, (rule ω).1 (by have hv : z ω+r ≤ P.val ω := h.2;linarith)⟩
    · apply ENNReal.toReal_mono (mf (fun _ h => h.1)) (measure_mono ?_)
      exact fun ω h => ⟨h.1, le_of_not_gt (fun (hn : P.val ω < z ω-r) => (rule ω).2 (by linarith) h.2)⟩
private theorem arrival_limit (p e V Γ : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i,0<q i) (hs : ∑ i,q i=1)
    (P : Population) (hP : IsModel V P) (hΓ : Assumption1 Γ P) (he : 0<e) (hS : ∀ i,0≤threeS p e i)
    (profile : ∀ i : Fin 3, let z := threeCut p e q i
      (∀ᶠ x : ℝ in 𝓝 0, Tendsto (cesaro (fun t => cutoffDemand P t (fun g => z g+x)))
        atTop (𝓝 (avgCutoffDemand P (fun g => z g+x)))) ∧
      Tendsto (fun x => avgCutoffDemand P (fun g => z g+x)) (𝓝 0) (𝓝 (avgCutoffDemand P z))) :
    ∀ i : Fin 3, Tendsto (fun d => swExp q d (fun T j => Nagg (threeS p e) q d P T j i))
      (𝓝[>] 0) (𝓝 (avgCutoffDemand P (threeCut p e q i))) := by
  intro i
  let S := threeS p e
  have hrange (i) : 0≤S i ∧ S i≤p := ⟨hS _,by fin_cases i <;> simp [S,threeS] <;> linarith⟩
  have anti : StrictAnti S := by intro x y h;fin_cases x <;> fin_cases y <;> simp_all [S,threeS,Fin.lt_def] <;> linarith
  let z := threeCut p e q
  let D (i : Fin 3) (x : ℝ) (k : ℕ) := cesaro (fun t => cutoffDemand P t (fun g => z i g+x)) (k+1)
  let L (i : Fin 3) (x : ℝ) := avgCutoffDemand P (fun g => z i g+x)
  have hL (i : Fin 3) : Tendsto (L i) (𝓝 0) (𝓝 (L i 0)) := by simpa only [L,add_zero] using (profile i).2
  have hAll : ∀ᶠ x : ℝ in 𝓝 0, ∀ i : Fin 3, Tendsto (D i x) atTop (𝓝 (L i x)) := by
    apply Filter.eventually_all.mpr; intro i
    exact (profile i).1.mono fun x hx => hx.comp (tendsto_add_atTop_nat 1)
  obtain ⟨w,hw,hwin⟩ := Metric.mem_nhds_iff.mp hAll
  let R (r : ℝ) := min r (w/2)
  have pos r (hr : 0<r) : 0<R r := lt_min hr (by positivity)
  have small r : R r < w := (min_le_right ..).trans_lt (by linarith)
  have good {x} (hx : |x|<w) := hwin (show x ∈ Metric.ball (0:ℝ) w by simpa [Metric.mem_ball,Real.dist_eq] using hx)
  have tR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    simpa [R,min_eq_left (show (0:ℝ) ≤ w/2 by positivity)] using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).min (tendsto_const_nhds (x:=w/2))
  let F (d : ℝ) (k : ℕ) := ∑ j : Fin (k+1) → Fin 3,(∏ t,q (j t))*Nagg S q d P (k+1) (extendPath j) i
  have sandwich := random_sandwich F (fun r => D i (R r)) (fun r => D i (-R r))
    (fun r => L i (R r)) (fun r => L i (-R r)) (L i 0)
    ((hL i).comp tR) ((hL i).comp (by simpa using tR.neg))
    (fun r hr => good (x:=R r) (by rw [abs_of_pos (pos r hr)];exact small r) i)
    (fun r hr => good (x:=-R r) (by rw [abs_neg,abs_of_pos (pos r hr)];exact small r) i) ?_
  · simpa only [swExp,F,L,z,add_zero,S] using sandwich
  · intro r hr
    let c := Γ*max V p/(1-Γ)^2
    have sc : ∀ᶠ d : ℝ in 𝓝[>] 0, c*d<R r := by
      apply (tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul continuous_id).continuousAt.tendsto).eventually_lt_const
      simpa using pos r hr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1)),sc] with d hd hd' hc
    change 0<d at hd;change d<1 at hd'
    intro k
    have ord {a b : ℕ → (ℕ → Fin 3) → ℝ} (hab : ∀ t ∈ Finset.Icc 1 (k+1), ∀ j, j (t-1) = i → a t j ≤ b t j) :
        (∑ j : Fin (k+1) → Fin 3, (∏ l, q (j l)) * agg q (fun t => a t (extendPath j)) (extendPath j) (k+1) i) ≤
        ∑ j : Fin (k+1) → Fin 3, (∏ l, q (j l)) * agg q (fun t => b t (extendPath j)) (extendPath j) (k+1) i := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => (hq _).le)
      unfold agg
      apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (mul_nonneg (hq i).le (Nat.cast_nonneg _)))
      apply Finset.sum_le_sum
      intro t ht
      split_ifs with hh
      · simpa using hab t ht _ hh
      · simp
    dsimp only [D,F,Nagg]
    rw [← expected_price_normalized_average q hs i (hq i).ne' (fun t => cutoffDemand P t (fun g => z i g+R r)),
        ← expected_price_normalized_average q hs i (hq i).ne' (fun t => cutoffDemand P t (fun g => z i g+ -R r))]
    constructor
    · apply ord (a:=fun t _ => cutoffDemand P t (fun g => z i g+R r)) (b:=fun t j => sameDaySales S q d P j t)
      intro t ht j hj; simpa only [z,threeCut,S,sub_eq_add_neg] using (sale_bounds S q V p Γ P hP hΓ hrange anti hq hs i d (R r) hd hd' hc t (Finset.mem_Icc.mp ht).1 j hj).1
    · apply ord (b:=fun t _ => cutoffDemand P t (fun g => z i g+ -R r)) (a:=fun t j => sameDaySales S q d P j t)
      intro t ht j hj; simpa only [z,threeCut,S,sub_eq_add_neg] using (sale_bounds S q V p Γ P hP hΓ hrange anti hq hs i d (R r) hd hd' hc t (Finset.mem_Icc.mp ht).1 j hj).2

theorem solution (V Γ d0 ρ ϵ0 H pstar : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i)
    (hqsum : ∑ i, q i = 1) (hp : 0 < pstar) (P : Population)
    (hP : InClass (threeS pstar) q V Γ d0 ρ ϵ0 H pstar P) :
    ∃ ϵbar > (0 : ℝ), ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵbar → ∀ i : Fin 3,
      Tendsto (fun δ => |swExp q δ (fun T ι => Nhat pstar q P ϵ δ T ι i) -
          swExp q δ (fun T ι => Nagg (threeS pstar ϵ) q δ P T ι i)|) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,r,_,hr,bench⟩ := three_price_average_cutoff_bias V Γ d0 ρ ϵ0 H pstar q hq hqsum hp
  refine ⟨r,hr,?_⟩
  intro e he her i
  obtain ⟨hS,profile,_⟩ := bench P hP e he her
  have same := arrival_limit pstar e V Γ q hq hqsum P hP.1 hP.2.1 he hS profile i
  have total := (three_price_reconstruction_limit pstar e V Γ q hq hqsum P hP.1 hP.2.1 he hS
    (fun d hd hd' => hP.2.2.2.2.2 e d he hS hd hd') profile i).2
  simpa using (total.sub same).abs
