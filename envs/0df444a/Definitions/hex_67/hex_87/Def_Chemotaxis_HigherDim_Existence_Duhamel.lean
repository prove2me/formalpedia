-- Prove2me | Definitions.hex_67.hex_87.Def_Chemotaxis_HigherDim_Existence_Duhamel
-- name    : Chemotaxis_HigherDim_Existence_Duhamel
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:21:26.434685+00:00
-- url     : https://prove2.me/theorems/67872336-409d-53b3-92c2-a733cf72571b
-- title:
--   Neumann Duhamel evolution and derivative traces
-- statement:
--   Let $H(t)$ be the Neumann heat family on the space of bounded continuous scalar data on $\overline\Omega$, and write $\dot H(t)$ for its time-derivative operator. For an initial time $a$, initial value $h$, and forcing $F$, the Duhamel term is the Bochner integral over $(a,t)$ in the first line below. The evolution and its candidate time derivative, the latter at positive lag $t-a$, are
--   $$
--   \begin{aligned}
--    u(t)&=H(t-a)h+\int_{(a,t)}H(t-s)F(s)\,ds,\\
--    v(t)&=\dot H(t-a)h+F(t)+\int_{(a,t)}\dot H(t-s)F(s)\,ds.
--   \end{aligned}
--   $$
--   For every $t>0$, the scalar value profile $As^{-1/2}+B$ is integrable on $(0,t)$ with integral $2A\sqrt t+Bt$, with no upper restriction on $t$. If $F$ is continuous on $(0,\tau]$ and $\|F(s)\|\le As^{-1/2}+B$ for every $s\in(0,\tau]$, contraction gives Bochner integrability of the heat integrand on $(0,t)$ and the same bound on the norm of its integral for each $t\in(0,\tau]$. The gradient profile has integral $C_H(A\pi+2B\sqrt t)$, using the integrals of $(t-s)^{-1/2}s^{-1/2}$ and $(t-s)^{-1/2}$ on $(0,t)$. The unweighted gradient estimate on a smooth bounded domain uses $\tau\le1$, nonnegative $A,B,C_H$, and the heat derivative bound $C_Hr^{-1/2}\|f\|$ for every $0<r\le1$ and every datum $f$. Spatial regularity is treated separately. Auxiliary estimates use pointwise control by finite suprema, evaluation differences under the Bochner integral, and local Lipschitz control on convex balls contained in the domain without assuming global convexity.
--
--   The first derivative graph in the product Banach space pairs a classically first-order regular value with its continuous bounded relative derivative on the closure and imposes zero outward normal derivative on the boundary. On a smooth bounded domain the graph is closed and convex and is stable under addition and arbitrary real scalar multiplication. For two graph elements, their product distance is bounded above by the first-order norm of the difference of their values, which in turn is at most twice the product distance. The lifted heat family belongs to the graph at every positive lag and is defined to be zero at nonpositive lag. The collection also concerns time-weighted Duhamel regularity and bounds, Hölder control of first derivative traces, and first- and second-order trace spaces on time windows.
--
--   The integral formulas specify the inhomogeneous evolution and the expression proposed for its time derivative. The scalar profiles quantify the integrable time singularities, while the closed graph provides a setting for retaining the relative spatial derivative and the homogeneous Neumann condition under integration.
-- source:
--   Chemotaxis/HigherDim/Existence/Duhamel.lean, lines 25-2487, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d4.hex_6f.Def_Chemotaxis_HigherDim_Existence_HeatEstimates
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}
/-- Duhamel's integral with a specified initial time. -/
def duhamelFrom (H : NeumannHeat Ω φ) (a : ℝ)
    (F : ℝ → KFun Ω) (t : ℝ) : KFun Ω :=
  ∫ s in Ioo a t, H.op (t - s) (F s)
/-- The inhomogeneous evolution with initial value h at time a. -/
def evolutionFrom (H : NeumannHeat Ω φ) (a : ℝ)
    (h : KFun Ω) (F : ℝ → KFun Ω) (t : ℝ) : KFun Ω :=
  H.op (t - a) h + duhamelFrom H a F t
/-- The candidate derivative of the inhomogeneous evolution at positive
distance from its initial time. -/
def evolutionDerivative (H : NeumannHeat Ω φ) (a : ℝ)
    (h : KFun Ω) (F : ℝ → KFun Ω) (t : ℝ) : KFun Ω :=
  H.dt (t - a) h + F t + ∫ s in Ioo a t, H.dt (t - s) (F s)
/-- The inverse-square-root profile is integrable on every positive time interval. -/
 lemma dh_half_profile {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioo 0 t) volume ∧
      (∫ s in Ioo 0 t, s ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt t := by
  have h := singularBeta_scaling (p := 0) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
  have he : (1 : ℝ) - 0 - 1 / 2 = 1 / 2 := by norm_num
  constructor
  · simpa only [neg_zero, Real.rpow_zero, one_mul] using h.1
  · simpa only [neg_zero, Real.rpow_zero, one_mul, he,
      singularBeta_special_values.1, ← Real.sqrt_eq_rpow] using h.2
/-- Integration of the value majorant, without an upper restriction on the time. -/
 lemma dh_value_profile {t A B : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => A * s ^ (-(1 / 2 : ℝ)) + B) (Ioo 0 t) volume ∧
      (∫ s in Ioo 0 t, A * s ^ (-(1 / 2 : ℝ)) + B) =
        2 * A * Real.sqrt t + B * t := by
  obtain ⟨hi, he⟩ := dh_half_profile ht
  have hci : IntegrableOn (fun _ : ℝ => B) (Ioo 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      (intervalIntegrable_const (μ := volume))
  have hAi : IntegrableOn (fun s : ℝ => A * s ^ (-(1 / 2 : ℝ))) (Ioo 0 t) volume :=
    hi.const_mul A
  refine ⟨Integrable.add hAi hci, ?_⟩
  rw [integral_add hAi hci, integral_const_mul, he]
  have hconst : (∫ _s in Ioo (0 : ℝ) t, B) = t * B := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hconst]
  ring
/-- The integrand is Bochner integrable by contraction and the scalar profile;
this argument is independent of spatial regularity. -/
 lemma dh_value_integrable_bound (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {τ A B t : ℝ}
    (hFc : ContinuousOn F (Ioc 0 τ))
    (hF : ∀ s ∈ Ioc 0 τ, ‖F s‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B)
    (ht : t ∈ Ioc 0 τ) :
    IntegrableOn (fun s => H.op (t - s) (F s)) (Ioo 0 t) volume ∧
      ‖duhamelFrom H 0 F t‖ ≤ 2 * A * Real.sqrt t + B * t := by
  obtain ⟨hi, he⟩ := dh_value_profile (A := A) (B := B) ht.1
  have hS : Ioo (0 : ℝ) t ⊆ Ioc 0 τ :=
    fun _ hs => ⟨hs.1, hs.2.le.trans ht.2⟩
  have hOc : ContinuousOn (fun s : ℝ => H.op (t - s)) (Ioo 0 t) :=
    H.spec.norm_continuous.comp'
      (continuous_const.sub continuous_id).continuousOn
      (fun _ hs => sub_pos.mpr hs.2)
  have hc : ContinuousOn (fun s => H.op (t - s) (F s)) (Ioo 0 t) :=
    hOc.clm_apply (hFc.mono hS)
  have hmajor : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
      ‖H.op (t - s) (F s)‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro s hs
    exact (H.spec.contractive (t - s) (sub_nonneg.mpr hs.2.le) (F s)).trans
      (hF s (hS hs))
  refine ⟨hi.mono' (hc.aestronglyMeasurable measurableSet_Ioo) hmajor, ?_⟩
  unfold duhamelFrom
  exact (norm_integral_le_of_norm_le hi hmajor).trans_eq he
/-- The scalar gradient majorant with the two exact beta integrals. -/
 lemma dh_gradient_profile {t A B CH : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun s : ℝ => CH * A * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) +
        CH * B * (t - s) ^ (-(1 / 2 : ℝ))) (Ioo 0 t) volume ∧
      (∫ s in Ioo 0 t, CH * A * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) +
        CH * B * (t - s) ^ (-(1 / 2 : ℝ))) =
        CH * A * Real.pi + CH * B * (2 * Real.sqrt t) := by
  have hβi := Chemotaxis.Paper1.intervalIntegrable_betaHalf_kernel ht
  have hki : IntervalIntegrable
      (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t :=
    Chemotaxis.Paper1.intervalIntegrable_invSqrt_sub
  have hAi : IntegrableOn
      (fun s : ℝ => CH * A * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))))
      (Ioo 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp (hβi.const_mul (CH * A))
  have hBi : IntegrableOn (fun s : ℝ => CH * B * (t - s) ^ (-(1 / 2 : ℝ)))
      (Ioo 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp (hki.const_mul (CH * B))
  have hβ : (∫ s in Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) =
      Real.pi := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    exact Chemotaxis.Paper1.intervalIntegral_betaHalf_kernel_eq_pi ht
  have hk : (∫ s in Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt t := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    exact Chemotaxis.Paper1.intervalIntegral_invSqrt_sub_eq_two_sqrt ht
  refine ⟨Integrable.add hAi hBi, ?_⟩
  rw [integral_add hAi hBi, integral_const_mul, integral_const_mul, hβ, hk]
/-- A point of the closure contributes one of the values defining the concrete supremum. -/
 lemma dh_norm_le_sup {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) {x : E n} (hx : x ∈ closure Ω) :
    ‖g x‖ ≤ supNorm Ω g := by
  apply le_csSup hg
  exact Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩
/-- A nonnegative pointwise bound gives the same bound on the concrete supremum. -/
 lemma dh_sup_le {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x ∈ closure Ω, ‖g x‖ ≤ C) :
    supNorm Ω g ≤ C := by
  unfold supNorm
  apply csSup_le ⟨0, Set.mem_insert 0 _⟩
  intro v hv
  change v ∈ insert 0 {r | ∃ x ∈ closure Ω, r = ‖g x‖} at hv
  rcases Set.mem_insert_iff.mp hv with he | he
  · rw [he]
    exact hC
  · obtain ⟨x, hx, rfl⟩ := he
    exact hg x hx
/-- Evaluation differences on the closure commute with a Bochner integral. -/
 lemma dh_integral_eval_sub {G : ℝ → KFun Ω} {t : ℝ}
    (hi : IntegrableOn G (Ioo 0 t) volume) {x y : E n}
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    ambient Ω (∫ s in Ioo 0 t, G s) y - ambient Ω (∫ s in Ioo 0 t, G s) x =
      ∫ s in Ioo 0 t, ambient Ω (G s) y - ambient Ω (G s) x := by
  let L : KFun Ω →L[ℝ] ℝ :=
    BoundedContinuousFunction.evalCLM ℝ (⟨y, hy⟩ : ↥(closure Ω)) -
      BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : ↥(closure Ω))
  have he (f : KFun Ω) : ambient Ω f y - ambient Ω f x = L f :=
    congrArg₂ (fun a b : ℝ => a - b) (ambient_apply f hy) (ambient_apply f hx)
  calc
    _ = L (∫ s in Ioo 0 t, G s) := he _
    _ = ∫ s in Ioo 0 t, L (G s) := (L.integral_comp_comm hi).symm
    _ = _ := setIntegral_congr_fun measurableSet_Ioo (fun s _ => (he (G s)).symm)
/-- A heat output whose within derivative is bounded is Lipschitz on each
interior convex ball, with no global convexity assumption on the domain. -/
 lemma dh_heat_ball_lip (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {r : ℝ} (hr : 0 < r) (f : KFun Ω)
    {x y : E n} {ε C : ℝ} (hε : 0 < ε) (hsub : Metric.ball x ε ⊆ Ω)
    (hy : y ∈ Metric.ball x ε)
    (hC : supNorm Ω (dWithin Ω (ambient Ω (H.op r f))) ≤ C) :
    ‖ambient Ω (H.op r f) y - ambient Ω (H.op r f) x‖ ≤ C * ‖y - x‖ := by
  have hreg := (H.spec.classical f).1 r hr
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_
    (convex_ball x ε) (Metric.mem_ball_self hε) hy
  · intro z hz
    have hmem : closure Ω ∈ 𝓝 z :=
      mem_of_superset (hΩ.isOpen.mem_nhds (hsub hz)) subset_closure
    exact (hreg.1.contDiffAt hmem).differentiableAt (by norm_num)
  · intro z hz
    rw [← dWithin_eq_fderiv hΩ.isOpen (ambient Ω (H.op r f)) (hsub hz)]
    exact (dh_norm_le_sup hreg.2.2.1 (subset_closure (hsub hz))).trans hC
/-- The unweighted gradient estimate follows from local mean-value estimates
and integration of the scalar majorant. Regularity is supplied separately. -/
 lemma dh_gradient_bound (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {F : ℝ → KFun Ω} {τ A B CH t : ℝ}
    (hτ1 : τ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hCH : 0 ≤ CH)
    (hheat : ∀ r ∈ Ioc 0 1, ∀ f,
      supNorm Ω (dWithin Ω (ambient Ω (H.op r f))) ≤
        CH * r ^ (-(1 / 2 : ℝ)) * ‖f‖)
    (hF : ∀ s ∈ Ioc 0 τ, ‖F s‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B)
    (ht : t ∈ Ioc 0 τ)
    (hi : IntegrableOn (fun s => H.op (t - s) (F s)) (Ioo 0 t) volume)
    (hreg : C1Regular Ω (ambient Ω (duhamelFrom H 0 F t))) :
    supNorm Ω (dWithin Ω (ambient Ω (duhamelFrom H 0 F t))) ≤
      CH * A * Real.pi + CH * B * (2 * Real.sqrt t) := by
  let G : ℝ → KFun Ω := fun s => H.op (t - s) (F s)
  let U := ambient Ω (duhamelFrom H 0 F t)
  let M : ℝ → ℝ := fun s =>
    CH * A * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) +
      CH * B * (t - s) ^ (-(1 / 2 : ℝ))
  let K := CH * A * Real.pi + CH * B * (2 * Real.sqrt t)
  obtain ⟨hMi, hMe⟩ := dh_gradient_profile (A := A) (B := B) (CH := CH) ht.1
  change IntegrableOn M (Ioo 0 t) volume at hMi
  change (∫ s in Ioo 0 t, M s) = K at hMe
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hlocal (x : E n) (hx : x ∈ Ω) : ‖dWithin Ω U x‖ ≤ K := by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hΩ.isOpen x hx
    rw [dWithin_eq_fderiv hΩ.isOpen U hx]
    apply norm_fderiv_le_of_lip' ℝ hK
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    have hyΩ := hsub hy
    have hdiff : U y - U x =
        ∫ s in Ioo 0 t, ambient Ω (G s) y - ambient Ω (G s) x :=
      dh_integral_eval_sub (G := G) (t := t) hi (subset_closure hx)
        (subset_closure hyΩ)
    have hpoint : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
        ‖ambient Ω (G s) y - ambient Ω (G s) x‖ ≤ ‖y - x‖ * M s := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
      intro s hs
      have hrs : t - s ∈ Ioc (0 : ℝ) 1 :=
        ⟨sub_pos.mpr hs.2, by linarith only [hs.1, ht.2, hτ1]⟩
      have hss : s ∈ Ioc (0 : ℝ) τ := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hpow : 0 ≤ CH * (t - s) ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg hCH (Real.rpow_nonneg hrs.1.le _)
      have hMs : supNorm Ω (dWithin Ω (ambient Ω (G s))) ≤ M s := by
        calc
          _ ≤ CH * (t - s) ^ (-(1 / 2 : ℝ)) * ‖F s‖ :=
            hheat (t - s) hrs (F s)
          _ ≤ CH * (t - s) ^ (-(1 / 2 : ℝ)) *
              (A * s ^ (-(1 / 2 : ℝ)) + B) :=
            mul_le_mul_of_nonneg_left (hF s hss) hpow
          _ = M s := by
            dsimp only [M]
            ring
      calc
        _ ≤ M s * ‖y - x‖ :=
          dh_heat_ball_lip hΩ H hrs.1 (F s) hε hsub hy hMs
        _ = ‖y - x‖ * M s := mul_comm _ _
    rw [hdiff]
    calc
      _ ≤ ∫ s in Ioo 0 t, ‖y - x‖ * M s :=
        norm_integral_le_of_norm_le (hMi.const_mul ‖y - x‖) hpoint
      _ = K * ‖y - x‖ := by
        rw [integral_const_mul, hMe, mul_comm]
  have hcont : ContinuousOn (fun x => ‖dWithin Ω U x‖) (closure Ω) :=
    (hreg.1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl).norm
  have hclosed : ∀ x ∈ closure Ω, ‖dWithin Ω U x‖ ≤ K :=
    fun x hx => le_on_closure hlocal hcont continuousOn_const hx
  exact dh_sup_le hK hclosed
/-- The product space for the value and continuous first derivative trace. -/
 abbrev dh_FirstPair (Ω : Set (E n)) :=
  KFun Ω × BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ)
/-- A graph element consists of a classical Neumann function and its first jet. -/
 def dh_firstGraph (Ω : Set (E n)) (φ : E n → ℝ) : Set (dh_FirstPair Ω) :=
  {p | C1Regular Ω (ambient Ω p.1) ∧
    NeumannBC Ω φ (ambient Ω p.1) ∧
    ∀ x : ↥(closure Ω), p.2 x = dWithin Ω (ambient Ω p.1) x}
/-- Package a continuous bounded first derivative on the closure. -/
 def dh_firstPair (hΩ : IsSmoothBoundedDomain Ω φ) (f : KFun Ω)
    (hf : C1Regular Ω (ambient Ω f)) : dh_FirstPair Ω := by
  refine (f, { toFun := fun x => dWithin Ω (ambient Ω f) x
               continuous_toFun := ?_
               map_bounded' := ?_ })
  · exact continuousOn_iff_continuous_domRestrict.mp
      (hf.1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl)
  · refine ⟨2 * supNorm Ω (dWithin Ω (ambient Ω f)), ?_⟩
    intro x y
    calc
      dist _ _ ≤ ‖dWithin Ω (ambient Ω f) x‖ +
          ‖dWithin Ω (ambient Ω f) y‖ := dist_le_norm_add_norm _ _
      _ ≤ _ := by
        linarith only [dh_norm_le_sup hf.2.2 x.property,
          dh_norm_le_sup hf.2.2 y.property]
/-- The canonical jet pair belongs to the graph when the boundary condition holds. -/
 lemma dh_firstPair_mem (hΩ : IsSmoothBoundedDomain Ω φ) {f : KFun Ω}
    (hf : C1Regular Ω (ambient Ω f)) (hb : NeumannBC Ω φ (ambient Ω f)) :
    dh_firstPair hΩ f hf ∈ dh_firstGraph Ω φ :=
  ⟨hf, hb, fun _ => rfl⟩
/-- Each concrete supremum is nonnegative, including for a nonclassical input. -/
 lemma dh_first_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] (f : E n → Y) :
    0 ≤ supNorm Ω f := by
  unfold supNorm normValues
  exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
/-- The graph is preserved by addition. -/
 lemma dh_firstGraph_add (hΩ : IsSmoothBoundedDomain Ω φ)
    {p q : dh_FirstPair Ω} (hp : p ∈ dh_firstGraph Ω φ)
    (hq : q ∈ dh_firstGraph Ω φ) : p + q ∈ dh_firstGraph Ω φ := by
  have he : ambient Ω (p.1 + q.1) = ambient Ω p.1 + ambient Ω q.1 := by
    classical
    funext x
    by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
  have hc : ContDiffOn ℝ 1 (ambient Ω (p.1 + q.1)) (closure Ω) := by
    rw [he]
    exact hp.1.1.add hq.1.1
  have hd (x : E n) (hx : x ∈ closure Ω) :
      dWithin Ω (ambient Ω (p.1 + q.1)) x =
        dWithin Ω (ambient Ω p.1) x + dWithin Ω (ambient Ω q.1) x := by
    change fderivWithin ℝ (ambient Ω (p.1 + q.1)) (closure Ω) x = _
    rw [he]
    exact fderivWithin_add (uniqueDiffOn_closure hΩ x hx)
      (hp.1.1.differentiableOn (by norm_num) x hx)
      (hq.1.1.differentiableOn (by norm_num) x hx)
  refine ⟨c1Regular_of_contDiffOn hΩ hc, ?_, ?_⟩
  · intro x hx
    change dWithin Ω (ambient Ω (p.1 + q.1)) x (gradient φ x) = 0
    rw [hd x (frontier_subset_closure hx), _root_.add_apply]
    have hp0 := hp.2.1 x hx
    have hq0 := hq.2.1 x hx
    change dWithin Ω (ambient Ω p.1) x (gradient φ x) = 0 at hp0
    change dWithin Ω (ambient Ω q.1) x (gradient φ x) = 0 at hq0
    rw [hp0, hq0, add_zero]
  · intro x
    change p.2 x + q.2 x = dWithin Ω (ambient Ω (p.1 + q.1)) x
    rw [hp.2.2 x, hq.2.2 x, hd x x.property]
/-- The graph is preserved by arbitrary real scalar multiplication. -/
 lemma dh_firstGraph_smul (hΩ : IsSmoothBoundedDomain Ω φ)
    (c : ℝ) {p : dh_FirstPair Ω} (hp : p ∈ dh_firstGraph Ω φ) :
    c • p ∈ dh_firstGraph Ω φ := by
  have he : ambient Ω (c • p.1) = c • ambient Ω p.1 := by
    classical
    funext x
    by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
  have hc : ContDiffOn ℝ 1 (ambient Ω (c • p.1)) (closure Ω) := by
    rw [he]
    exact contDiffOn_const.smul hp.1.1
  have hd (x : E n) (hx : x ∈ closure Ω) :
      dWithin Ω (ambient Ω (c • p.1)) x = c • dWithin Ω (ambient Ω p.1) x := by
    change fderivWithin ℝ (ambient Ω (c • p.1)) (closure Ω) x = _
    rw [he]
    exact fderivWithin_const_smul (uniqueDiffOn_closure hΩ x hx)
      (hp.1.1.differentiableOn (by norm_num) x hx) c
  refine ⟨c1Regular_of_contDiffOn hΩ hc, ?_, ?_⟩
  · intro x hx
    change dWithin Ω (ambient Ω (c • p.1)) x (gradient φ x) = 0
    rw [hd x (frontier_subset_closure hx), _root_.smul_apply]
    have hp0 := hp.2.1 x hx
    change dWithin Ω (ambient Ω p.1) x (gradient φ x) = 0 at hp0
    rw [hp0, smul_zero]
  · intro x
    change c • p.2 x = dWithin Ω (ambient Ω (c • p.1)) x
    rw [hp.2.2 x, hd x x.property]
/-- The jet graph is convex, since both operations preserve the graph. -/
 lemma dh_firstGraph_convex (hΩ : IsSmoothBoundedDomain Ω φ) :
    Convex ℝ (dh_firstGraph Ω φ) := by
  intro p hp q hq c d _ _ _
  exact dh_firstGraph_add hΩ
    (dh_firstGraph_smul hΩ c hp) (dh_firstGraph_smul hΩ d hq)
/-- The concrete first-jet distance is equivalent to the product distance. -/
 lemma dh_firstGraph_dist (hΩ : IsSmoothBoundedDomain Ω φ)
    {p q : dh_FirstPair Ω} (hp : p ∈ dh_firstGraph Ω φ)
    (hq : q ∈ dh_firstGraph Ω φ) :
    c1Norm Ω (ambient Ω (p.1 - q.1)) ≤ 2 * dist p q ∧
      dist p q ≤ c1Norm Ω (ambient Ω (p.1 - q.1)) := by
  have he : ambient Ω (p.1 - q.1) = ambient Ω p.1 - ambient Ω q.1 := by
    classical
    funext x
    by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
  have hc : ContDiffOn ℝ 1 (ambient Ω (p.1 - q.1)) (closure Ω) := by
    rw [he]
    exact hp.1.1.sub hq.1.1
  have hd (x : ↥(closure Ω)) :
      (p.2 - q.2) x = dWithin Ω (ambient Ω (p.1 - q.1)) x := by
    change p.2 x - q.2 x = fderivWithin ℝ (ambient Ω (p.1 - q.1)) (closure Ω) x
    rw [hp.2.2 x, hq.2.2 x, he]
    exact (fderivWithin_sub (uniqueDiffOn_closure hΩ x x.property)
      (hp.1.1.differentiableOn (by norm_num) x x.property)
      (hq.1.1.differentiableOn (by norm_num) x x.property)).symm
  have hsup : supNorm Ω (dWithin Ω (ambient Ω (p.1 - q.1))) = ‖p.2 - q.2‖ := by
    apply le_antisymm
    · apply dh_sup_le (norm_nonneg _)
      intro x hx
      rw [← hd (⟨x, hx⟩ : ↥(closure Ω))]
      exact BoundedContinuousFunction.norm_coe_le_norm _ _
    · apply (BoundedContinuousFunction.norm_le (dh_first_sup_nonneg _)).2
      intro x
      rw [hd x]
      exact dh_norm_le_sup (c1Regular_of_contDiffOn hΩ hc).2.2 x.property
  rw [c1Norm, (supNorm_ambient Ω (p.1 - q.1)).2, hsup, dist_eq_norm, Prod.norm_def]
  change ‖p.1 - q.1‖ + ‖p.2 - q.2‖ ≤
      2 * max ‖p.1 - q.1‖ ‖p.2 - q.2‖ ∧
    max ‖p.1 - q.1‖ ‖p.2 - q.2‖ ≤ ‖p.1 - q.1‖ + ‖p.2 - q.2‖
  constructor
  · linarith only [le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖,
      le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖]
  · exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
/-- Completeness of the first-jet norm and closure of the boundary condition
make the graph a closed subset of the product Banach space. -/
 lemma dh_firstGraph_closed (hΩ : IsSmoothBoundedDomain Ω φ) :
    IsClosed (dh_firstGraph Ω φ) := by
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  let f : ℕ → KFun Ω := fun j => (u j).1
  have hf (j : ℕ) : C1Regular Ω (ambient Ω (f j)) := (hu j).1
  have hC : CauchyFor (fun v w => c1Norm Ω (ambient Ω (v - w))) f := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 4) (by positivity)
    refine ⟨N, ?_⟩
    intro i hi j hj
    have htri := dist_triangle (u i) p (u j)
    rw [dist_comm p (u j)] at htri
    have hb := (dh_firstGraph_dist hΩ (hu i) (hu j)).1
    change c1Norm Ω (ambient Ω (f i - f j)) ≤ 2 * dist (u i) (u j) at hb
    linarith only [hb, htri, hN i hi, hN j hj]
  obtain ⟨g, hg, hconv⟩ := c1_complete hΩ hf hC
  have hbc := neumann_closed_c1 hΩ hf hg (fun j => (hu j).2.1) hconv
  let q := dh_firstPair hΩ g hg
  have hq : q ∈ dh_firstGraph Ω φ := dh_firstPair_mem hΩ hg hbc
  have hlim' : Tendsto u atTop (𝓝 q) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, ?_⟩
    intro j hj
    exact (dh_firstGraph_dist hΩ (hu j) hq).2.trans_lt (hN j hj)
  have hpq : p = q := by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim' (ε / 2) (by positivity)
    have hNp := hN (max N M) (le_max_left N M)
    have hMq := hM (max N M) (le_max_right N M)
    have htri := dist_triangle p (u (max N M)) q
    rw [dist_comm p (u (max N M))] at htri
    linarith only [htri, hNp, hMq]
  rw [hpq]
  exact hq
/-- The heat family lifted to value and first derivative traces. -/
 def dh_heatPair (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    (r : ℝ) (f : KFun Ω) : dh_FirstPair Ω :=
  if hr : 0 < r then
    dh_firstPair hΩ (H.op r f) (c2_controls_c1 hΩ ((H.spec.classical f).1 r hr)).1
  else 0
/-- At positive lag the lifted heat family takes values in the closed graph. -/
 lemma dh_heatPair_mem (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {r : ℝ} (hr : 0 < r) (f : KFun Ω) :
    dh_heatPair hΩ H r f ∈ dh_firstGraph Ω φ := by
  simp only [dh_heatPair, dif_pos hr]
  exact dh_firstPair_mem hΩ _ (H.spec.neumann r hr f)
/-- The first component is the original heat output. -/
 lemma dh_heatPair_fst (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {r : ℝ} (hr : 0 < r) (f : KFun Ω) :
    (dh_heatPair hΩ H r f).1 = H.op r f := by
  simp only [dh_heatPair, dif_pos hr]
  rfl
/-- On the graph equality of the values implies equality of both components. -/
 lemma dh_firstGraph_eq (_hΩ : IsSmoothBoundedDomain Ω φ)
    {p q : dh_FirstPair Ω} (hp : p ∈ dh_firstGraph Ω φ)
    (hq : q ∈ dh_firstGraph Ω φ) (he : p.1 = q.1) : p = q := by
  apply Prod.ext he
  apply BoundedContinuousFunction.ext
  intro x
  rw [hp.2.2 x, hq.2.2 x, he]
/-- Fixed positive lag makes the lifted heat family Lipschitz in the datum. -/
 lemma dh_heatPair_lip (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    Continuous (dh_heatPair hΩ H r) := by
  obtain ⟨C, hC, hbasic⟩ := heat_basic_estimates hn hΩ H
  let L := C * r ^ (-(1 / 2 : ℝ))
  have hL : 0 ≤ L := mul_nonneg hC.le (Real.rpow_nonneg hr.1.le _)
  have hLip : LipschitzWith ⟨L, hL⟩ (dh_heatPair hΩ H r) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    have hb := (dh_firstGraph_dist hΩ
      (dh_heatPair_mem hΩ H hr.1 f) (dh_heatPair_mem hΩ H hr.1 g)).2
    rw [dh_heatPair_fst hΩ H hr.1 f, dh_heatPair_fst hΩ H hr.1 g, ← map_sub] at hb
    calc
      _ ≤ c1Norm Ω (ambient Ω (H.op r (f - g))) := hb
      _ ≤ C * r ^ (-(1 / 2 : ℝ)) * ‖f - g‖ := (hbasic r hr (f - g)).1
      _ = L * dist f g := by rw [dist_eq_norm]
  exact hLip.continuous
/-- The lift depends continuously on positive lag and the varying input. -/
 lemma dh_heatPair_cont {X : Type*} [TopologicalSpace X]
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {S : Set X} {r : X → ℝ} {f : X → KFun Ω}
    (hr : ContinuousOn r S) (hf : ContinuousOn f S) (hp : ∀ x ∈ S, 0 < r x) :
    ContinuousOn (fun x => dh_heatPair hΩ H (r x) (f x)) S := by
  intro x hx
  let d := min 1 (r x / 2)
  have hd : 0 < d := lt_min zero_lt_one (by linarith only [hp x hx])
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdx : d < r x :=
    (min_le_right (1 : ℝ) (r x / 2)).trans_lt (by linarith only [hp x hx])
  let V : Set X := S ∩ {y | d < r y}
  have hVx : x ∈ V := ⟨hx, hdx⟩
  have hrt : Tendsto r (𝓝[S] x) (𝓝 (r x)) := hr x hx
  have hnear : {y | d < r y} ∈ 𝓝[S] x := hrt (Ioi_mem_nhds hdx)
  have hV : V ∈ 𝓝[S] x := inter_mem self_mem_nhdsWithin hnear
  have hsub : V ⊆ S := inter_subset_left
  have hrV : ContinuousOn r V := hr.mono hsub
  have hlag : ContinuousOn (fun y => r y - d) V := hrV.sub continuousOn_const
  have hmaps : MapsTo (fun y => r y - d) V (Ioi (0 : ℝ)) := by
    intro y hy
    have hdy : d < r y := hy.2
    exact sub_pos.mpr hdy
  have hOc : ContinuousOn (fun y => H.op (r y - d)) V :=
    H.spec.norm_continuous.comp' hlag hmaps
  have hc : ContinuousOn (fun y => H.op (r y - d) (f y)) V :=
    hOc.clm_apply (hf.mono hsub)
  have hloc : ContinuousOn (fun y => dh_heatPair hΩ H (r y) (f y)) V := by
    apply ((dh_heatPair_lip hn hΩ H ⟨hd, hd1⟩).comp_continuousOn hc).congr
    intro y hy
    have hdy : d < r y := hy.2
    have hry : 0 < r y := hd.trans hdy
    change dh_heatPair hΩ H (r y) (f y) =
      dh_heatPair hΩ H d (H.op (r y - d) (f y))
    apply dh_firstGraph_eq hΩ (dh_heatPair_mem hΩ H hry (f y))
      (dh_heatPair_mem hΩ H hd (H.op (r y - d) (f y)))
    rw [dh_heatPair_fst hΩ H hry, dh_heatPair_fst hΩ H hd]
    have he : d + (r y - d) = r y := by ring
    calc
      H.op (r y) (f y) = H.op (d + (r y - d)) (f y) := by rw [he]
      _ = H.op d (H.op (r y - d) (f y)) := by
        rw [H.spec.add d (r y - d) hd.le (sub_nonneg.mpr hdy.le),
          ContinuousLinearMap.comp_apply]
  exact (hloc x hVx).mono_of_mem_nhdsWithin hV
/-- The value and derivative product norm is controlled by the concrete first norm. -/
 lemma dh_heatPair_bound (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ f,
      ‖dh_heatPair hΩ H r f‖ ≤ C * r ^ (-(1 / 2 : ℝ)) * ‖f‖ := by
  obtain ⟨C, hC, hbasic⟩ := heat_basic_estimates hn hΩ H
  refine ⟨C, hC, ?_⟩
  intro r hr f
  let p := dh_heatPair hΩ H r f
  have hp : p ∈ dh_firstGraph Ω φ := dh_heatPair_mem hΩ H hr.1 f
  have hz : (0 : dh_FirstPair Ω) ∈ dh_firstGraph Ω φ := by
    simpa only [zero_smul] using dh_firstGraph_smul hΩ (0 : ℝ) hp
  have hb := (dh_firstGraph_dist hΩ hp hz).2
  change dist p 0 ≤ c1Norm Ω (ambient Ω (p.1 - 0)) at hb
  rw [dist_zero_right, sub_zero] at hb
  exact hb.trans (by
    change c1Norm Ω (ambient Ω ((dh_heatPair hΩ H r f).1)) ≤ _
    rw [dh_heatPair_fst hΩ H hr.1]
    exact (hbasic r hr f).1)
/-- Rescale the open interval to a fixed unit interval with its Jacobian. -/
 lemma dh_first_rescale {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (g : ℝ → Y) {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioo 0 t, g s) = t • (∫ s in Ioo (0 : ℝ) 1, g (t * s)) := by
  calc
    _ = ∫ s in (0 : ℝ)..t, g s := by
      rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    _ = t • (∫ s in (0 : ℝ)..1, g (t * s)) := by
      simpa only [mul_zero, mul_one] using
        (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g t).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
/-- On the rescaled interval the two inverse square roots cancel the Jacobian. -/
 lemma dh_first_scale {t s : ℝ} (ht : 0 < t) (hs : s ∈ Ioo (0 : ℝ) 1) :
    t * (t - t * s) ^ (-(1 / 2 : ℝ)) * (t * s) ^ (-(1 / 2 : ℝ)) =
      (1 - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
  have he : t - t * s = t * (1 - s) := by ring
  rw [he, Real.mul_rpow ht.le (sub_nonneg.mpr hs.2.le), Real.mul_rpow ht.le hs.1.le]
  calc
    _ = (t * (t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)))) *
        ((1 - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := by ring
    _ = _ := by
      rw [← Real.rpow_add ht]
      have hh : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by norm_num
      rw [hh, Real.rpow_neg_one, mul_inv_cancel₀ ht.ne', one_mul]
/-- H04: weighted continuous forcing gives an actual integral, continuity
at zero, and spatial C¹ regularity at positive times. -/
theorem duhamel_weighted_regular
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {τ A B : ℝ}
    (_hτ : 0 < τ) (hτ1 : τ ≤ 1) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFc : ContinuousOn F (Ioc 0 τ))
    (hF : ∀ s ∈ Ioc 0 τ, ‖F s‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B) :
    (∀ t ∈ Ioc 0 τ,
      IntegrableOn (fun s => H.op (t - s) (F s)) (Ioo 0 t)) ∧
    ContinuousOn (duhamelFrom H 0 F) (Icc 0 τ) ∧
    duhamelFrom H 0 F 0 = 0 ∧
    C1TimeContinuous Ω (Ioc 0 τ) (duhamelFrom H 0 F) ∧
    ∀ t ∈ Ioc 0 τ,
      NeumannBC Ω φ (ambient Ω (duhamelFrom H 0 F t)) := by
  let : SecondCountableTopologyEither ℝ (dh_FirstPair Ω) :=
    ⟨Or.inl (inferInstance : SecondCountableTopology ℝ)⟩
  let : CompleteSpace (BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ)) :=
    BoundedContinuousFunction.instCompleteSpace
  let : CompleteSpace (dh_FirstPair Ω) := inferInstance
  obtain ⟨C, hC, hbound⟩ := dh_heatPair_bound hn hΩ H
  let S := Ioo (0 : ℝ) 1
  let I := Ioc (0 : ℝ) τ
  let G (t s : ℝ) : dh_FirstPair Ω :=
    t • dh_heatPair hΩ H (t - t * s) (F (t * s))
  let Q (t : ℝ) : dh_FirstPair Ω := ∫ s in S, G t s
  let M (s : ℝ) : ℝ :=
    C * (A + B) * ((1 - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
  have hSm (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ S) :
      t * s ∈ I ∧ t - t * s ∈ Ioc (0 : ℝ) 1 := by
    have hts : t * s < t := by simpa using mul_lt_mul_of_pos_left hs.2 ht.1
    have hp := mul_pos ht.1 hs.1
    exact ⟨⟨hp, hts.le.trans ht.2⟩,
      ⟨sub_pos.mpr hts, by linarith only [hp, ht.2, hτ1]⟩⟩
  have hGc (t : ℝ) (ht : t ∈ I) : ContinuousOn (G t) S := by
    refine ContinuousOn.const_smul (M := ℝ) ?_ _
    apply dh_heatPair_cont hn hΩ H
    · fun_prop
    · exact hFc.comp' (continuous_const.mul continuous_id).continuousOn
        (fun s hs => (hSm t ht s hs).1)
    · exact fun s hs => (hSm t ht s hs).2.1
  have hGtc (s : ℝ) (hs : s ∈ S) : ContinuousOn (fun t => G t s) I := by
    apply continuous_id.continuousOn.smul
    apply dh_heatPair_cont hn hΩ H
    · fun_prop
    · exact hFc.comp' (continuous_id.mul continuous_const).continuousOn
        (fun t ht => (hSm t ht s hs).1)
    · exact fun t ht => (hSm t ht s hs).2.1
  have hdom (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ S) : ‖G t s‖ ≤ M s := by
    obtain ⟨hsrc, hlag⟩ := hSm t ht s hs
    have hp : 1 ≤ (t * s) ^ (-(1 / 2 : ℝ)) := by
      calc
        1 = (1 : ℝ) ^ (-(1 / 2 : ℝ)) := (Real.one_rpow _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hsrc.1 (hsrc.2.trans hτ1) (by norm_num)
    have hdata : ‖F (t * s)‖ ≤ (A + B) * (t * s) ^ (-(1 / 2 : ℝ)) := by
      nlinarith only [hF (t * s) hsrc, mul_nonneg hB (sub_nonneg.mpr hp)]
    change ‖t • dh_heatPair hΩ H (t - t * s) (F (t * s))‖ ≤ M s
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    calc
      _ ≤ t * (C * (t - t * s) ^ (-(1 / 2 : ℝ)) * ‖F (t * s)‖) :=
        mul_le_mul_of_nonneg_left (hbound _ hlag _) ht.1.le
      _ ≤ t * (C * (t - t * s) ^ (-(1 / 2 : ℝ)) *
          ((A + B) * (t * s) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdata
          (mul_nonneg hC.le (Real.rpow_nonneg hlag.1.le _))) ht.1.le
      _ = C * (A + B) *
          (t * (t - t * s) ^ (-(1 / 2 : ℝ)) * (t * s) ^ (-(1 / 2 : ℝ))) := by ring
      _ = M s := by simp only [dh_first_scale ht.1 hs, M]
  have hMi : IntegrableOn M S volume := by
    have h := singularBeta_scaling (p := 1 / 2) (q := 1 / 2) (t := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one
    exact h.1.const_mul (C * (A + B))
  have hGi (t : ℝ) (ht : t ∈ I) : IntegrableOn (G t) S volume :=
    hMi.mono' ((hGc t ht).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo (hdom t ht))
  have hQc : ContinuousOn Q I :=
    continuousOn_of_dominated
      (fun t ht => (hGc t ht).aestronglyMeasurable measurableSet_Ioo)
      (fun t ht => ae_restrict_of_forall_mem measurableSet_Ioo (hdom t ht))
      hMi (ae_restrict_of_forall_mem measurableSet_Ioo hGtc)
  have hQmem (t : ℝ) (ht : t ∈ I) : Q t ∈ dh_firstGraph Ω φ := by
    let : IsProbabilityMeasure (volume.restrict S) := ⟨by
      rw [Measure.restrict_apply_univ]
      simp [S, Real.volume_Ioo]⟩
    have hae : ∀ᵐ s ∂(volume.restrict S), G t s ∈ dh_firstGraph Ω φ := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
      intro s hs
      exact dh_firstGraph_smul hΩ t
        (dh_heatPair_mem hΩ H (hSm t ht s hs).2.1 (F (t * s)))
    change (∫ s in S, G t s) ∈ dh_firstGraph Ω φ
    exact (dh_firstGraph_convex hΩ).integral_mem (dh_firstGraph_closed hΩ) hae (hGi t ht)
  have hQval (t : ℝ) (ht : t ∈ I) : (Q t).1 = duhamelFrom H 0 F t := by
    calc
      _ = ∫ s in S, (G t s).1 :=
        fst_integral (E := KFun Ω)
          (F := BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ))
          (μ := volume.restrict S) (f := G t) (hGi t ht)
      _ = ∫ s in S, t • H.op (t - t * s) (F (t * s)) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        change t • (dh_heatPair hΩ H (t - t * s) (F (t * s))).1 =
          t • H.op (t - t * s) (F (t * s))
        rw [dh_heatPair_fst hΩ H (hSm t ht s hs).2.1]
      _ = t • (∫ s in S, H.op (t - t * s) (F (t * s))) := integral_smul _ _
      _ = _ := (dh_first_rescale (fun s => H.op (t - s) (F s)) ht.1).symm
  have hzero : duhamelFrom H 0 F 0 = 0 := by simp [duhamelFrom]
  have hposc : ContinuousOn (duhamelFrom H 0 F) I := by
    apply (continuous_fst.comp_continuousOn hQc).congr
    intro t ht
    exact (hQval t ht).symm
  have hcc : ContinuousOn (duhamelFrom H 0 F) (Icc 0 τ) := by
    intro t ht
    by_cases h0 : t = 0
    · subst t
      change Tendsto (duhamelFrom H 0 F) (𝓝[Icc 0 τ] 0)
        (𝓝 (duhamelFrom H 0 F 0))
      rw [hzero]
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hc : Continuous (fun s : ℝ => 2 * A * Real.sqrt s + B * s) :=
        (continuous_const.mul Real.continuous_sqrt).add
          (continuous_const.mul continuous_id)
      have hT : Tendsto (fun s : ℝ => 2 * A * Real.sqrt s + B * s)
          (𝓝[Icc 0 τ] 0) (𝓝 (2 * A * Real.sqrt 0 + B * 0)) :=
        hc.continuousAt.continuousWithinAt
      simp only [Real.sqrt_zero, mul_zero, add_zero] at hT
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hT
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [sub_zero]
      rcases eq_or_lt_of_le hs.1 with he | hp
      · subst s
        simp [hzero]
      · exact (dh_value_integrable_bound H hFc hF ⟨hp, hs.2⟩).2
    · have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
      have hnear : I ∈ 𝓝[Icc 0 τ] t := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht0)] with s hs hpos
        exact ⟨hpos, hs.2⟩
      exact (hposc t ⟨ht0, ht.2⟩).mono_of_mem_nhdsWithin hnear
  have hC1 : C1TimeContinuous Ω I (duhamelFrom H 0 F) := by
    refine ⟨?_, ?_⟩
    · intro t ht
      rw [← hQval t ht]
      exact (hQmem t ht).1
    · intro t ht
      have hl := tendsto_iff_norm_sub_tendsto_zero.mp (hQc t ht)
      have hlim : Tendsto (fun s => 2 * ‖Q s - Q t‖) (𝓝[I] t) (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hl
      have hn0 (s : ℝ) : 0 ≤ c1Norm Ω
          (ambient Ω (duhamelFrom H 0 F s - duhamelFrom H 0 F t)) :=
        add_nonneg (dh_first_sup_nonneg _) (dh_first_sup_nonneg _)
      apply squeeze_zero' (Eventually.of_forall hn0) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hb := (dh_firstGraph_dist hΩ (hQmem s hs) (hQmem t ht)).1
      rw [hQval s hs, hQval t ht, dist_eq_norm] at hb
      exact hb
  refine ⟨fun t ht => (dh_value_integrable_bound H hFc hF ht).1,
    hcc, hzero, hC1, ?_⟩
  intro t ht
  rw [← hQval t ht]
  exact (hQmem t ht).2.1
/-- H04: the separate value and weighted-gradient estimates, whose sum
is the weighted norm estimate used in N06 and N07. -/
theorem duhamel_weighted_bounds
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {τ A B CH : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCH : 0 ≤ CH)
    (hheat : ∀ t ∈ Ioc 0 1, ∀ f,
      supNorm Ω (dWithin Ω (ambient Ω (H.op t f))) ≤
        CH * t ^ (-(1 / 2 : ℝ)) * ‖f‖)
    (hFc : ContinuousOn F (Ioc 0 τ))
    (hF : ∀ s ∈ Ioc 0 τ, ‖F s‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B) :
    ∀ t ∈ Ioc 0 τ,
      ‖duhamelFrom H 0 F t‖ ≤ 2 * A * Real.sqrt t + B * t ∧
      Real.sqrt t *
        supNorm Ω (dWithin Ω (ambient Ω (duhamelFrom H 0 F t))) ≤
          Real.pi * CH * A * Real.sqrt t + 2 * CH * B * t := by
  intro t ht
  obtain ⟨hi, hv⟩ := dh_value_integrable_bound H hFc hF ht
  obtain ⟨_, _, _, hC1, _⟩ :=
    duhamel_weighted_regular hn hΩ H hτ hτ1 hA hB hFc hF
  have hgrad := dh_gradient_bound hΩ H hτ1 hA hB hCH hheat hF ht hi (hC1.1 t ht)
  refine ⟨hv, ?_⟩
  calc
    _ ≤ Real.sqrt t * (CH * A * Real.pi + CH * B * (2 * Real.sqrt t)) :=
      mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg t)
    _ = Real.pi * CH * A * Real.sqrt t + 2 * CH * B * (Real.sqrt t) ^ 2 := by
      ring
    _ = Real.pi * CH * A * Real.sqrt t + 2 * CH * B * t := by
      rw [Real.sq_sqrt ht.1.le]
/-- The first Hölder estimate at all positive lags, using contraction after time one. -/
 lemma dh_first_holder_all (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ f : KFun Ω,
      HolderFinite Ω θ (dWithin Ω (ambient Ω (H.op r f))) ∧
      c1HolderNorm Ω θ (ambient Ω (H.op r f)) ≤
        C * (1 + r ^ (-((1 + θ) / 2))) * ‖f‖ := by
  obtain ⟨C, hC, hb⟩ := heat_first_holder_estimate hn hΩ H hθ0 hθ1
  refine ⟨C, hC, ?_⟩
  intro r hr f
  by_cases hr1 : r ≤ 1
  · obtain ⟨hf, hbound⟩ := hb r ⟨hr, hr1⟩ f
    refine ⟨hf, hbound.trans ?_⟩
    have he : -(1 + θ) / 2 = -((1 + θ) / 2) := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC.le)
      (norm_nonneg f)
  · let g := H.op (r - 1) f
    have hr' : 1 ≤ r := (lt_of_not_ge hr1).le
    have he : H.op r f = H.op 1 g := by
      have hsum : (1 : ℝ) + (r - 1) = r := by ring
      calc
        _ = H.op (1 + (r - 1)) f := by rw [hsum]
        _ = _ := by
          rw [H.spec.add 1 (r - 1) zero_le_one (sub_nonneg.mpr hr'),
            ContinuousLinearMap.comp_apply]
    have hg := H.spec.contractive (r - 1) (sub_nonneg.mpr hr') f
    rw [he]
    obtain ⟨hf, hbound⟩ := hb 1 ⟨one_pos, le_rfl⟩ g
    rw [Real.one_rpow, mul_one] at hbound
    refine ⟨hf, hbound.trans ?_⟩
    calc
      C * ‖g‖ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_left hg hC.le
      _ ≤ C * (1 + r ^ (-((1 + θ) / 2))) * ‖f‖ := by
        have hh : 1 ≤ 1 + r ^ (-((1 + θ) / 2)) :=
          le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le)
            (norm_nonneg f)
/-- The first-jet graph norm and each spatial derivative increment are controlled
by the concrete first Hölder norm. -/
 lemma dh_pair_holder_control (hΩ : IsSmoothBoundedDomain Ω φ)
    {θ K : ℝ} {p : dh_FirstPair Ω} (hp : p ∈ dh_firstGraph Ω φ)
    (hf : HolderFinite Ω θ (dWithin Ω (ambient Ω p.1)))
    (hb : c1HolderNorm Ω θ (ambient Ω p.1) ≤ K) :
    ‖p‖ ≤ K ∧ ∀ x y : ↥(closure Ω), (x : E n) ≠ (y : E n) →
      ‖p.2 x - p.2 y‖ ≤ K * ‖(x : E n) - (y : E n)‖ ^ θ := by
  have hz : (0 : dh_FirstPair Ω) ∈ dh_firstGraph Ω φ := by
    simpa only [zero_smul] using dh_firstGraph_smul hΩ (0 : ℝ) hp
  have hnorm := (dh_firstGraph_dist hΩ hp hz).2
  change dist p 0 ≤ c1Norm Ω (ambient Ω (p.1 - 0)) at hnorm
  rw [dist_zero_right, sub_zero] at hnorm
  have hsemi0 : 0 ≤ holderSeminorm Ω θ (dWithin Ω (ambient Ω p.1)) :=
    le_csSup hf (Set.mem_insert 0 _)
  have hc0 : 0 ≤ c1Norm Ω (ambient Ω p.1) :=
    add_nonneg (dh_first_sup_nonneg _) (dh_first_sup_nonneg _)
  refine ⟨hnorm.trans ((le_add_of_nonneg_right hsemi0).trans hb), ?_⟩
  intro x y hxy
  have hpos : 0 < ‖(x : E n) - (y : E n)‖ ^ θ :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
  have he : ‖dWithin Ω (ambient Ω p.1) x - dWithin Ω (ambient Ω p.1) y‖ /
      ‖(x : E n) - (y : E n)‖ ^ θ ≤
        holderSeminorm Ω θ (dWithin Ω (ambient Ω p.1)) :=
    le_csSup hf (Set.mem_insert_of_mem 0 ⟨x, x.property, y, y.property, hxy, rfl⟩)
  rw [hp.2.2 x, hp.2.2 y]
  exact (div_le_iff₀ hpos).mp
    (he.trans ((le_add_of_nonneg_left hc0).trans hb))
/-- Rescaling an arbitrary positive-length interval to the unit interval. -/
 lemma dh_affine_rescale {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (g : ℝ → Y) {a t : ℝ} (hat : a < t) :
    (∫ s in Ioo a t, g s) =
      (t - a) • (∫ s in Ioo (0 : ℝ) 1, g (a + (t - a) * s)) := by
  have he : a + (t - a) = t := by ring
  calc
    _ = ∫ s in a..t, g s := by
      rw [intervalIntegral.integral_of_le hat.le, integral_Ioc_eq_integral_Ioo]
    _ = (t - a) • (∫ s in (0 : ℝ)..1, g (a + (t - a) * s)) := by
      simpa only [mul_zero, add_zero, mul_one, he] using
        (intervalIntegral.smul_integral_comp_add_mul
          (a := 0) (b := 1) g (t - a) a).symm
    _ = _ := by rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
/-- A bound for all distinct spatial increments implies finiteness and the
same bound on the concrete Hölder seminorm. -/
 lemma dh_jet_holder_from {Y : Type*} [NormedAddCommGroup Y]
    {θ M : ℝ} {g : E n → Y} (hM : 0 ≤ M)
    (h : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, x ≠ y →
      ‖g x - g y‖ ≤ M * ‖x - y‖ ^ θ) :
    HolderFinite Ω θ g ∧ holderSeminorm Ω θ g ≤ M := by
  have hb : ∀ z ∈ holderValues Ω θ g, z ≤ M := by
    intro z hz
    change z ∈ insert 0 {v | ∃ x ∈ closure Ω, ∃ y ∈ closure Ω,
      x ≠ y ∧ v = ‖g x - g y‖ / ‖x - y‖ ^ θ} at hz
    rcases Set.mem_insert_iff.mp hz with he | he
    · rw [he]
      exact hM
    · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := he
      exact (div_le_iff₀ (Real.rpow_pos_of_pos
        (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _)).mpr (h x hx y hy hxy)
  exact ⟨⟨M, hb⟩, csSup_le ⟨0, Set.mem_insert 0 _⟩ hb⟩
/-- H05: bounded continuous forcing gives uniform C¹,θ bounds after
a positive waiting time; the constant is chosen before the data. -/
theorem evolution_first_upgrade
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a a' b θ : ℝ} (haa' : a < a') (ha'b : a' < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : KFun Ω) (F : ℝ → KFun Ω) (B : ℝ),
        0 ≤ B → ContinuousOn F (Icc a b) →
        (∀ s ∈ Icc a b, ‖F s‖ ≤ B) →
        C1TimeContinuous Ω (Icc a' b) (evolutionFrom H a h F) ∧
        ∀ t ∈ Icc a' b,
          HolderFinite Ω θ
            (dWithin Ω (ambient Ω (evolutionFrom H a h F t))) ∧
          c1HolderNorm Ω θ (ambient Ω (evolutionFrom H a h F t)) ≤
            C * (‖h‖ + B) := by
  let : SecondCountableTopologyEither ℝ (dh_FirstPair Ω) :=
    ⟨Or.inl (inferInstance : SecondCountableTopology ℝ)⟩
  let : CompleteSpace (BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ)) :=
    BoundedContinuousFunction.instCompleteSpace
  let : CompleteSpace (dh_FirstPair Ω) := inferInstance
  obtain ⟨C₀, hC₀, hheat⟩ := dh_first_holder_all hn hΩ H hθ0 hθ1
  let p : ℝ := (1 + θ) / 2
  let d := a' - a
  let T := b - a
  let S := Ioo (0 : ℝ) 1
  let I := Icc a' b
  have hd : 0 < d := sub_pos.mpr haa'
  have hT : 0 < T := sub_pos.mpr (haa'.trans ha'b)
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith only [hθ0]
  have hp1 : p < 1 := by dsimp only [p]; linarith only [hθ1]
  let K := C₀ * (1 + d ^ (-p))
  let W (u : ℝ) := C₀ * (1 + d ^ (-p) * (1 - u) ^ (-p))
  let M (u : ℝ) := T * W u
  let J := ∫ u in S, M u
  have hK : 0 ≤ K :=
    mul_nonneg hC₀.le (add_nonneg zero_le_one (Real.rpow_nonneg hd.le _))
  have hW (u : ℝ) (hu : u ∈ S) : 0 ≤ W u :=
    mul_nonneg hC₀.le (add_nonneg zero_le_one
      (mul_nonneg (Real.rpow_nonneg hd.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)))
  have hM (u : ℝ) (hu : u ∈ S) : 0 ≤ M u := mul_nonneg hT.le (hW u hu)
  have hMi : IntegrableOn M S volume := by
    have hi : IntegrableOn (fun u : ℝ => (1 - u) ^ (-p)) S volume := by
      have h := singularBeta_scaling (p := p) (q := 0) hp0 hp1
        (by norm_num) (by norm_num) zero_lt_one
      simpa only [neg_zero, Real.rpow_zero, mul_one] using h.1
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) S volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        intervalIntegrable_const
    exact ((hc.add (hi.const_mul (d ^ (-p)))).const_mul C₀).const_mul T
  have hJ : 0 ≤ J :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo hM)
  let C := 3 * (K + J) + 1
  have hC : 0 < C := by dsimp only [C]; linarith only [hK, hJ]
  refine ⟨C, hC, ?_⟩
  intro h F B hB hFc hFb
  let G (t u : ℝ) : dh_FirstPair Ω :=
    (t - a) • dh_heatPair hΩ H (t - (a + (t - a) * u)) (F (a + (t - a) * u))
  let Q (t : ℝ) : dh_FirstPair Ω := ∫ u in S, G t u
  let P (t : ℝ) : dh_FirstPair Ω := dh_heatPair hΩ H (t - a) h + Q t
  have htD (t : ℝ) (ht : t ∈ I) : d ≤ t - a ∧ t - a ≤ T :=
    ⟨sub_le_sub_right ht.1 _, sub_le_sub_right ht.2 _⟩
  have htpos (t : ℝ) (ht : t ∈ I) : 0 < t - a := hd.trans_le (htD t ht).1
  have hsrc (t : ℝ) (ht : t ∈ I) (u : ℝ) (hu : u ∈ S) :
      a + (t - a) * u ∈ Icc a b ∧ 0 < t - (a + (t - a) * u) := by
    have ht0 := htpos t ht
    have hlt : (t - a) * u < t - a := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hu.2 ht0
    exact ⟨⟨by linarith only [mul_pos ht0 hu.1], by linarith only [hlt, ht.2]⟩,
      by linarith only [hlt]⟩
  have hcontrol (t : ℝ) (ht : t ∈ I) (u : ℝ) (hu : u ∈ S) :
      ‖dh_heatPair hΩ H (t - (a + (t - a) * u)) (F (a + (t - a) * u))‖ ≤ W u * B ∧
      ∀ x y : ↥(closure Ω), (x : E n) ≠ (y : E n) →
        ‖(dh_heatPair hΩ H (t - (a + (t - a) * u)) (F (a + (t - a) * u))).2 x -
          (dh_heatPair hΩ H (t - (a + (t - a) * u)) (F (a + (t - a) * u))).2 y‖ ≤
          (W u * B) * ‖(x : E n) - (y : E n)‖ ^ θ := by
    let v := a + (t - a) * u
    let r := t - v
    obtain ⟨hv, hr⟩ := hsrc t ht u hu
    have hd0 : 0 < d * (1 - u) := mul_pos hd (sub_pos.mpr hu.2)
    have hrd : d * (1 - u) ≤ r := by
      have he : r = (t - a) * (1 - u) := by dsimp only [r, v]; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (htD t ht).1 (sub_nonneg.mpr hu.2.le)
    have hpow : r ^ (-p) ≤ d ^ (-p) * (1 - u) ^ (-p) := by
      rw [← Real.mul_rpow hd.le (sub_nonneg.mpr hu.2.le)]
      exact Real.rpow_le_rpow_of_nonpos hd0 hrd (neg_nonpos.mpr hp0)
    obtain ⟨hf, hb⟩ := hheat r hr (F v)
    have hbound : c1HolderNorm Ω θ (ambient Ω (H.op r (F v))) ≤ W u * B := by
      calc
        _ ≤ C₀ * (1 + r ^ (-p)) * ‖F v‖ := hb
        _ ≤ W u * ‖F v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hpow) hC₀.le)
            (norm_nonneg _)
        _ ≤ W u * B := mul_le_mul_of_nonneg_left (hFb v hv) (hW u hu)
    have hgraph := dh_heatPair_mem hΩ H hr (F v)
    have hrep := dh_heatPair_fst hΩ H hr (F v)
    have hfinite : HolderFinite Ω θ
        (dWithin Ω (ambient Ω (dh_heatPair hΩ H r (F v)).1)) := by
      rw [hrep]
      exact hf
    have hbound' : c1HolderNorm Ω θ
        (ambient Ω (dh_heatPair hΩ H r (F v)).1) ≤ W u * B := by
      rw [hrep]
      exact hbound
    exact dh_pair_holder_control hΩ hgraph hfinite hbound'
  have hGc (t : ℝ) (ht : t ∈ I) : ContinuousOn (G t) S := by
    refine ContinuousOn.const_smul (M := ℝ) ?_ _
    apply dh_heatPair_cont hn hΩ H
    · fun_prop
    · exact hFc.comp' (by fun_prop)
        (fun u hu => (hsrc t ht u hu).1)
    · exact fun u hu => (hsrc t ht u hu).2
  have hGtc (u : ℝ) (hu : u ∈ S) : ContinuousOn (fun t => G t u) I := by
    apply (continuous_id.sub continuous_const).continuousOn.smul
    apply dh_heatPair_cont hn hΩ H
    · fun_prop
    · exact hFc.comp' (by fun_prop)
        (fun t ht => (hsrc t ht u hu).1)
    · exact fun t ht => (hsrc t ht u hu).2
  have hscaled (t : ℝ) (ht : t ∈ I) (u : ℝ) (hu : u ∈ S) :
      (t - a) * (W u * B) ≤ B * M u := by
    calc
      _ ≤ T * (W u * B) :=
        mul_le_mul_of_nonneg_right (htD t ht).2 (mul_nonneg (hW u hu) hB)
      _ = _ := by dsimp only [M]; ring
  have hdom (t : ℝ) (ht : t ∈ I) (u : ℝ) (hu : u ∈ S) :
      ‖G t u‖ ≤ B * M u := by
    dsimp only [G]
    rw [norm_smul, Real.norm_of_nonneg (htpos t ht).le]
    exact (mul_le_mul_of_nonneg_left (hcontrol t ht u hu).1
      (htpos t ht).le).trans (hscaled t ht u hu)
  have hGi (t : ℝ) (ht : t ∈ I) : IntegrableOn (G t) S volume :=
    (hMi.const_mul B).mono' ((hGc t ht).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo (hdom t ht))
  have hQc : ContinuousOn Q I :=
    continuousOn_of_dominated
      (fun t ht => (hGc t ht).aestronglyMeasurable measurableSet_Ioo)
      (fun t ht => ae_restrict_of_forall_mem measurableSet_Ioo (hdom t ht))
      (hMi.const_mul B) (ae_restrict_of_forall_mem measurableSet_Ioo hGtc)
  have hQmem (t : ℝ) (ht : t ∈ I) : Q t ∈ dh_firstGraph Ω φ := by
    let : IsProbabilityMeasure (volume.restrict S) := ⟨by
      rw [Measure.restrict_apply_univ]
      simp [S, Real.volume_Ioo]⟩
    have hae : ∀ᵐ u ∂(volume.restrict S), G t u ∈ dh_firstGraph Ω φ := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
      intro u hu
      exact dh_firstGraph_smul hΩ (t - a)
        (dh_heatPair_mem hΩ H (hsrc t ht u hu).2 (F (a + (t - a) * u)))
    exact (dh_firstGraph_convex hΩ).integral_mem (dh_firstGraph_closed hΩ) hae (hGi t ht)
  have hQval (t : ℝ) (ht : t ∈ I) : (Q t).1 = duhamelFrom H a F t := by
    calc
      _ = ∫ u in S, (G t u).1 :=
        fst_integral (E := KFun Ω)
          (F := BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ))
          (μ := volume.restrict S) (f := G t) (hGi t ht)
      _ = ∫ u in S, (t - a) • H.op (t - (a + (t - a) * u)) (F (a + (t - a) * u)) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro u hu
        change (t - a) •
          (dh_heatPair hΩ H (t - (a + (t - a) * u)) (F (a + (t - a) * u))).1 = _
        rw [dh_heatPair_fst hΩ H (hsrc t ht u hu).2]
      _ = (t - a) •
          (∫ u in S, H.op (t - (a + (t - a) * u)) (F (a + (t - a) * u))) :=
        integral_smul _ _
      _ = _ := (dh_affine_rescale (fun s => H.op (t - s) (F s))
        (sub_pos.mp (htpos t ht))).symm
  have hPc : ContinuousOn P I :=
    (dh_heatPair_cont hn hΩ H (continuous_id.sub continuous_const).continuousOn
      continuousOn_const htpos).add hQc
  have hPmem (t : ℝ) (ht : t ∈ I) : P t ∈ dh_firstGraph Ω φ :=
    dh_firstGraph_add hΩ (dh_heatPair_mem hΩ H (htpos t ht) h) (hQmem t ht)
  have hPval (t : ℝ) (ht : t ∈ I) : (P t).1 = evolutionFrom H a h F t := by
    change (dh_heatPair hΩ H (t - a) h).1 + (Q t).1 = _
    rw [dh_heatPair_fst hΩ H (htpos t ht), hQval t ht]
    rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [← hPval t ht]
    exact (hPmem t ht).1
  · intro t ht
    have hl := tendsto_iff_norm_sub_tendsto_zero.mp (hPc t ht)
    have hlim : Tendsto (fun s => 2 * ‖P s - P t‖) (𝓝[I] t) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hl
    apply squeeze_zero' (Eventually.of_forall fun s =>
      add_nonneg (dh_first_sup_nonneg _) (dh_first_sup_nonneg _)) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hb := (dh_firstGraph_dist hΩ (hPmem s hs) (hPmem t ht)).1
    rw [hPval s hs, hPval t ht, dist_eq_norm] at hb
    exact hb
  · intro t ht
    let V := dh_heatPair hΩ H (t - a) h
    have hV := dh_heatPair_mem hΩ H (htpos t ht) h
    have hVrep := dh_heatPair_fst hΩ H (htpos t ht) h
    have hpw : (t - a) ^ (-p) ≤ d ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hd (htD t ht).1 (neg_nonpos.mpr hp0)
    obtain ⟨hf, hb⟩ := hheat (t - a) (htpos t ht) h
    have hfin : HolderFinite Ω θ (dWithin Ω (ambient Ω V.1)) := by
      change HolderFinite Ω θ (dWithin Ω (ambient Ω (dh_heatPair hΩ H (t - a) h).1))
      rw [hVrep]
      exact hf
    have hVb : c1HolderNorm Ω θ (ambient Ω V.1) ≤ K * ‖h‖ := by
      change c1HolderNorm Ω θ (ambient Ω (dh_heatPair hΩ H (t - a) h).1) ≤ _
      rw [hVrep]
      exact hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hpw) hC₀.le)
          (norm_nonneg _))
    obtain ⟨hVnorm, hVdiff⟩ := dh_pair_holder_control hΩ hV hfin hVb
    have hQnorm : ‖Q t‖ ≤ B * J := by
      calc
        _ ≤ ∫ u in S, B * M u :=
          norm_integral_le_of_norm_le (hMi.const_mul B)
            (ae_restrict_of_forall_mem measurableSet_Ioo (hdom t ht))
        _ = _ := integral_const_mul _ _
    let X := K * ‖h‖ + B * J
    have hX : 0 ≤ X := add_nonneg (mul_nonneg hK (norm_nonneg _)) (mul_nonneg hB hJ)
    have hPnorm : ‖P t‖ ≤ X :=
      (norm_add_le V (Q t)).trans (add_le_add hVnorm hQnorm)
    have hz : (0 : dh_FirstPair Ω) ∈ dh_firstGraph Ω φ := by
      simpa only [zero_smul] using dh_firstGraph_smul hΩ (0 : ℝ) (hPmem t ht)
    have hc1 := (dh_firstGraph_dist hΩ (hPmem t ht) hz).1
    change c1Norm Ω (ambient Ω ((P t).1 - 0)) ≤ 2 * dist (P t) 0 at hc1
    rw [sub_zero, dist_zero_right] at hc1
    have hinc (x y : ↥(closure Ω)) (hxy : (x : E n) ≠ (y : E n)) :
        ‖(Q t).2 x - (Q t).2 y‖ ≤ B * J * ‖(x : E n) - (y : E n)‖ ^ θ := by
      let q := ‖(x : E n) - (y : E n)‖ ^ θ
      have hq : 0 ≤ q := Real.rpow_nonneg (norm_nonneg _) _
      let L₀ : BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ) →L[ℝ]
          (E n →L[ℝ] ℝ) :=
        BoundedContinuousFunction.evalCLM ℝ x - BoundedContinuousFunction.evalCLM ℝ y
      let L : dh_FirstPair Ω →L[ℝ] (E n →L[ℝ] ℝ) :=
        L₀.comp
          (ContinuousLinearMap.snd ℝ (KFun Ω)
            (BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ)))
      have hL (z : dh_FirstPair Ω) : L z = z.2 x - z.2 y := by
        rfl
      have hpoint (u : ℝ) (hu : u ∈ S) : ‖L (G t u)‖ ≤ q * (B * M u) := by
        dsimp only [G]
        rw [map_smul, norm_smul, Real.norm_of_nonneg (htpos t ht).le, hL]
        calc
          _ ≤ (t - a) * ((W u * B) * q) :=
            mul_le_mul_of_nonneg_left ((hcontrol t ht u hu).2 x y hxy) (htpos t ht).le
          _ = ((t - a) * (W u * B)) * q := by ring
          _ ≤ (B * M u) * q := mul_le_mul_of_nonneg_right (hscaled t ht u hu) hq
          _ = _ := mul_comm _ _
      rw [← hL (Q t)]
      change ‖L (∫ u in S, G t u)‖ ≤ B * J * q
      rw [← L.integral_comp_comm (hGi t ht)]
      calc
        _ ≤ ∫ u in S, q * (B * M u) :=
          norm_integral_le_of_norm_le ((hMi.const_mul B).const_mul q)
            (ae_restrict_of_forall_mem measurableSet_Ioo hpoint)
        _ = _ := by rw [integral_const_mul, integral_const_mul]; ring
    have hsp (x : E n) (hx : x ∈ closure Ω) (y : E n) (hy : y ∈ closure Ω)
        (hxy : x ≠ y) :
        ‖dWithin Ω (ambient Ω (P t).1) x - dWithin Ω (ambient Ω (P t).1) y‖ ≤
          X * ‖x - y‖ ^ θ := by
      let x' : ↥(closure Ω) := ⟨x, hx⟩
      let y' : ↥(closure Ω) := ⟨y, hy⟩
      rw [← (hPmem t ht).2.2 x', ← (hPmem t ht).2.2 y']
      change ‖(V.2 x' + (Q t).2 x') - (V.2 y' + (Q t).2 y')‖ ≤ _
      have he : (V.2 x' + (Q t).2 x') - (V.2 y' + (Q t).2 y') =
          (V.2 x' - V.2 y') + ((Q t).2 x' - (Q t).2 y') := by abel
      rw [he]
      calc
        _ ≤ ‖V.2 x' - V.2 y'‖ + ‖(Q t).2 x' - (Q t).2 y'‖ := norm_add_le _ _
        _ ≤ K * ‖h‖ * ‖x - y‖ ^ θ + B * J * ‖x - y‖ ^ θ :=
          add_le_add (hVdiff x' y' hxy) (hinc x' y' hxy)
        _ = _ := by dsimp only [X]; ring
    obtain ⟨hfinite, hsemi⟩ := dh_jet_holder_from hX hsp
    rw [← hPval t ht]
    refine ⟨hfinite, ?_⟩
    unfold c1HolderNorm
    calc
      _ ≤ 2 * X + X := add_le_add
        (hc1.trans (mul_le_mul_of_nonneg_left hPnorm (by norm_num))) hsemi
      _ ≤ C * (‖h‖ + B) := by
        dsimp only [C, X]
        nlinarith only [norm_nonneg h, hB, mul_nonneg hK hB, mul_nonneg hJ (norm_nonneg h)]
/-- A bounded-continuous second jet on the closed domain. -/
 abbrev dh_SecondTrace (Ω : Set (E n)) :=
  BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] (E n →L[ℝ] ℝ))
/-- The first-jet pair with its second derivative appended. -/
 abbrev dh_SecondPair (Ω : Set (E n)) := dh_FirstPair Ω × dh_SecondTrace Ω
/-- Continuity of addition follows from the abstract seminormed-group structure. -/
 lemma dh_window_normed_continuousAdd {Y : Type*} [SeminormedAddCommGroup Y] :
    ContinuousAdd Y :=
  inferInstance
/-- Continuity of scalar multiplication follows from the abstract normed-space
structure, without searching through the concrete second-jet type. -/
 lemma dh_window_normed_continuousSMul {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] : ContinuousSMul ℝ Y :=
  inferInstance
/-- Use the canonical product normed-group structure for the first two traces. -/
local instance (priority := 2000) dh_window_firstNormedGroup (Ω : Set (E n)) :
    NormedAddCommGroup (dh_FirstPair Ω) :=
  Prod.normedAddCommGroup
/-- Cache the canonical seminormed product structure for the first two traces. -/
local instance (priority := 2000) dh_window_firstSeminormedGroup (Ω : Set (E n)) :
    SeminormedAddCommGroup (dh_FirstPair Ω) :=
  Prod.seminormedAddCommGroup
/-- Use the canonical real normed-space structure for the first two traces. -/
local instance (priority := 2000) dh_window_firstNormedSpace (Ω : Set (E n)) :
    NormedSpace ℝ (dh_FirstPair Ω) :=
  Prod.normedSpace
/-- Use the canonical product normed-group structure for all three traces. -/
local instance (priority := 2000) dh_window_secondNormedGroup (Ω : Set (E n)) :
    NormedAddCommGroup (dh_SecondPair Ω) :=
  Prod.normedAddCommGroup
/-- Cache the seminormed product structure for all three traces. -/
local instance (priority := 2000) dh_window_secondSeminormedGroup (Ω : Set (E n)) :
    SeminormedAddCommGroup (dh_SecondPair Ω) :=
  Prod.seminormedAddCommGroup
/-- Use the canonical real normed-space structure on the second-jet product. -/
local instance (priority := 2000) dh_window_secondNormedSpace (Ω : Set (E n)) :
    NormedSpace ℝ (dh_SecondPair Ω) :=
  Prod.normedSpace
/-- Supply continuity of addition on the second-jet product directly. -/
local instance (priority := 2000) dh_window_secondContinuousAdd (Ω : Set (E n)) :
    ContinuousAdd (dh_SecondPair Ω) :=
  @dh_window_normed_continuousAdd (dh_SecondPair Ω) (dh_window_secondSeminormedGroup Ω)
/-- Supply continuity of scalar multiplication on the second-jet product directly. -/
local instance (priority := 2000) dh_window_secondContinuousSMul (Ω : Set (E n)) :
    ContinuousSMul ℝ (dh_SecondPair Ω) :=
  @dh_window_normed_continuousSMul (dh_SecondPair Ω) (dh_window_secondSeminormedGroup Ω)
    (dh_window_secondNormedSpace Ω)
/-- The bounded first derivative trace is complete. -/
local instance (priority := 2000) dh_window_firstTraceComplete (Ω : Set (E n)) :
    CompleteSpace (BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ)) :=
  BoundedContinuousFunction.instCompleteSpace
/-- The bounded second derivative trace is complete. -/
local instance (priority := 2000) dh_window_secondTraceComplete (Ω : Set (E n)) :
    CompleteSpace (dh_SecondTrace Ω) :=
  BoundedContinuousFunction.instCompleteSpace
/-- Completeness of the value and first derivative product. -/
local instance (priority := 2000) dh_window_firstPairComplete (Ω : Set (E n)) :
    CompleteSpace (dh_FirstPair Ω) :=
  inferInstanceAs (CompleteSpace
    (KFun Ω × BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ)))
/-- Completeness of the product with the second derivative appended. -/
local instance (priority := 2000) dh_window_secondPairComplete (Ω : Set (E n)) :
    CompleteSpace (dh_SecondPair Ω) :=
  inferInstanceAs (CompleteSpace (dh_FirstPair Ω × dh_SecondTrace Ω))
end Chemotaxis.HigherDim.Existence
end
end


