-- Prove2me | solution 1 for OTSensitivity.MaxFun.Supplement.theorem_11
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:56.248909+00:00
-- url     : https://prove2.me/submissions/6619b8a7-04f7-45d8-b07d-5e23af80577a

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_99.hex_d2.Def_OTSensitivity_MaxFun_Setting
import Definitions.hex_9d.hex_da.Def_OTSensitivity_Info_Setting
import Definitions.hex_43.hex_d4.Def_OTSensitivity_Info_InjectiveAE
import Definitions.hex_7c.hex_40.Def_OTSensitivity_MaxFun_Supplement_Entropic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

open OTSensitivity
open OTSensitivity.MaxFun
open OTSensitivity.MaxFun.Supplement

/-- Theorem 11, p. 11, for `ε > 0`:
1. (27) `ξ^K(Y, X | 𝓕) ≤ ξ^{K_ε}(Y, X | 𝓕) ≤ 𝕄^K[Y]`, so `ξ^{K_ε}(Y, X | 𝓕) < ∞` if `𝕄^K[Y] < ∞`;
2. functional dependence on `(X, 𝓕)` implies `ξ^{K_ε}(Y, X | 𝓕) = 𝕄^K[Y]`; conversely, if
   `𝕄^K[Y] < ∞` (disclosed correction: the assumption of Theorem 5), equality implies functional
   dependence;
3. the analogues of Theorem 8 for `ξ^{K_ε}`: (23) `ξ^{K_ε}(Y, X | 𝓕) ≤ ξ^{K_ε}(Y, X)`; (24)
   `ξ^{K_ε}(Y, g ∘ X) ≤ ξ^{K_ε}(Y, X)` and `ξ^{K_ε}(Y, g ∘ X) = ξ^{K_ε}(Y, X | σ(g))` for a Borel
   `g : 𝒳 → 𝒰` into a Polish space; equality `ξ^{K_ε}(Y, X) = ξ^{K_ε}(Y, g ∘ X)` when `g` is
   injective `µ`-a.e.;
4. the analogue of Theorem 9: `ξ^{K_ε}(Y, X | 𝓕ₙ) → ξ^{K_ε}(Y, X | ⋁ₙ 𝓕ₙ)` for increasing `(𝓕ₙ)`.
Every statement holds for every version of every conditional distribution involved. -/
theorem solution {Ω 𝒳 𝒴 𝒰 : Type*} [MeasurableSpace Ω]
    (F : MeasurableSpace 𝒳) (Fs : ℕ → MeasurableSpace 𝒳)
    [TopologicalSpace 𝒳] [PolishSpace 𝒳] [m𝒳 : MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    [TopologicalSpace 𝒰] [PolishSpace 𝒰] [m𝒰 : MeasurableSpace 𝒰] [BorelSpace 𝒰]
    (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : OTSensitivity.MaxFun.IsCost k)
    (ε : ℝ≥0) (hε : 0 < ε)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → 𝒳) (Y : Ω → 𝒴) (hX : Measurable X) (hY : Measurable Y)
    (hF : F ≤ m𝒳) (κF : Kernel 𝒳 𝒴) (hκF : OTSensitivity.Info.IsCondDistrib P X Y F κF)
    (κ : Kernel 𝒳 𝒴) (hκ : OTSensitivity.Info.IsCondDistrib P X Y m𝒳 κ)
    (g : 𝒳 → 𝒰) (hg : Measurable g)
    (κU : Kernel 𝒰 𝒴) (hκU : OTSensitivity.Info.IsCondDistrib P (g ∘ X) Y m𝒰 κU)
    (κg : Kernel 𝒳 𝒴)
    (hκg : OTSensitivity.Info.IsCondDistrib P X Y (MeasurableSpace.comap g m𝒰) κg)
    (hmono : Monotone Fs) (hle : ∀ n, Fs n ≤ m𝒳)
    (κs : ℕ → Kernel 𝒳 𝒴) (hκs : ∀ n, OTSensitivity.Info.IsCondDistrib P X Y (Fs n) (κs n))
    (κsup : Kernel 𝒳 𝒴) (hκsup : OTSensitivity.Info.IsCondDistrib P X Y (⨆ n, Fs n) κsup) :
    -- (27) and the finiteness remark
    (OTSensitivity.MaxFun.xi k P X Y κF ≤ xiEps k ε P X Y κF ∧
      xiEps k ε P X Y κF ≤ OTSensitivity.MaxFun.MK k (P.map Y) ∧
      (OTSensitivity.MaxFun.MK k (P.map Y) < ⊤ → xiEps k ε P X Y κF < ⊤)) ∧
    -- max-functionality
    (OTSensitivity.MaxFun.IsFunctionallyDependent P X Y F →
      xiEps k ε P X Y κF = OTSensitivity.MaxFun.MK k (P.map Y)) ∧
    (OTSensitivity.MaxFun.MK k (P.map Y) < ⊤ →
      xiEps k ε P X Y κF = OTSensitivity.MaxFun.MK k (P.map Y) →
      OTSensitivity.MaxFun.IsFunctionallyDependent P X Y F) ∧
    -- Theorem 8 for ξ^{K_ε}: (23)
    xiEps k ε P X Y κF ≤ xiEps k ε P X Y κ ∧
    -- Theorem 8 for ξ^{K_ε}: (24) and the injective case
    (xiEps k ε P (g ∘ X) Y κU ≤ xiEps k ε P X Y κ ∧
      xiEps k ε P (g ∘ X) Y κU = xiEps k ε P X Y κg ∧
      (OTSensitivity.Info.IsInjectiveAE (P.map X) g →
        xiEps k ε P X Y κ = xiEps k ε P (g ∘ X) Y κU)) ∧
    -- Theorem 9 for ξ^{K_ε}: (25)
    Tendsto (fun n => xiEps k ε P X Y (κs n)) atTop (𝓝 (xiEps k ε P X Y κsup)) := by
      have lscc : ∀ (ν : Measure 𝒴) [IsProbabilityMeasure ν],
          (∀ (νs : ℕ → Measure 𝒴) (ν' : Measure 𝒴), (∀ n, IsProbabilityMeasure (νs n)) →
            IsProbabilityMeasure ν' →
            (∀ φ : BoundedContinuousFunction 𝒴 ℝ, Tendsto (fun n => ∫ y, φ y ∂(νs n)) atTop (𝓝 (∫ y, φ y ∂ν'))) →
            entropicTransportCost k ε ν ν' ≤ liminf (fun n => entropicTransportCost k ε ν (νs n)) atTop) ∧
          (∀ (ν₁ ν₂ : Measure 𝒴), IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              entropicTransportCost k ε ν (ENNReal.ofReal (1 - t) • ν₁ + ENNReal.ofReal t • ν₂) ≤
                ENNReal.ofReal (1 - t) * entropicTransportCost k ε ν ν₁ +
                  ENNReal.ofReal t * entropicTransportCost k ε ν ν₂) := by
        intro ν _
        have fenchel : ∀ x p : ℝ, 0 ≤ x → x * p - (Real.exp p - 1) ≤ InformationTheory.klFun x := by
          intro x p hx
          rw [InformationTheory.klFun_apply]
          rcases hx.eq_or_lt with h | h
          · rw [← h]; have := Real.exp_pos p; simp; linarith
          · have h1 : Real.exp p = x * Real.exp (p - Real.log x) := by
              rw [Real.exp_sub, Real.exp_log h]; field_simp
            have h2 := Real.add_one_le_exp (p - Real.log x)
            have h3 := mul_le_mul_of_nonneg_left h2 hx
            rw [h1]; nlinarith

        have upper
           : ∀ (μ ν : Measure (𝒴 × 𝒴)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (φ : BoundedContinuousFunction (𝒴 × 𝒴) ℝ),
           ENNReal.ofReal (∫ z, φ z ∂μ - ∫ z, (Real.exp (φ z) - 1) ∂ν) ≤ InformationTheory.klDiv μ ν := by
          intro μ ν _ _ φ
          by_cases hac : μ ≪ ν
          swap
          · rw [InformationTheory.klDiv_of_not_ac hac]; exact le_top
          by_cases hint : Integrable (llr μ ν) μ
          swap
          · rw [InformationTheory.klDiv_of_not_integrable hint]; exact le_top
          have hk := (InformationTheory.integrable_klFun_rnDeriv_iff hac).2 hint
          rw [InformationTheory.klDiv_eq_integral_klFun, if_pos ⟨hac, hint⟩]
          apply ENNReal.ofReal_le_ofReal
          have hφ : Integrable (fun z => φ z) μ := φ.integrable μ
          have hexp : Integrable (fun z => Real.exp (φ z) - 1) ν := by
            refine Integrable.of_bound (C := Real.exp ‖φ‖ + 1) (by fun_prop) (ae_of_all _ fun z => ?_)
            have h1 : φ z ≤ ‖φ‖ := (le_abs_self _).trans (φ.norm_coe_le_norm z)
            have h2 := Real.exp_le_exp.2 h1
            have h3 := Real.exp_pos (φ z)
            rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [Real.exp_pos ‖φ‖]
          have hmul : Integrable (fun z => (μ.rnDeriv ν z).toReal * φ z) ν := by
            have := (integrable_rnDeriv_smul_iff (E := ℝ) (f := fun z => φ z) hac).2 hφ
            simpa [smul_eq_mul] using this
          have he : ∫ z, φ z ∂μ = ∫ z, (μ.rnDeriv ν z).toReal * φ z ∂ν := by
            have := integral_rnDeriv_smul (f := fun z => φ z) hac
            simpa [smul_eq_mul] using this.symm
          rw [he, ← integral_sub hmul hexp]
          exact integral_mono (hmul.sub hexp) hk fun z => fenchel _ _ ENNReal.toReal_nonneg

        have approx
           : ∀ (μ ν : Measure (𝒴 × 𝒴)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (S : ℝ≥0∞),
           (∀ φ : BoundedContinuousFunction (𝒴 × 𝒴) ℝ, ENNReal.ofReal (∫ z, φ z ∂μ - ∫ z, (Real.exp (φ z) - 1) ∂ν) ≤ S) →
           ∀ (f : (𝒴 × 𝒴) → ℝ) (C : ℝ), 0 ≤ C → Measurable f → (∀ z, |f z| ≤ C) →
           ENNReal.ofReal (∫ z, f z ∂μ - ∫ z, (Real.exp (f z) - 1) ∂ν) ≤ S := by
          intro μ ν _ _ S hS f C hC hf hfC
          let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (𝒴 × 𝒴)
          have key : ∀ ε : ℝ, 0 < ε → ∃ g : BoundedContinuousFunction (𝒴 × 𝒴) ℝ,
              ∫ z, f z ∂μ - ∫ z, (Real.exp (f z) - 1) ∂ν ≤
              (∫ z, g z ∂μ - ∫ z, (Real.exp (g z) - 1) ∂ν) + (1 + Real.exp C) * ε := by
            intro ε hε
            have hfi : Integrable f (μ + ν) :=
              Integrable.of_bound (C := C) hf.aestronglyMeasurable (ae_of_all _ hfC)
            obtain ⟨g0, hg0, hg0i⟩ := hfi.exists_boundedContinuous_integral_sub_le hε
            let g : BoundedContinuousFunction (𝒴 × 𝒴) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
              (fun z => max (-C) (min C (g0 z))) (by fun_prop) C (by
                intro z
                rw [Real.norm_eq_abs, abs_le]
                exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
            have hgz : ∀ z, g z = max (-C) (min C (g0 z)) := fun z => rfl
            have hgC : ∀ z, |g z| ≤ C := by
                intro z
                rw [hgz, abs_le]
                exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
            have hfg : ∀ z, |f z - g z| ≤ |f z - g0 z| := by
              intro z
              have hh := abs_le.1 (hfC z)
              have h2 : f z = max (-C) (min C (f z)) := by rw [min_eq_right hh.2, max_eq_right hh.1]
              rw [hgz]
              conv_lhs => rw [h2]
              exact (abs_max_sub_max_le_max _ _ _ _).trans (by
                simp only [sub_self, abs_zero]
                refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
                simp)
            have hexpC : ∀ a b : ℝ, |a| ≤ C → |b| ≤ C → Real.exp b - Real.exp a ≤ Real.exp C * |a - b| := by
              intro a b ha hb
              have h1 := Real.add_one_le_exp (a - b)
              have h2 : Real.exp a = Real.exp b * Real.exp (a - b) := by rw [← Real.exp_add]; ring_nf
              have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos b).le
              have h4 : Real.exp b ≤ Real.exp C := Real.exp_le_exp.2 ((le_abs_self _).trans hb)
              have h5 : b - a ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self _
              have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos b).le
              have h7 := mul_le_mul_of_nonneg_right h4 (abs_nonneg (a-b))
              nlinarith
            have hd : Integrable (fun z => |f z - g z|) (μ + ν) := (hfi.sub (g.integrable _)).abs
            have hdle : ∫ z, |f z - g z| ∂(μ+ν) ≤ ε := by
              refine le_trans ?_ hg0
              exact integral_mono hd (hfi.sub hg0i).norm hfg
            have hdμ : Integrable (fun z => |f z - g z|) μ := hd.left_of_add_measure
            have hdν : Integrable (fun z => |f z - g z|) ν := hd.right_of_add_measure
            rw [integral_add_measure hdμ hdν] at hdle
            have p1 : 0 ≤ ∫ z, |f z - g z| ∂μ := integral_nonneg fun _ => abs_nonneg _
            have p2 : 0 ≤ ∫ z, |f z - g z| ∂ν := integral_nonneg fun _ => abs_nonneg _
            have hei : ∀ h : (𝒴 × 𝒴) → ℝ, Measurable h → (∀ z, |h z| ≤ C) → Integrable (fun z => Real.exp (h z) - 1) ν := by
              intro h hm hb
              refine Integrable.of_bound (C := Real.exp C + 1)
                (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => ?_)
              have h1 : h z ≤ C := (le_abs_self _).trans (hb z)
              have h2 := Real.exp_le_exp.2 h1
              have h3 := Real.exp_pos (h z)
              rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [Real.exp_pos C]
            have q1 : ∫ z, f z ∂μ - ∫ z, g z ∂μ ≤ ∫ z, |f z - g z| ∂μ := by
              rw [← integral_sub hfi.left_of_add_measure (g.integrable _)]
              exact integral_mono (hfi.left_of_add_measure.sub (g.integrable _)) hdμ fun z => le_abs_self _
            have hgm : Measurable (fun z => g z) := g.continuous.measurable
            have q2 : ∫ z, (Real.exp (g z) - 1) ∂ν - ∫ z, (Real.exp (f z) - 1) ∂ν ≤
                Real.exp C * ∫ z, |f z - g z| ∂ν := by
              rw [← integral_sub (hei _ hgm hgC) (hei _ hf hfC), ← integral_const_mul]
              refine integral_mono ((hei _ hgm hgC).sub (hei _ hf hfC)) (hdν.const_mul _) fun z => ?_
              have := hexpC _ _ (hfC z) (hgC z)
              simp only
              linarith
            refine ⟨g, ?_⟩
            have := Real.exp_pos C
            nlinarith
          refine ENNReal.le_of_forall_pos_le_add ?_
          intro δ hδ _
          have hD : 0 < 1 + Real.exp C := by positivity
          obtain ⟨g, hg⟩ := key (δ / (1 + Real.exp C)) (by positivity)
          rw [mul_div_cancel₀ _ hD.ne'] at hg
          refine (ENNReal.ofReal_le_ofReal hg).trans (ENNReal.ofReal_add_le.trans ?_)
          rw [ENNReal.ofReal_coe_nnreal]
          gcongr
          exact hS g

        have lower
           : ∀ (μ ν : Measure (𝒴 × 𝒴)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (S : ℝ≥0∞),
           (∀ φ : BoundedContinuousFunction (𝒴 × 𝒴) ℝ, ENNReal.ofReal (∫ z, φ z ∂μ - ∫ z, (Real.exp (φ z) - 1) ∂ν) ≤ S) →
           InformationTheory.klDiv μ ν ≤ S := by
          intro μ ν _ _ S hS
          have H := approx μ ν S hS
          by_cases hac : μ ≪ ν
          swap
          · have : ∃ A, MeasurableSet A ∧ ν A = 0 ∧ μ A ≠ 0 := by
              by_contra hcon
              push Not at hcon
              exact hac (Measure.AbsolutelyContinuous.mk fun s hs h => hcon s hs h)
            obtain ⟨A, hA, hν, hμ⟩ := this
            have hpos : 0 < μ.real A := ENNReal.toReal_pos hμ (measure_ne_top _ _)
            have hb : ∀ n : ℕ, ENNReal.ofReal (n * μ.real A) ≤ S := by
              intro n
              have := H (A.indicator fun _ => (n : ℝ)) n (by positivity) (measurable_const.indicator hA) (by
                intro z
                by_cases hz : z ∈ A <;> simp [hz])
              rw [integral_indicator_const _ hA] at this
              have h0 : ∫ z, (Real.exp (A.indicator (fun _ => (n : ℝ)) z) - 1) ∂ν = 0 := by
                rw [integral_eq_zero_of_ae]
                have : ∀ᵐ z ∂ν, z ∉ A := measure_eq_zero_iff_ae_notMem.1 hν
                filter_upwards [this] with z hz
                simp [hz]
              rw [h0, sub_zero, smul_eq_mul, mul_comm] at this
              exact this
            have : S = ⊤ := by
              by_contra hne
              obtain ⟨n, hn⟩ := exists_nat_gt (S.toReal / μ.real A)
              have h1 := hb n
              rw [ENNReal.ofReal_le_iff_le_toReal hne] at h1
              rw [div_lt_iff₀ hpos] at hn
              linarith
            rw [this]; exact le_top
          · rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac]
            set F : (𝒴 × 𝒴) → ℝ := fun z => (μ.rnDeriv ν z).toReal with hF
            have hFm : Measurable F := by fun_prop
            have hF0 : ∀ z, 0 ≤ F z := fun z => ENNReal.toReal_nonneg
            have hFi : Integrable F ν := Measure.integrable_toReal_rnDeriv
            let u : ℕ → ℝ → ℝ := fun n x => max (1 / ((n:ℝ) + 1)) (min ((n:ℝ) + 1) x)
            have hn1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
              have : (0:ℝ) ≤ n := Nat.cast_nonneg n
              linarith
            have hn2 : ∀ n : ℕ, 1 / ((n:ℝ) + 1) ≤ 1 := fun n => by
              rw [div_le_one (by linarith [hn1 n])]; exact hn1 n
            have hn3 : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 1) := fun n => by
              have := hn1 n
              positivity
            have hu1 : ∀ (n:ℕ) (x:ℝ), 1 / ((n:ℝ) + 1) ≤ u n x := fun (n:ℕ) (x:ℝ) => le_max_left _ _
            have hu2 : ∀ (n:ℕ) (x:ℝ), u n x ≤ (n:ℝ) + 1 := fun n x => max_le ((hn2 n).trans (hn1 n)) (min_le_left _ _)
            have hu0 : ∀ (n:ℕ) (x:ℝ), 0 < u n x := fun n x => (hn3 n).trans_le (hu1 n x)
            have hum : ∀ n, Measurable (u n) := fun n => by fun_prop
            let G : ℕ → ℝ → ℝ := fun n x => x * Real.log (u n x) - (u n x - 1)
            have hG0 : ∀ (n:ℕ) (x:ℝ), 0 ≤ x → 0 ≤ G n x := by
              intro n x hx
              have h1 := InformationTheory.klFun_nonneg (hu0 n x).le
              rw [InformationTheory.klFun_apply] at h1
              have h2 : 0 ≤ (x - u n x) * Real.log (u n x) := by
                rcases lt_trichotomy x (u n x) with h | h | h
                · have : u n x ≤ 1 := by
                    by_contra hc
                    push Not at hc
                    have h3 : u n x ≤ x := by
                      have h4 : u n x = min ((n:ℝ)+1) x := by
                        rcases max_choice (1 / ((n:ℝ) + 1)) (min ((n:ℝ) + 1) x) with h | h
                        · exfalso
                          have : u n x = 1 / ((n:ℝ)+1) := h
                          linarith [hn2 n]
                        · exact h
                      rw [h4]; exact min_le_right _ _
                    linarith
                  have := Real.log_nonpos (hu0 n x).le this
                  nlinarith
                · rw [← h]; simp
                · have : 1 ≤ u n x := by
                    by_contra hc
                    push Not at hc
                    have h3 : min ((n:ℝ)+1) x ≤ u n x := le_max_right _ _
                    rcases min_choice ((n:ℝ)+1) x with h' | h'
                    · rw [h'] at h3; linarith [hn1 n]
                    · rw [h'] at h3; linarith
                  have := Real.log_nonneg this
                  nlinarith
              show 0 ≤ x * Real.log (u n x) - (u n x - 1)
              nlinarith
            have hGt : ∀ x, 0 ≤ x → Tendsto (fun n => G n x) atTop (𝓝 (InformationTheory.klFun x)) := by
              intro x hx
              rcases hx.eq_or_lt with h | h
              · have : ∀ n, G n x = 1 - 1 / ((n:ℝ) + 1) := by
                  intro n
                  have h1 : u n x = 1 / ((n:ℝ) + 1) := by
                    show max _ _ = _
                    rw [← h, min_eq_right (by linarith [hn1 n]), max_eq_left (hn3 n).le]
                  show x * Real.log (u n x) - (u n x - 1) = _
                  rw [h1, ← h]; ring
                simp_rw [this]
                rw [← h, InformationTheory.klFun_zero]
                simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
              · apply tendsto_const_nhds.congr'
                have e1 : ∀ᶠ n : ℕ in atTop, 1 / ((n:ℝ) + 1) < x :=
                  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const h
                have e2 : ∀ᶠ n : ℕ in atTop, x < (n:ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop x
                filter_upwards [e1, e2] with n h1 h2
                have h3 : u n x = x := by
                  show max _ _ = _
                  rw [min_eq_right (by linarith), max_eq_right h1.le]
                show _ = x * Real.log (u n x) - (u n x - 1)
                rw [h3, InformationTheory.klFun_apply]; ring
            have hGm : ∀ n, Measurable (G n) := fun n =>
              (measurable_id.mul (Real.measurable_log.comp (hum n))).sub ((hum n).sub_const 1)
            have hlim : ∀ z, ENNReal.ofReal (InformationTheory.klFun (F z)) =
                liminf (fun n => ENNReal.ofReal (G n (F z))) atTop := by
              intro z
              exact ((ENNReal.continuous_ofReal.tendsto _).comp (hGt _ (hF0 z))).liminf_eq.symm
            calc ∫⁻ z, ENNReal.ofReal (InformationTheory.klFun (F z)) ∂ν
                = ∫⁻ z, liminf (fun n => ENNReal.ofReal (G n (F z))) atTop ∂ν := by simp_rw [hlim]
              _ ≤ liminf (fun n => ∫⁻ z, ENNReal.ofReal (G n (F z)) ∂ν) atTop :=
                  lintegral_liminf_le fun n => ENNReal.measurable_ofReal.comp ((hGm n).comp hFm)
              _ ≤ S := by
                refine liminf_le_of_le (by isBoundedDefault) ?_
                intro b hb
                obtain ⟨n, hn⟩ := hb.exists
                refine hn.trans ?_
                have hlogb : ∀ z, |Real.log (u n (F z))| ≤ Real.log ((n:ℝ) + 1) := by
                  intro z
                  rw [abs_le]
                  constructor
                  · rw [← Real.log_inv, ← one_div]
                    exact Real.log_le_log (hn3 n) (hu1 _ _)
                  · exact Real.log_le_log (hu0 _ _) (hu2 _ _)
                have hm : Measurable (fun z => Real.log (u n (F z))) :=
                  Real.measurable_log.comp ((hum n).comp hFm)
                have h1 := H (fun z => Real.log (u n (F z))) (Real.log ((n:ℝ)+1))
                  (Real.log_nonneg (hn1 n)) hm hlogb
                have hli : Integrable (fun z => Real.log (u n (F z))) μ :=
                  Integrable.of_bound (C := Real.log ((n:ℝ) + 1)) hm.aestronglyMeasurable (ae_of_all _ hlogb)
                have hmul : Integrable (fun z => F z * Real.log (u n (F z))) ν := by
                  have := (integrable_rnDeriv_smul_iff (E := ℝ) (f := fun z => Real.log (u n (F z))) hac).2 hli
                  simpa [smul_eq_mul] using this
                have he : ∫ z, Real.log (u n (F z)) ∂μ = ∫ z, F z * Real.log (u n (F z)) ∂ν := by
                  have := integral_rnDeriv_smul (f := fun z => Real.log (u n (F z))) hac
                  simpa [smul_eq_mul] using this.symm
                have hui : Integrable (fun z => u n (F z) - 1) ν := by
                  refine Integrable.of_bound (C := (n:ℝ) + 2)
                    (((hum n).comp hFm).sub_const 1).aestronglyMeasurable (ae_of_all _ fun z => ?_)
                  rw [Real.norm_eq_abs, abs_le]
                  have := hu0 n (F z)
                  have := hu2 n (F z)
                  have := hn1 n
                  constructor <;> linarith
                simp only [Real.exp_log (hu0 _ _)] at h1
                rw [he, ← integral_sub hmul hui] at h1
                have h2 := ofReal_integral_eq_lintegral_ofReal (hmul.sub hui) (ae_of_all _ fun z => hG0 n _ (hF0 z))
                exact h2.symm.le.trans h1
        have dual : ∀ (μ ν : Measure (𝒴 × 𝒴)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
            InformationTheory.klDiv μ ν = ⨆ φ : BoundedContinuousFunction (𝒴 × 𝒴) ℝ,
              ENNReal.ofReal (∫ z, φ z ∂μ - ∫ z, (Real.exp (φ z) - 1) ∂ν) := by
          intro μ ν _ _
          apply le_antisymm
          · exact lower μ ν _ fun φ => le_iSup (fun φ : BoundedContinuousFunction (𝒴 × 𝒴) ℝ =>
              ENNReal.ofReal (∫ z, φ z ∂μ - ∫ z, (Real.exp (φ z) - 1) ∂ν)) φ
          · exact iSup_le fun φ => upper μ ν φ
        have hkm : Measurable (fun w : 𝒴 × 𝒴 => k w.1 w.2) := hk.1.measurable
        constructor
        · intro νs ν' hνs hν' hconv
          apply le_of_forall_gt_imp_ge_of_dense
          intro a ha
          have hfreq : ∃ᶠ n in atTop, entropicTransportCost k ε ν (νs n) < a :=
            frequently_lt_of_liminf_lt (by isBoundedDefault) ha
          let S : Set ℕ := {n | entropicTransportCost k ε ν (νs n) < a}
          let P : Measure 𝒴 → Measure (𝒴 × 𝒴) → Prop := fun ρ π =>
            IsProbabilityMeasure π ∧ π.map Prod.fst = ν ∧ π.map Prod.snd = ρ
          have hex : ∀ n, ∃ π : ProbabilityMeasure (𝒴 × 𝒴), P (νs n) π ∧ (n ∈ S →
              (∫⁻ w, k w.1 w.2 ∂(π : Measure (𝒴 × 𝒴))) + (ε : ℝ≥0∞) *
                InformationTheory.klDiv (π : Measure (𝒴 × 𝒴)) (ν.prod (νs n)) < a) := by
            intro n
            have := hνs n
            by_cases hn : n ∈ S
            · have hn' : entropicTransportCost k ε ν (νs n) < a := hn
              unfold entropicTransportCost at hn'
              simp only [iInf_lt_iff] at hn'
              obtain ⟨π, hπ, hlt⟩ := hn'
              exact ⟨⟨π, hπ.1⟩, hπ, fun _ => hlt⟩
            · exact ⟨⟨ν.prod (νs n), inferInstance⟩,
                ⟨ProbabilityMeasure.instIsProbabilityMeasureToMeasure _, by simp, by simp⟩,
                fun h => absurd h hn⟩
          choose π hπ hπa using hex
          let F : Filter ℕ := atTop ⊓ 𝓟 S
          have hF : F.NeBot := frequently_mem_iff_neBot.1 hfreq
          let U : Ultrafilter ℕ := Ultrafilter.of F
          have hUF : (U : Filter ℕ) ≤ F := Ultrafilter.of_le F
          have hUtop : (U : Filter ℕ) ≤ atTop := hUF.trans inf_le_left
          have hUS : ∀ᶠ n in (U : Filter ℕ), n ∈ S :=
            (hUF.trans inf_le_right) (mem_principal_self S)
          let N : ℕ → ProbabilityMeasure 𝒴 := fun n => ⟨νs n, hνs n⟩
          let N' : ProbabilityMeasure 𝒴 := ⟨ν', hν'⟩
          let V : ProbabilityMeasure 𝒴 := ⟨ν, inferInstance⟩
          have hN : Tendsto N atTop (𝓝 N') :=
            ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hconv
          -- tightness of marginals
          have tight2 : IsTightMeasureSet {ρ : Measure 𝒴 | ∃ μ ∈ Set.range N, (μ : Measure 𝒴) = ρ} := by
            let _ := TopologicalSpace.upgradeIsCompletelyMetrizable 𝒴
            apply isTightMeasureSet_of_isCompact_closure
            refine hN.isCompact_insert_range.closure_of_subset ?_
            exact Set.subset_insert _ _
          have tight : IsTightMeasureSet {ρ : Measure (𝒴 × 𝒴) | ∃ μ ∈ Set.range π, (μ : Measure (𝒴 × 𝒴)) = ρ} := by
            apply IsTightMeasureSet.prodMk
            · refine (isTightMeasureSet_singleton (μ := ν)).subset ?_
              rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
              exact (hπ n).2.1
            · refine tight2.subset ?_
              rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
              exact ⟨N n, ⟨n, rfl⟩, (hπ n).2.2.symm⟩
          have hcomp : IsCompact (closure (Set.range π)) := isCompact_closure_of_isTightMeasureSet tight
          obtain ⟨Q, -, hQ⟩ := hcomp.ultrafilter_le_nhds (U.map π) (by
            rw [le_principal_iff]
            exact Filter.mem_map.2 (Filter.univ_mem' fun n => subset_closure ⟨n, rfl⟩))
          have hQt : Tendsto π U (𝓝 Q) := hQ
          have hNU : Tendsto N U (𝓝 N') := hN.mono_left hUtop
          have m1 : (Q : Measure (𝒴 × 𝒴)).map Prod.fst = ν := by
            have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous π Q hQt continuous_fst
            have h2 : (fun n => (π n).map continuous_fst.measurable.aemeasurable) = fun _ => V := by
              funext n
              exact Subtype.ext (hπ n).2.1
            rw [h2] at h1
            have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
            exact congrArg Subtype.val h3
          have m2 : (Q : Measure (𝒴 × 𝒴)).map Prod.snd = ν' := by
            have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous π Q hQt continuous_snd
            have h2 : (fun n => (π n).map continuous_snd.measurable.aemeasurable) = N := by
              funext n
              exact Subtype.ext (hπ n).2.2
            rw [h2] at h1
            have h3 := tendsto_nhds_unique h1 hNU
            exact congrArg Subtype.val h3
          have hprod : Tendsto (fun n => V.prod (N n)) U (𝓝 (V.prod N')) :=
            (ProbabilityMeasure.continuous_prod.tendsto (V, N')).comp
              ((tendsto_const_nhds (x := V)).prodMk_nhds hNU)
          have hQI := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQt
          have hPI := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hprod
          -- truncated cost
          let kM : ℕ → BoundedContinuousFunction (𝒴 × 𝒴) ℝ≥0 := fun M => BoundedContinuousFunction.mkOfBound
            ⟨fun w => (min (k w.1 w.2) (M : ℝ≥0∞)).toNNReal, by
              refine continuous_iff_continuousAt.2 fun w => ?_
              have hne : min (k w.1 w.2) (M : ℝ≥0∞) ≠ ⊤ :=
                ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _)
              exact (ENNReal.tendsto_toNNReal hne).comp
                ((hk.1.min continuous_const).tendsto w)⟩ (M + M) (by
              intro x y
              have hb : ∀ w : 𝒴 × 𝒴, (min (k w.1 w.2) (M : ℝ≥0∞)).toNNReal ≤ (M : ℝ≥0) := fun w => by
                have := ENNReal.toNNReal_mono (ENNReal.natCast_ne_top M) (min_le_right (k w.1 w.2) (M : ℝ≥0∞))
                simpa using this
              have hx := hb x
              have hy := hb y
              have hx' := NNReal.coe_le_coe.2 hx
              have hy' := NNReal.coe_le_coe.2 hy
              simp only [NNReal.coe_natCast] at hx' hy'
              rw [NNReal.dist_eq, abs_le]
              simp only [ContinuousMap.coe_mk]
              constructor <;>
                linarith [NNReal.coe_nonneg (min (k x.1 x.2) (M : ℝ≥0∞)).toNNReal,
                  NNReal.coe_nonneg (min (k y.1 y.2) (M : ℝ≥0∞)).toNNReal])
          have hkM : ∀ M w, (kM M w : ℝ≥0∞) = min (k w.1 w.2) (M : ℝ≥0∞) := fun M w =>
            ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _))
          have hkle : ∀ M, (∫⁻ w, kM M w ∂(Q : Measure (𝒴 × 𝒴))) + (ε : ℝ≥0∞) *
              InformationTheory.klDiv (Q : Measure (𝒴 × 𝒴)) (ν.prod ν') ≤ a := by
            intro M
            rw [dual, ENNReal.mul_iSup, ENNReal.add_iSup]
            refine iSup_le fun φ => ?_
            have t1 : Tendsto (fun n => ∫⁻ w, kM M w ∂(π n : Measure (𝒴 × 𝒴))) U
                (𝓝 (∫⁻ w, kM M w ∂(Q : Measure (𝒴 × 𝒴)))) :=
              ((ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (kM M)).tendsto Q).comp hQt
            have t2 := hQI φ
            let ψ : BoundedContinuousFunction (𝒴 × 𝒴) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
              (fun z => Real.exp (φ z) - 1) (by fun_prop) (Real.exp ‖φ‖ + 1) (by
                intro z
                have h1 : φ z ≤ ‖φ‖ := (le_abs_self _).trans (φ.norm_coe_le_norm z)
                have h2 := Real.exp_le_exp.2 h1
                have h3 := Real.exp_pos (φ z)
                rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [Real.exp_pos ‖φ‖])
            have t3 := hPI ψ
            have t4 : Tendsto (fun n => ENNReal.ofReal (∫ z, φ z ∂(π n : Measure (𝒴 × 𝒴)) -
                ∫ z, (Real.exp (φ z) - 1) ∂(ν.prod (νs n)))) U
                (𝓝 (ENNReal.ofReal (∫ z, φ z ∂(Q : Measure (𝒴 × 𝒴)) -
                ∫ z, (Real.exp (φ z) - 1) ∂(ν.prod ν')))) :=
              (ENNReal.continuous_ofReal.tendsto _).comp (t2.sub t3)
            have t5 := t1.add (ENNReal.Tendsto.const_mul (a := (ε : ℝ≥0∞)) t4 (Or.inr ENNReal.coe_ne_top))
            refine le_of_tendsto t5 ?_
            filter_upwards [hUS] with n hn
            refine le_trans ?_ (hπa n hn).le
            have := hνs n
            refine add_le_add (lintegral_mono fun w => ?_) (mul_le_mul_right (upper _ _ φ) _)
            rw [hkM]; exact min_le_left _ _
          have hsup : ∫⁻ w, k w.1 w.2 ∂(Q : Measure (𝒴 × 𝒴)) = ⨆ M, ∫⁻ w, kM M w ∂(Q : Measure (𝒴 × 𝒴)) := by
            rw [← lintegral_iSup]
            · congr 1
              funext w
              simp only [hkM]
              rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
            · intro M
              exact (kM M).continuous.measurable.coe_nnreal_ennreal
            · intro M M' hM w
              simp only [hkM]
              gcongr
          unfold entropicTransportCost
          refine (iInf₂_le (Q : Measure (𝒴 × 𝒴)) ⟨inferInstance, m1, m2⟩).trans ?_
          rw [hsup, ENNReal.iSup_add]
          exact iSup_le hkle
        · intro ν₁ ν₂ h1 h2 t ht
          have ht0 : 0 ≤ t := ht.1
          have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
          set p := ENNReal.ofReal (1 - t) with hp
          set q := ENNReal.ofReal t with hq
          have hpq : p + q = 1 := by
            rw [hp, hq, ← ENNReal.ofReal_add ht1 ht0]; simp
          have hpt : p ≠ ⊤ := ENNReal.ofReal_ne_top
          have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
          have hkl : ∀ (π₁ π₂ : Measure (𝒴 × 𝒴)) [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂],
              InformationTheory.klDiv (p • π₁ + q • π₂) (ν.prod (p • ν₁ + q • ν₂)) ≤
                p * InformationTheory.klDiv π₁ (ν.prod ν₁) + q * InformationTheory.klDiv π₂ (ν.prod ν₂) := by
            intro π₁ π₂ _ _
            have hprod : ν.prod (p • ν₁ + q • ν₂) = p • ν.prod ν₁ + q • ν.prod ν₂ := by
              rw [Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right]
            have i1 : IsFiniteMeasure (p • π₁) := Measure.smul_finite _ hpt
            have i2 : IsFiniteMeasure (q • π₂) := Measure.smul_finite _ hqt
            have i3 : IsFiniteMeasure (p • ν.prod ν₁) := Measure.smul_finite _ hpt
            have i4 : IsFiniteMeasure (q • ν.prod ν₂) := Measure.smul_finite _ hqt
            rw [hprod, dual]
            refine iSup_le fun φ => ?_
            have hexp : ∀ (ρ : Measure (𝒴 × 𝒴)) [IsFiniteMeasure ρ], Integrable (fun z => Real.exp (φ z) - 1) ρ := by
              intro ρ _
              refine Integrable.of_bound (C := Real.exp ‖φ‖ + 1) (by fun_prop) (ae_of_all _ fun z => ?_)
              have h1 : φ z ≤ ‖φ‖ := (le_abs_self _).trans (φ.norm_coe_le_norm z)
              have h2 := Real.exp_le_exp.2 h1
              have h3 := Real.exp_pos (φ z)
              rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [Real.exp_pos ‖φ‖]
            rw [integral_add_measure (φ.integrable _) (φ.integrable _),
              integral_add_measure (hexp _) (hexp _)]
            simp only [integral_smul_measure]
            have hp' : p.toReal = 1 - t := ENNReal.toReal_ofReal ht1
            have hq' : q.toReal = t := ENNReal.toReal_ofReal ht0
            rw [hp', hq']
            have e : ((1 - t) • ∫ z, φ z ∂π₁ + t • ∫ z, φ z ∂π₂) -
                ((1 - t) • ∫ z, (Real.exp (φ z) - 1) ∂(ν.prod ν₁) + t • ∫ z, (Real.exp (φ z) - 1) ∂(ν.prod ν₂)) =
                (1 - t) * (∫ z, φ z ∂π₁ - ∫ z, (Real.exp (φ z) - 1) ∂(ν.prod ν₁)) +
                t * (∫ z, φ z ∂π₂ - ∫ z, (Real.exp (φ z) - 1) ∂(ν.prod ν₂)) := by
              simp only [smul_eq_mul]; ring
            rw [e]
            refine ENNReal.ofReal_add_le.trans ?_
            rw [ENNReal.ofReal_mul ht1, ENNReal.ofReal_mul ht0]
            exact add_le_add (mul_le_mul_right (upper _ _ φ) _) (mul_le_mul_right (upper _ _ φ) _)
          have hstep : ∀ (π₁ π₂ : Measure (𝒴 × 𝒴)),
              (IsProbabilityMeasure π₁ ∧ π₁.map Prod.fst = ν ∧ π₁.map Prod.snd = ν₁) →
              (IsProbabilityMeasure π₂ ∧ π₂.map Prod.fst = ν ∧ π₂.map Prod.snd = ν₂) →
              entropicTransportCost k ε ν (p • ν₁ + q • ν₂) ≤
                p * ((∫⁻ w, k w.1 w.2 ∂π₁) + (ε : ℝ≥0∞) * InformationTheory.klDiv π₁ (ν.prod ν₁)) +
                q * ((∫⁻ w, k w.1 w.2 ∂π₂) + (ε : ℝ≥0∞) * InformationTheory.klDiv π₂ (ν.prod ν₂)) := by
            rintro π₁ π₂ ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
            have g0 : IsProbabilityMeasure (p • π₁ + q • π₂) := ⟨by simp [hpq]⟩
            have g1 : (p • π₁ + q • π₂).map Prod.fst = ν := by
              rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul, b1, b2,
                ← add_smul, hpq, one_smul]
            have g2 : (p • π₁ + q • π₂).map Prod.snd = p • ν₁ + q • ν₂ := by
              rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul, c1, c2]
            unfold entropicTransportCost
            refine (iInf₂_le (p • π₁ + q • π₂) ⟨g0, g1, g2⟩).trans ?_
            rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
            refine (add_le_add_right (mul_le_mul_right (hkl π₁ π₂) _) _).trans (le_of_eq ?_)
            simp only [smul_eq_mul]
            ring
          conv_rhs => unfold entropicTransportCost
          have nE : ∀ ρ : Measure 𝒴, IsProbabilityMeasure ρ → Nonempty {π : Measure (𝒴 × 𝒴) //
              IsProbabilityMeasure π ∧ π.map Prod.fst = ν ∧ π.map Prod.snd = ρ} := fun ρ _ =>
            ⟨⟨ν.prod ρ, inferInstance, by simp, by simp⟩⟩
          have n1 := nE ν₁ h1
          have n2 := nE ν₂ h2
          rw [iInf_subtype', iInf_subtype', ENNReal.mul_iInf (fun h => absurd h hpt),
            ENNReal.mul_iInf (fun h => absurd h hqt)]
          exact ENNReal.le_iInf_add_iInf fun a b => hstep a.1 b.1 a.2 b.2
      have basis : ∃ D : Set (Set 𝒴), D.Countable ∧ (∀ B ∈ D, MeasurableSet B) ∧
          (∀ (ρ : ℕ → Measure 𝒴) (ρ' : Measure 𝒴), (∀ n, IsProbabilityMeasure (ρ n)) →
            IsProbabilityMeasure ρ' →
            (∀ B ∈ D, Tendsto (fun n => (ρ n B).toReal) atTop (𝓝 (ρ' B).toReal)) →
            ∀ φ : BoundedContinuousFunction 𝒴 ℝ, Tendsto (fun n => ∫ y, φ y ∂(ρ n)) atTop (𝓝 (∫ y, φ y ∂ρ'))) ∧
          (∀ ρ ρ' : Measure 𝒴, IsProbabilityMeasure ρ → IsProbabilityMeasure ρ' →
            (∀ B ∈ D, ρ B = ρ' B) → ρ = ρ') := by
        let _ := TopologicalSpace.upgradeIsCompletelyMetrizable 𝒴
        let C := TopologicalSpace.countableBasis 𝒴
        have hCb : TopologicalSpace.IsTopologicalBasis C := TopologicalSpace.isBasis_countableBasis 𝒴
        let D : Set (Set 𝒴) := (fun s : Set (Set 𝒴) => ⋂₀ s) '' {s | s.Finite ∧ s ⊆ C}
        have hDc : D.Countable :=
          (Set.countable_setOf_finite_subset (TopologicalSpace.countable_countableBasis 𝒴)).image _
        have hDo : ∀ B ∈ D, IsOpen B := by
          rintro _ ⟨s, ⟨hs, hsC⟩, rfl⟩
          exact hs.isOpen_sInter fun t ht => hCb.isOpen (hsC ht)
        have hDm : ∀ B ∈ D, MeasurableSet B := fun B hB => (hDo B hB).measurableSet
        have hCD : C ⊆ D := by
          intro B hB
          exact ⟨{B}, ⟨Set.finite_singleton B, by simpa using hB⟩, by simp⟩
        have hDp : IsPiSystem D := by
          rintro _ ⟨s, ⟨hs, hsC⟩, rfl⟩ _ ⟨t, ⟨ht, htC⟩, rfl⟩ _
          exact ⟨s ∪ t, ⟨hs.union ht, Set.union_subset hsC htC⟩, by simp [Set.sInter_union]⟩
        refine ⟨D, hDc, hDm, ?_, ?_⟩
        · intro ρ ρ' hρ hρ' hconv
          let N : ℕ → ProbabilityMeasure 𝒴 := fun n => ⟨ρ n, hρ n⟩
          let N' : ProbabilityMeasure 𝒴 := ⟨ρ', hρ'⟩
          have hN : Tendsto N atTop (𝓝 N') := by
            refine hDp.tendsto_probabilityMeasure_of_tendsto_of_mem hDm ?_ ?_
            · intro u hu x hx
              obtain ⟨B, hB, hxB, hBu⟩ := hCb.exists_subset_of_mem_open hx hu
              exact ⟨B, hCD hB, (hCb.isOpen hB).mem_nhds hxB, hBu⟩
            · intro s hs
              rw [← NNReal.tendsto_coe]
              exact hconv s hs
          exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hN
        · intro ρ ρ' hρ hρ' h
          refine ext_of_generate_finite D ?_ hDp h (by simp)
          apply le_antisymm
          · rw [BorelSpace.measurable_eq (α := 𝒴), hCb.borel_eq_generateFrom]
            exact MeasurableSpace.generateFrom_mono hCD
          · exact MeasurableSpace.generateFrom_le hDm
      have meas : ∀ (ν : Measure 𝒴) [IsProbabilityMeasure ν] (a : ℝ≥0∞), ∃ S : Set (Measure 𝒴), MeasurableSet S ∧
          ∀ ρ : Measure 𝒴, IsProbabilityMeasure ρ → (entropicTransportCost k ε ν ρ ≤ a ↔ ρ ∈ S) := by
        intro ν _ a
        obtain ⟨D, hDc, hDm, hDw, -⟩ := basis
        have : Countable D := hDc.to_subtype
        let Φ : Measure 𝒴 → (D → ℝ) := fun ρ B => (ρ B).toReal
        have hΦ : Measurable Φ := by
          refine measurable_pi_lambda _ fun B => ?_
          exact (Measure.measurable_coe (hDm B B.2)).ennreal_toReal
        let L : Set (Measure 𝒴) := {ρ | IsProbabilityMeasure ρ ∧ entropicTransportCost k ε ν ρ ≤ a}
        refine ⟨Φ ⁻¹' (closure (Φ '' L)), hΦ isClosed_closure.measurableSet, ?_⟩
        intro ρ hρ
        constructor
        · intro h
          exact subset_closure ⟨ρ, ⟨hρ, h⟩, rfl⟩
        · intro h
          obtain ⟨z, hz, hzt⟩ := mem_closure_iff_seq_limit.1 h
          choose ρs hρs hρz using hz
          have h1 := (lscc ν).1 ρs ρ (fun n => (hρs n).1) hρ (hDw ρs ρ (fun n => (hρs n).1) hρ (by
            intro B hB
            have h2 := (tendsto_pi_nhds.1 hzt) ⟨B, hB⟩
            refine h2.congr fun n => ?_
            rw [← hρz n]))
          refine h1.trans ?_
          refine (liminf_le_liminf (Eventually.of_forall fun n => (hρs n).2)).trans ?_
          simp
      have measK : ∀ (ν : Measure 𝒴) [IsProbabilityMeasure ν] (η : Kernel 𝒳 𝒴) [IsMarkovKernel η],
          Measurable (fun x => entropicTransportCost k ε ν (η x)) := by
        intro ν _ η _
        refine measurable_of_Iic fun a => ?_
        obtain ⟨S, hS, hSa⟩ := meas ν a
        have : (fun x => entropicTransportCost k ε ν (η x)) ⁻¹' Set.Iic a = η ⁻¹' S := by
          ext x
          exact hSa (η x) inferInstance
        rw [this]
        exact η.measurable hS
      have jensen : ∀ (ν : Measure 𝒴) [IsProbabilityMeasure ν] (ρ : Measure 𝒳) [IsProbabilityMeasure ρ]
          (η : Kernel 𝒳 𝒴) [IsMarkovKernel η],
          entropicTransportCost k ε ν (ρ.bind η) ≤ ∫⁻ x, entropicTransportCost k ε ν (η x) ∂ρ := by
        intro ν _ ρ _ η _
        by_cases hfin : ∫⁻ x, entropicTransportCost k ε ν (η x) ∂ρ = ⊤
        · rw [hfin]; exact le_top
        have hTm := measK ν η
        set T : 𝒳 → ℝ≥0∞ := fun x => entropicTransportCost k ε ν (η x) with hT
        let Q : Measure (ℕ → 𝒳) := Measure.infinitePi (fun _ => ρ)
        have hev : ∀ i : ℕ, MeasurePreserving (fun ω : ℕ → 𝒳 => ω i) Q ρ := fun i =>
          measurePreserving_eval_infinitePi _ i
        have slln : ∀ h : 𝒳 → ℝ, Measurable h → Integrable h ρ →
            ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, h (ω i)) / n) atTop (𝓝 (∫ x, h x ∂ρ)) := by
          intro h hm hi
          have hid : ∀ i, IdentDistrib (fun ω : ℕ → 𝒳 => h (ω i)) (fun ω : ℕ → 𝒳 => h (ω 0)) Q Q := by
            intro i
            have h0 : IdentDistrib (fun ω : ℕ → 𝒳 => ω i) (fun ω : ℕ → 𝒳 => ω 0) Q Q :=
              ⟨(hev i).measurable.aemeasurable, (hev 0).measurable.aemeasurable, by
                rw [(hev i).map_eq, (hev 0).map_eq]⟩
            exact h0.comp hm
          have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → 𝒳) => h (ω i)) Q :=
            iIndepFun_infinitePi (X := fun _ => h) (fun _ => hm)
          have := strong_law_ae_real (μ := Q) (fun i ω => h (ω i))
            ((hev 0).integrable_comp_of_integrable hi) (fun i j hij => hind.indepFun hij) hid
          have e : ∫ ω, h (ω 0) ∂Q = ∫ x, h x ∂ρ := by
            rw [← (hev 0).map_eq, integral_map (hev 0).measurable.aemeasurable hm.aestronglyMeasurable]
          rw [← e]
          exact this
        obtain ⟨D, hDc, hDm, hDw, -⟩ := basis
        have : Countable D := hDc.to_subtype
        have hDint : ∀ B ∈ D, Measurable (fun x => (η x B).toReal) ∧ Integrable (fun x => (η x B).toReal) ρ := by
          intro B hB
          have hm : Measurable (fun x => (η x B).toReal) := (η.measurable_coe (hDm B hB)).ennreal_toReal
          refine ⟨hm, Integrable.of_bound (C := 1) hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)⟩
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
        have hTfin : ∀ᵐ x ∂ρ, T x < ⊤ := ae_lt_top hTm hfin
        have s1 := slln (fun x => (T x).toReal) hTm.ennreal_toReal
          (integrable_toReal_of_lintegral_ne_top hTm.aemeasurable hfin)
        have s2 : ∀ᵐ ω ∂Q, ∀ B : D, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (η (ω i) B).toReal) / n)
            atTop (𝓝 (∫ x, (η x B).toReal ∂ρ)) := by
          rw [ae_all_iff]
          exact fun B => slln (fun x => (η x B).toReal) (hDint B B.2).1 (hDint B B.2).2
        have s3 : ∀ᵐ ω ∂Q, ∀ i, T (ω i) < ⊤ := by
          rw [ae_all_iff]
          exact fun i => (hev i).quasiMeasurePreserving.ae hTfin
        obtain ⟨ω, h1, h2, h3⟩ := (s1.and (s2.and s3)).exists
        let M : ℕ → Measure 𝒴 := fun n => ((n : ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range n, η (ω i)
        have hMp : ∀ n, IsProbabilityMeasure (M (n + 1)) := by
          intro n
          refine ⟨?_⟩
          simp only [M, Measure.smul_apply, Measure.finsetSum_apply, measure_univ, Finset.sum_const,
            Finset.card_range, smul_eq_mul, nsmul_eq_mul, mul_one]
          exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)
        have hMT : ∀ n, entropicTransportCost k ε ν (M (n + 1)) ≤
            ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range (n + 1), T (ω i) := by
          intro n
          induction n with
          | zero => simp [M, hT]
          | succ n ih =>
            have := hMp n
            let t : ℝ := 1 / ((n : ℝ) + 2)
            have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
              refine ⟨by positivity, ?_⟩
              rw [div_le_one hn2]
              have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              linarith
            have e1 : ENNReal.ofReal t = ((n + 1 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity)]
              congr 1
              push_cast
              simp only [t]; rw [one_div]; congr 1; ring
            have e2 : ENNReal.ofReal (1 - t) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = ((n + 1 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
              rw [← e1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity),
                ← ENNReal.ofReal_mul (by linarith [ht.2])]
              congr 1
              have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              simp only [t]
              push_cast
              field_simp
              ring
            have hM : M (n + 1 + 1) = ENNReal.ofReal (1 - t) • M (n + 1) + ENNReal.ofReal t • η (ω (n + 1)) := by
              simp only [M]
              rw [smul_smul, e2, e1, ← smul_add, ← Finset.sum_range_succ]
            rw [hM]
            refine ((lscc ν).2 _ _ (hMp n) inferInstance t ht).trans ?_
            refine (add_le_add_left (mul_le_mul_right ih _) _).trans (le_of_eq ?_)
            rw [← mul_assoc, e2, e1, ← mul_add, Finset.sum_range_succ _ (n + 1)]
        have hbp : IsProbabilityMeasure (ρ.bind η) := inferInstance
        have hconv := hDw (fun n => M (n + 1)) (ρ.bind η) hMp hbp (by
          intro B hB
          have h4 := (h2 ⟨B, hB⟩).comp (tendsto_add_atTop_nat 1)
          have e3 : ∫ x, (η x B).toReal ∂ρ = ((ρ.bind η) B).toReal := by
            rw [Measure.bind_apply (hDm B hB) η.measurable.aemeasurable,
              integral_toReal (η.measurable_coe (hDm B hB)).aemeasurable
                (ae_of_all _ fun x => measure_lt_top _ _)]
          rw [← e3]
          refine h4.congr fun n => ?_
          simp only [M, Function.comp_apply, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
          rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun i _ => measure_ne_top _ _), ENNReal.toReal_inv,
            ENNReal.toReal_natCast, div_eq_inv_mul])
        refine ((lscc ν).1 _ _ hMp hbp hconv).trans ?_
        have h5 := (h1.comp (tendsto_add_atTop_nat 1))
        rw [integral_toReal hTm.aemeasurable hTfin] at h5
        have h6 := (ENNReal.continuous_ofReal.tendsto _).comp h5
        rw [ENNReal.ofReal_toReal hfin] at h6
        rw [← h6.liminf_eq]
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        refine (hMT n).trans (le_of_eq ?_)
        simp only [Function.comp_apply]
        rw [← ENNReal.toReal_sum (fun i _ => (h3 i).ne), div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal (ENNReal.sum_ne_top.2 fun i _ => (h3 i).ne),
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
      have uniq : ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (κ1 κ2 : Kernel 𝒳 𝒴) [IsMarkovKernel κ1] [IsMarkovKernel κ2]
          (G : {m : MeasurableSpace 𝒳 // m ≤ m𝒳}),
          (∀ B : Set 𝒴, MeasurableSet B → Measurable[G.1] (fun x => κ1 x B)) →
          (∀ B : Set 𝒴, MeasurableSet B → Measurable[G.1] (fun x => κ2 x B)) →
          (∀ A : Set 𝒳, MeasurableSet[G.1] A → ∀ B : Set 𝒴, MeasurableSet B →
            ∫⁻ x in A, κ1 x B ∂μ = ∫⁻ x in A, κ2 x B ∂μ) →
          ∀ᵐ x ∂μ, κ1 x = κ2 x := by
        intro μ _ κ1 κ2 _ _ G h1 h2 h
        obtain ⟨D, hDc, hDm, -, hDe⟩ := basis
        have : Countable D := hDc.to_subtype
        have key : ∀ᵐ x ∂μ, ∀ B : D, κ1 x B = κ2 x B := by
          rw [ae_all_iff]
          rintro ⟨B, hB⟩
          have hp : IsFiniteMeasure (μ.trim G.2) := isFiniteMeasure_trim G.2
          have := @ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite 𝒳 G.1 (μ.trim G.2) inferInstance
            (fun x => κ1 x B) (fun x => κ2 x B) (h1 B (hDm B hB)) (h2 B (hDm B hB)) (by
              intro A hA _
              rw [setLIntegral_trim G.2 (h1 B (hDm B hB)) hA, setLIntegral_trim G.2 (h2 B (hDm B hB)) hA]
              exact h A hA B (hDm B hB))
          exact ae_eq_of_ae_eq_trim this
        filter_upwards [key] with x hx
        exact hDe _ _ inferInstance inferInstance fun B hB => hx ⟨B, hB⟩
      have cexp : ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (κ1 κ2 : Kernel 𝒳 𝒴) [IsMarkovKernel κ1] [IsMarkovKernel κ2]
          (G : {m : MeasurableSpace 𝒳 // m ≤ m𝒳}),
          (∀ B : Set 𝒴, MeasurableSet B → Measurable[G.1] (fun x => κ1 x B)) →
          (∀ A : Set 𝒳, MeasurableSet[G.1] A → ∀ B : Set 𝒴, MeasurableSet B →
            ∫⁻ x in A, κ1 x B ∂μ = ∫⁻ x in A, κ2 x B ∂μ) →
          ∀ B : Set 𝒴, MeasurableSet B →
            (fun x => (κ1 x B).toReal) =ᵐ[μ] μ[fun x => (κ2 x B).toReal | G.1] := by
        intro μ _ κ1 κ2 _ _ G h1 h B hB
        have hint : ∀ (η : Kernel 𝒳 𝒴) [IsMarkovKernel η], Integrable (fun x => (η x B).toReal) μ := by
          intro η _
          refine Integrable.of_bound (C := 1) (η.measurable_coe hB).ennreal_toReal.aestronglyMeasurable
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
        refine ae_eq_condExp_of_forall_setIntegral_eq G.2 (hint κ2) (fun s _ _ => (hint κ1).integrableOn) ?_ ?_
        · intro A hA _
          rw [integral_toReal (κ1.measurable_coe hB).aemeasurable (ae_of_all _ fun x => measure_lt_top _ _),
            integral_toReal (κ2.measurable_coe hB).aemeasurable (ae_of_all _ fun x => measure_lt_top _ _),
            h A hA B hB]
        · exact (@Measurable.ennreal_toReal 𝒳 G.1 _ (h1 B hB)).stronglyMeasurable.aestronglyMeasurable
      have mono : ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (κ1 κ2 : Kernel 𝒳 𝒴) [IsMarkovKernel κ1] [IsMarkovKernel κ2]
          (G : {m : MeasurableSpace 𝒳 // m ≤ m𝒳}),
          (∀ B : Set 𝒴, MeasurableSet B → Measurable[G.1] (fun x => κ1 x B)) →
          (∀ A : Set 𝒳, MeasurableSet[G.1] A → ∀ B : Set 𝒴, MeasurableSet B →
            ∫⁻ x in A, κ1 x B ∂μ = ∫⁻ x in A, κ2 x B ∂μ) →
          ∀ (ν : Measure 𝒴) [IsProbabilityMeasure ν],
          ∫⁻ x, entropicTransportCost k ε ν (κ1 x) ∂μ ≤ ∫⁻ x, entropicTransportCost k ε ν (κ2 x) ∂μ := by
        intro μ _ κ1 κ2 _ _ G h1 h ν _
        obtain ⟨D, hDc, hDm, -, hDe⟩ := basis
        have : Countable D := hDc.to_subtype
        have hM : ∀ x, IsProbabilityMeasure (condExpKernel μ G.1 x) := fun x => inferInstance
        have hb : ∀ x, IsProbabilityMeasure ((condExpKernel μ G.1 x).bind κ2) := fun x => inferInstance
        have key : ∀ᵐ x ∂μ, κ1 x = (condExpKernel μ G.1 x).bind κ2 := by
          have key : ∀ᵐ x ∂μ, ∀ B : D, κ1 x B = ((condExpKernel μ G.1 x).bind κ2) B := by
            rw [ae_all_iff]
            rintro ⟨B, hB⟩
            have hBm := hDm B hB
            have hint : Integrable (fun x => (κ2 x B).toReal) μ := by
              refine Integrable.of_bound (C := 1) (κ2.measurable_coe hBm).ennreal_toReal.aestronglyMeasurable
                (ae_of_all _ fun x => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
              exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
            filter_upwards [cexp μ κ1 κ2 G h1 h B hBm, condExp_ae_eq_integral_condExpKernel G.2 hint] with x hx1 hx2
            have e : (κ1 x B).toReal = (((condExpKernel μ G.1 x).bind κ2) B).toReal := by
              rw [hx1, hx2, Measure.bind_apply hBm κ2.measurable.aemeasurable,
                integral_toReal (κ2.measurable_coe hBm).aemeasurable (ae_of_all _ fun x => measure_lt_top _ _)]
            have := hb x
            exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e
          filter_upwards [key] with x hx
          exact hDe _ _ inferInstance (hb x) fun B hB => hx ⟨B, hB⟩
        have hTm := measK ν κ2
        calc ∫⁻ x, entropicTransportCost k ε ν (κ1 x) ∂μ
            = ∫⁻ x, entropicTransportCost k ε ν ((condExpKernel μ G.1 x).bind κ2) ∂μ :=
              lintegral_congr_ae (by filter_upwards [key] with x hx; rw [← hx])
          _ ≤ ∫⁻ x, ∫⁻ x', entropicTransportCost k ε ν (κ2 x') ∂(condExpKernel μ G.1 x) ∂μ :=
              lintegral_mono fun x => jensen ν (condExpKernel μ G.1 x) κ2
          _ = ∫⁻ x, ∫⁻ x', entropicTransportCost k ε ν (κ2 x') ∂(condExpKernel μ G.1 x) ∂(μ.trim G.2) := by
              rw [lintegral_trim G.2]
              exact @Measurable.lintegral_kernel 𝒳 𝒳 G.1 m𝒳 (condExpKernel μ G.1) _ hTm
          _ = ∫⁻ x', entropicTransportCost k ε ν (κ2 x') ∂(Measure.bind (μ.trim G.2) (condExpKernel μ G.1)) := by
              rw [Measure.lintegral_bind (condExpKernel μ G.1).measurable.aemeasurable hTm.aemeasurable]
          _ = ∫⁻ x, entropicTransportCost k ε ν (κ2 x) ∂μ := by
              rw [condExpKernel_comp_trim G.2]
      have upper : ∀ (ν ρ : Measure 𝒴) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ],
          entropicTransportCost k ε ν ρ ≤ ∫⁻ y', ∫⁻ y, k y y' ∂ν ∂ρ := by
        intro ν ρ _ _
        unfold entropicTransportCost
        refine (iInf₂_le (ν.prod ρ) ⟨inferInstance, by simp, by simp⟩).trans ?_
        rw [InformationTheory.klDiv_self, mul_zero, add_zero,
          lintegral_prod_symm' (fun w : 𝒴 × 𝒴 => k w.1 w.2) hk.1.measurable]
      have avg : ∀ (κ1 : Kernel 𝒳 𝒴) [IsMarkovKernel κ1],
          (∀ B : Set 𝒴, MeasurableSet B → P (Y ⁻¹' B) = ∫⁻ x, κ1 x B ∂(P.map X)) →
          ∫⁻ x, ∫⁻ y', ∫⁻ y, k y y' ∂(P.map Y) ∂(κ1 x) ∂(P.map X) = OTSensitivity.MaxFun.MK k (P.map Y) := by
        intro κ1 _ h
        have hν : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
        have hkm : Measurable (fun w : 𝒴 × 𝒴 => k w.1 w.2) := hk.1.measurable
        have hb : (P.map X).bind κ1 = P.map Y := by
          ext B hB
          rw [Measure.bind_apply hB κ1.measurable.aemeasurable, Measure.map_apply hY hB, h B hB]
        have hm : Measurable (fun y' => ∫⁻ y, k y y' ∂(P.map Y)) := hkm.lintegral_prod_left'
        rw [← Measure.lintegral_bind κ1.measurable.aemeasurable hm.aemeasurable, hb]
        unfold OTSensitivity.MaxFun.MK
        rw [lintegral_lintegral_swap (f := fun y y' => k y y') hkm.aemeasurable]
      have dirac : ∀ (ν : Measure 𝒴) [IsProbabilityMeasure ν] (y' : 𝒴),
          entropicTransportCost k ε ν (Measure.dirac y') = ∫⁻ y, k y y' ∂ν := by
        intro ν _ y'
        let _ := TopologicalSpace.upgradeIsCompletelyMetrizable 𝒴
        apply le_antisymm
        · refine (upper ν (Measure.dirac y')).trans ?_
          rw [lintegral_dirac]
        · unfold entropicTransportCost
          refine le_iInf₂ ?_
          rintro π ⟨hπ, h1, h2⟩
          refine le_trans ?_ le_self_add
          have hkm : Measurable (fun y => k y y') := by
            have : Measurable (fun w : 𝒴 × 𝒴 => k w.1 w.2) := hk.1.measurable
            exact this.comp measurable_prodMk_right
          rw [← h1, lintegral_map hkm measurable_fst]
          apply le_of_eq
          apply lintegral_congr_ae
          have : ∀ᵐ w ∂π, w.2 = y' := by
            have h3 : ∀ᵐ z ∂(π.map Prod.snd), z = y' := by rw [h2, ae_dirac_eq]; rfl
            exact ae_of_ae_map measurable_snd.aemeasurable h3
          filter_upwards [this] with w hw
          rw [hw]
      have strict : ∀ (ν ρ : Measure 𝒴) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ],
          ρ ν.supportᶜ = 0 → ∫⁻ y', ∫⁻ y, k y y' ∂ν ∂ρ < ⊤ →
          entropicTransportCost k ε ν ρ = ∫⁻ y', ∫⁻ y, k y y' ∂ν ∂ρ →
          ∃ y, ρ = Measure.dirac y := by
        intro ν ρ _ _ hsupp hfin hEq
        let _ := TopologicalSpace.upgradeIsCompletelyMetrizable 𝒴
        have hkm : Measurable (fun w : 𝒴 × 𝒴 => k w.1 w.2) := hk.1.measurable
        obtain ⟨y₁, hy₁⟩ := Measure.nonempty_support (μ := ρ) (IsProbabilityMeasure.ne_zero ρ)
        refine ⟨y₁, ?_⟩
        by_contra hnd
        have hpos : 0 < ρ {y₁}ᶜ := by
          rw [pos_iff_ne_zero]
          intro h0
          apply hnd
          have hone : ρ {y₁} = 1 := by
            rw [← prob_compl_eq_zero_iff (measurableSet_singleton _)]; exact h0
          ext s hs
          rw [Measure.dirac_apply' _ hs]
          by_cases hy : y₁ ∈ s
          · simp only [hy, Set.indicator_of_mem, Pi.one_apply]
            apply le_antisymm prob_le_one
            rw [← hone]
            exact measure_mono (by simpa using hy)
          · simp only [hy, not_false_eq_true, Set.indicator_of_notMem]
            refine measure_mono_null (t := {y₁}ᶜ) (fun z hz hzy => hy ?_) h0
            rw [Set.mem_singleton_iff] at hzy; rwa [← hzy]
        obtain ⟨y₂, hy₂n, hy₂⟩ := Measure.nonempty_inter_support_of_pos hpos
        have hne : y₁ ≠ y₂ := fun h => hy₂n (by simp [h])
        have hsub : ρ.support ⊆ ν.support :=
          Measure.support_subset_of_isClosed Measure.isClosed_support (by rw [mem_ae_iff]; exact hsupp)
        have hk12 : 0 < k y₁ y₂ := pos_iff_ne_zero.2 fun h => hne ((hk.2 _ _).1 h)
        have hk21 : 0 < k y₂ y₁ := pos_iff_ne_zero.2 fun h => hne ((hk.2 _ _).1 h).symm
        obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min hk12 hk21)
        have hr0' : 0 < r := by exact_mod_cast hr0
        obtain ⟨hr1, hr2⟩ := lt_min_iff.1 hr
        let δ : ℝ≥0 := r / 3
        have hδ : 0 < δ := div_pos hr0' (by norm_num)
        have hδ3 : 3 * δ = r := by simp only [δ]; field_simp
        have hlo : IsOpen {w : 𝒴 × 𝒴 | k w.1 w.2 < (δ : ℝ≥0∞)} := isOpen_lt hk.1 continuous_const
        have hhi : IsOpen {w : 𝒴 × 𝒴 | (r : ℝ≥0∞) < k w.1 w.2} := isOpen_lt continuous_const hk.1
        have hd0 : ∀ y, k y y < (δ : ℝ≥0∞) := fun y => by
          rw [(hk.2 y y).2 rfl]; exact_mod_cast hδ
        obtain ⟨A1, A2, hA1, hA2, hmA1, hmA2, hA⟩ := isOpen_prod_iff.1 hlo y₁ y₁ (hd0 y₁)
        obtain ⟨B1, B2, hB1, hB2, hmB1, hmB2, hB⟩ := isOpen_prod_iff.1 hlo y₂ y₂ (hd0 y₂)
        obtain ⟨C1, C2, hC1, hC2, hmC1, hmC2, hC⟩ := isOpen_prod_iff.1 hhi y₁ y₂ hr1
        obtain ⟨D1, D2, hD1, hD2, hmD1, hmD2, hD⟩ := isOpen_prod_iff.1 hhi y₂ y₁ hr2
        let U : Set 𝒴 := A1 ∩ A2 ∩ (C1 ∩ D2)
        let V : Set 𝒴 := B1 ∩ B2 ∩ (C2 ∩ D1)
        have hUo : IsOpen U := (hA1.inter hA2).inter (hC1.inter hD2)
        have hVo : IsOpen V := (hB1.inter hB2).inter (hC2.inter hD1)
        have hyU : y₁ ∈ U := ⟨⟨hmA1, hmA2⟩, hmC1, hmD2⟩
        have hyV : y₂ ∈ V := ⟨⟨hmB1, hmB2⟩, hmC2, hmD1⟩
        have kUU : ∀ a ∈ U, ∀ b ∈ U, k a b < δ := fun a ha b hb => hA (Set.mk_mem_prod ha.1.1 hb.1.2)
        have kVV : ∀ a ∈ V, ∀ b ∈ V, k a b < δ := fun a ha b hb => hB (Set.mk_mem_prod ha.1.1 hb.1.2)
        have kUV : ∀ a ∈ U, ∀ b ∈ V, (r : ℝ≥0∞) < k a b := fun a ha b hb => hC (Set.mk_mem_prod ha.2.1 hb.2.1)
        have kVU : ∀ a ∈ V, ∀ b ∈ U, (r : ℝ≥0∞) < k a b := fun a ha b hb => hD (Set.mk_mem_prod ha.2.2 hb.2.2)
        have posm : ∀ (m : Measure 𝒴) [IsProbabilityMeasure m] (y : 𝒴) (O : Set 𝒴), y ∈ m.support → IsOpen O → y ∈ O →
            0 < m.real O := by
          intro m _ y O hy hO hyO
          exact ENNReal.toReal_pos ((Measure.mem_support_iff_forall y).1 hy O (hO.mem_nhds hyO)).ne' (measure_ne_top _ _)
        have p1 := posm ν y₁ U (hsub hy₁) hUo hyU
        have p2 := posm ν y₂ V (hsub hy₂) hVo hyV
        have q1 := posm ρ y₁ U hy₁ hUo hyU
        have q2 := posm ρ y₂ V hy₂ hVo hyV
        -- normalized indicators
        let J : Measure 𝒴 → Set 𝒴 → 𝒴 → ℝ := fun m O => O.indicator (fun _ => (m.real O)⁻¹)
        have Jm : ∀ (m : Measure 𝒴) (O : Set 𝒴), IsOpen O → Measurable (J m O) := fun m O hO =>
          measurable_const.indicator hO.measurableSet
        have J0 : ∀ (m : Measure 𝒴) (O : Set 𝒴) (y : 𝒴), 0 ≤ J m O y := fun m O y =>
          Set.indicator_nonneg (fun _ _ => inv_nonneg.2 measureReal_nonneg) y
        have Jle : ∀ (m : Measure 𝒴) (O : Set 𝒴) (y : 𝒴), J m O y ≤ (m.real O)⁻¹ := fun m O y =>
          Set.indicator_le_self' (fun _ _ => inv_nonneg.2 measureReal_nonneg) y
        have Ji : ∀ (m : Measure 𝒴) [IsProbabilityMeasure m] (O : Set 𝒴), IsOpen O → Integrable (J m O) m := fun m _ O hO =>
          (integrable_const _).indicator hO.measurableSet
        have J1 : ∀ (m : Measure 𝒴) [IsProbabilityMeasure m] (O : Set 𝒴), IsOpen O → 0 < m.real O → ∫ y, J m O y ∂m = 1 := by
          intro m _ O hO hm
          simp only [J]
          rw [integral_indicator_const _ hO.measurableSet, smul_eq_mul, mul_inv_cancel₀ hm.ne']
        let a : 𝒴 → ℝ := fun y => J ν U y - J ν V y
        let b : 𝒴 → ℝ := fun y => J ρ U y - J ρ V y
        have am : Measurable a := (Jm ν U hUo).sub (Jm ν V hVo)
        have bm : Measurable b := (Jm ρ U hUo).sub (Jm ρ V hVo)
        have ai : Integrable a ν := (Ji ν U hUo).sub (Ji ν V hVo)
        have bi : Integrable b ρ := (Ji ρ U hUo).sub (Ji ρ V hVo)
        have a0 : ∫ y, a y ∂ν = 0 := by
          simp only [a]
          rw [integral_sub (Ji ν U hUo) (Ji ν V hVo), J1 ν U hUo p1, J1 ν V hVo p2, sub_self]
        have b0 : ∫ y, b y ∂ρ = 0 := by
          simp only [b]
          rw [integral_sub (Ji ρ U hUo) (Ji ρ V hVo), J1 ρ U hUo q1, J1 ρ V hVo q2, sub_self]
        let A : ℝ := (ν.real U)⁻¹ + (ν.real V)⁻¹
        let B : ℝ := (ρ.real U)⁻¹ + (ρ.real V)⁻¹
        have hApos : 0 < A := add_pos (inv_pos.2 p1) (inv_pos.2 p2)
        have hBpos : 0 < B := add_pos (inv_pos.2 q1) (inv_pos.2 q2)
        have aA : ∀ y, |a y| ≤ A := fun y => by
          have e1 := J0 ν U y; have e2 := J0 ν V y; have e3 := Jle ν U y; have e4 := Jle ν V y
          rw [abs_le]; simp only [a, A]; constructor <;> linarith only [e1, e2, e3, e4]
        have bB : ∀ y, |b y| ≤ B := fun y => by
          have e1 := J0 ρ U y; have e2 := J0 ρ V y; have e3 := Jle ρ U y; have e4 := Jle ρ V y
          rw [abs_le]; simp only [b, B]; constructor <;> linarith only [e1, e2, e3, e4]
        let C : ℝ := A * B
        have hCpos : 0 < C := mul_pos hApos hBpos
        let h : 𝒴 × 𝒴 → ℝ := fun w => a w.1 * b w.2
        have hm : Measurable h := (am.comp measurable_fst).mul (bm.comp measurable_snd)
        have hhC : ∀ w, |h w| ≤ C := fun w => by
          simp only [h, C]
          rw [abs_mul]
          exact mul_le_mul (aA _) (bB _) (abs_nonneg _) hApos.le
        let s : ℝ := min (1 / C) (δ / (ε * C ^ 2 + 1))
        have hs0 : 0 < s := by
          refine lt_min (one_div_pos.2 hCpos) ?_
          have : (0 : ℝ) < δ := by exact_mod_cast hδ
          exact div_pos this (add_pos_of_nonneg_of_pos (mul_nonneg ε.coe_nonneg (sq_nonneg C)) one_pos)
        have hsC : s * C ≤ 1 := by
          have : s ≤ 1 / C := min_le_left _ _
          rwa [le_div_iff₀ hCpos] at this
        have hsε : s * (ε * C ^ 2) ≤ δ := by
          have h1 : s ≤ δ / (ε * C ^ 2 + 1) := min_le_right _ _
          rw [le_div_iff₀ (add_pos_of_nonneg_of_pos (mul_nonneg ε.coe_nonneg (sq_nonneg C)) one_pos)] at h1
          linarith only [h1, hs0]
        let f : 𝒴 × 𝒴 → ℝ := fun w => 1 + s * h w
        have fm : Measurable f := measurable_const.add (hm.const_mul s)
        have hsh : ∀ w, |s * h w| ≤ s * C := fun w => by
          rw [abs_mul, abs_of_pos hs0]; exact mul_le_mul_of_nonneg_left (hhC w) hs0.le
        have f0 : ∀ w, 0 ≤ f w := fun w => by
          have := (abs_le.1 (hsh w)).1
          simp only [f]; linarith only [this, hsC]
        let N : Measure (𝒴 × 𝒴) := ν.prod ρ
        let π : Measure (𝒴 × 𝒴) := N.withDensity (fun w => ENNReal.ofReal (f w))
        have fom : Measurable (fun w => ENNReal.ofReal (f w)) := ENNReal.measurable_ofReal.comp fm
        have inner1 : ∀ y, ∫⁻ y', ENNReal.ofReal (f (y, y')) ∂ρ = 1 := by
          intro y
          rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun y' => f0 (y, y'))]
          · simp only [f, h]
            rw [integral_add (integrable_const _) ((bi.const_mul _).const_mul _), integral_const_mul,
              integral_const_mul, b0]
            simp
          · simp only [f, h]
            exact (integrable_const _).add ((bi.const_mul _).const_mul _)
        have inner2 : ∀ y', ∫⁻ y, ENNReal.ofReal (f (y, y')) ∂ν = 1 := by
          intro y'
          rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun y => f0 (y, y'))]
          · simp only [f, h]
            rw [integral_add (integrable_const _) ((ai.mul_const _).const_mul _), integral_const_mul,
              integral_mul_const, a0]
            simp
          · simp only [f, h]
            exact (integrable_const _).add ((ai.mul_const _).const_mul _)
        have m1 : π.map Prod.fst = ν := by
          ext E hE
          rw [Measure.map_apply measurable_fst hE, withDensity_apply _ (measurable_fst hE), ← Set.prod_univ]
          simp only [N]
          rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ fom.aemeasurable]
          simp [inner1]
        have m2 : π.map Prod.snd = ρ := by
          ext E hE
          rw [Measure.map_apply measurable_snd hE, withDensity_apply _ (measurable_snd hE), ← Set.univ_prod]
          simp only [N]
          rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm' _ fom]
          simp [inner2]
        have hπp : IsProbabilityMeasure π := by
          refine ⟨?_⟩
          have : π.map Prod.fst Set.univ = 1 := by rw [m1]; exact measure_univ
          rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
        have hKL : InformationTheory.klDiv π N ≤ ENNReal.ofReal ((s * C) ^ 2) := by
          rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
          have h1 : ∀ᵐ w ∂N, ENNReal.ofReal (InformationTheory.klFun (π.rnDeriv N w).toReal) ≤
              ENNReal.ofReal ((s * C) ^ 2) := by
            filter_upwards [Measure.rnDeriv_withDensity N fom] with w hw
            rw [hw, ENNReal.toReal_ofReal (f0 w)]
            apply ENNReal.ofReal_le_ofReal
            have h2 : InformationTheory.klFun (f w) ≤ (f w - 1) ^ 2 := by
              rw [InformationTheory.klFun_apply]
              rcases (f0 w).eq_or_lt with h3 | h3
              · rw [← h3]; norm_num
              · have := Real.log_le_sub_one_of_pos h3
                linarith only [mul_le_mul_of_nonneg_left this h3.le]
            refine h2.trans ?_
            have h4 : f w - 1 = s * h w := by simp only [f]; ring
            rw [h4]
            exact sq_le_sq' (abs_le.1 (hsh w)).1 (abs_le.1 (hsh w)).2
          refine (lintegral_mono_ae h1).trans ?_
          simp [N]
        -- the cost
        have hI : ∫⁻ w, k w.1 w.2 ∂N = ∫⁻ y', ∫⁻ y, k y y' ∂ν ∂ρ :=
          lintegral_prod_symm' (fun w : 𝒴 × 𝒴 => k w.1 w.2) hkm
        have hIfin : ∫⁻ w, k w.1 w.2 ∂N ≠ ⊤ := by rw [hI]; exact hfin.ne
        let kr : 𝒴 × 𝒴 → ℝ := fun w => (k w.1 w.2).toReal
        have krm : Measurable kr := hkm.ennreal_toReal
        have kri : Integrable kr N := integrable_toReal_of_lintegral_ne_top hkm.aemeasurable hIfin
        have kfin : ∀ᵐ w ∂N, k w.1 w.2 < ⊤ := ae_lt_top hkm hIfin
        have krI : ∫ w, kr w ∂N = (∫⁻ w, k w.1 w.2 ∂N).toReal :=
          integral_toReal hkm.aemeasurable kfin
        have hki : Integrable (fun w => h w * kr w) N :=
          kri.bdd_mul hm.aestronglyMeasurable (c := C) (ae_of_all _ fun w => hhC w)
        have fki : Integrable (fun w => f w * kr w) N := by
          have : (fun w => f w * kr w) = fun w => kr w + s * (h w * kr w) := by
            funext w; simp only [f]; ring
          rw [this]
          exact kri.add (hki.const_mul s)
        have cost : ∫⁻ w, k w.1 w.2 ∂π = ENNReal.ofReal (∫ w, f w * kr w ∂N) := by
          rw [lintegral_withDensity_eq_lintegral_mul _ fom hkm,
            ofReal_integral_eq_lintegral_ofReal fki (ae_of_all _ fun w => mul_nonneg (f0 w) ENNReal.toReal_nonneg)]
          apply lintegral_congr_ae
          filter_upwards [kfin] with w hw
          simp only [Pi.mul_apply]
          rw [ENNReal.ofReal_mul (f0 w), ENNReal.ofReal_toReal hw.ne]
        have Jprod : ∀ O O' : Set 𝒴, IsOpen O → IsOpen O' → 0 < ν.real O → 0 < ρ.real O' →
            Integrable (fun w : 𝒴 × 𝒴 => J ν O w.1 * J ρ O' w.2) N ∧
            ∫ w : 𝒴 × 𝒴, J ν O w.1 * J ρ O' w.2 ∂N = 1 := by
          intro O O' hO hO' h1 h2
          refine ⟨(Ji ν O hO).mul_prod (Ji ρ O' hO'), ?_⟩
          rw [integral_prod_mul (J ν O) (J ρ O'), J1 ν O hO h1, J1 ρ O' hO' h2, one_mul]
        obtain ⟨i11, e11⟩ := Jprod U U hUo hUo p1 q1
        obtain ⟨i12, e12⟩ := Jprod U V hUo hVo p1 q2
        obtain ⟨i21, e21⟩ := Jprod V U hVo hUo p2 q1
        obtain ⟨i22, e22⟩ := Jprod V V hVo hVo p2 q2
        have hneg : ∫ w, h w * kr w ∂N ≤ -(4 * δ) := by
          let G : 𝒴 × 𝒴 → ℝ := fun w => (δ : ℝ) * (J ν U w.1 * J ρ U w.2) + δ * (J ν V w.1 * J ρ V w.2)
            - r * (J ν U w.1 * J ρ V w.2) - r * (J ν V w.1 * J ρ U w.2)
          have iG : Integrable G N :=
            (((i11.const_mul _).add (i22.const_mul _)).sub (i12.const_mul _)).sub (i21.const_mul _)
          have eG : ∫ w, G w ∂N = -(4 * δ) := by
            simp only [G]
            have s1 : Integrable (fun w : 𝒴 × 𝒴 => (δ : ℝ) * (J ν U w.1 * J ρ U w.2) + δ * (J ν V w.1 * J ρ V w.2)) N :=
              (i11.const_mul _).add (i22.const_mul _)
            have s2 : Integrable (fun w : 𝒴 × 𝒴 => (δ : ℝ) * (J ν U w.1 * J ρ U w.2) + δ * (J ν V w.1 * J ρ V w.2)
                - r * (J ν U w.1 * J ρ V w.2)) N := s1.sub (i12.const_mul _)
            rw [integral_sub s2 (i21.const_mul _), integral_sub s1 (i12.const_mul _),
              integral_add (i11.const_mul _) (i22.const_mul _)]
            simp only [integral_const_mul]
            rw [e11, e12, e21, e22, ← hδ3]
            push_cast; ring
          rw [← eG]
          refine integral_mono_ae hki iG ?_
          filter_upwards [kfin] with w hw
          have g0 : ∀ O O' : Set 𝒴, 0 ≤ J ν O w.1 * J ρ O' w.2 := fun O O' => mul_nonneg (J0 _ _ _) (J0 _ _ _)
          have up : ∀ O O' : Set 𝒴, (∀ a ∈ O, ∀ b ∈ O', k a b < δ) →
              (J ν O w.1 * J ρ O' w.2) * kr w ≤ δ * (J ν O w.1 * J ρ O' w.2) := by
            intro O O' hOO
            by_cases h1 : w.1 ∈ O
            · by_cases h2 : w.2 ∈ O'
              · have h3 : kr w ≤ δ := by
                  have := ENNReal.toReal_mono ENNReal.coe_ne_top (hOO _ h1 _ h2).le
                  simpa using this
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right h3 (g0 O O')
              · simp [J, h2]
            · simp [J, h1]
          have lo : ∀ O O' : Set 𝒴, (∀ a ∈ O, ∀ b ∈ O', (r : ℝ≥0∞) < k a b) →
              r * (J ν O w.1 * J ρ O' w.2) ≤ (J ν O w.1 * J ρ O' w.2) * kr w := by
            intro O O' hOO
            by_cases h1 : w.1 ∈ O
            · by_cases h2 : w.2 ∈ O'
              · have h3 : r ≤ kr w := by
                  have := ENNReal.toReal_mono hw.ne (hOO _ h1 _ h2).le
                  simpa using this
                rw [mul_comm (J ν O w.1 * J ρ O' w.2)]
                exact mul_le_mul_of_nonneg_right h3 (g0 O O')
              · simp [J, h2]
            · simp [J, h1]
          have u1 := up U U kUU
          have u2 := up V V kVV
          have l1 := lo U V kUV
          have l2 := lo V U kVU
          simp only [h, a, b, G]
          linarith only [u1, u2, l1, l2]
        have hval : ∫ w, f w * kr w ∂N ≤ (∫⁻ w, k w.1 w.2 ∂N).toReal - 4 * δ * s := by
          have : (fun w => f w * kr w) = fun w => kr w + s * (h w * kr w) := by
            funext w; simp only [f]; ring
          rw [this, integral_add kri (hki.const_mul s), integral_const_mul, krI]
          linarith only [mul_le_mul_of_nonneg_left hneg hs0.le]
        have hf0 : 0 ≤ ∫ w, f w * kr w ∂N := integral_nonneg fun w => mul_nonneg (f0 w) ENNReal.toReal_nonneg
        have hT : entropicTransportCost k ε ν ρ ≤
            ENNReal.ofReal (∫ w, f w * kr w ∂N + ε * (s * C) ^ 2) := by
          unfold entropicTransportCost
          refine (iInf₂_le π ⟨hπp, m1, m2⟩).trans ?_
          rw [ENNReal.ofReal_add hf0 (mul_nonneg ε.coe_nonneg (sq_nonneg _)), ENNReal.ofReal_mul ε.coe_nonneg, cost,
            ENNReal.ofReal_coe_nnreal]
          exact add_le_add_right (mul_le_mul_right hKL _) _
        have hT' := (hI.trans hEq.symm).le.trans hT
        clear hT
        have h5 : ∫ w, f w * kr w ∂N + ε * (s * C) ^ 2 < (∫⁻ w, k w.1 w.2 ∂N).toReal := by
          have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
          have e : (ε : ℝ) * (s * C) ^ 2 = s * (s * (ε * C ^ 2)) := by ring
          rw [e]
          linarith only [mul_le_mul_of_nonneg_left hsε hs0.le, mul_pos hδ' hs0, hval]
        rw [ENNReal.le_ofReal_iff_toReal_le hIfin (add_nonneg hf0 (mul_nonneg ε.coe_nonneg (sq_nonneg _)))] at hT'
        linarith only [hT', h5]
      have fd : OTSensitivity.MaxFun.IsFunctionallyDependent P X Y F →
          xiEps k ε P X Y κF = OTSensitivity.MaxFun.MK k (P.map Y) := by
        rintro ⟨f, hf, hYf⟩
        obtain ⟨hM, hFm, hFc⟩ := hκF
        have hν : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
        have hμ : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
        let _ := TopologicalSpace.upgradeIsCompletelyMetrizable 𝒴
        have hf' : Measurable[m𝒳] f := hf.mono hF le_rfl
        let κf : Kernel 𝒳 𝒴 := Kernel.deterministic f hf'
        have hκf : ∀ x, κf x = Measure.dirac (f x) := fun x => Kernel.deterministic_apply hf' x
        have hae := uniq (P.map X) κF κf ⟨F, hF⟩ hFm (by
          intro B hB
          have : (fun x => κf x B) = (f ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) := by
            funext x
            rw [hκf, Measure.dirac_apply' _ hB]
            rfl
          rw [this]
          exact (@measurable_const _ _ _ F 1).indicator (hf hB)) (by
          intro A hA B hB
          rw [← hFc A hA B hB]
          have : (fun x => κf x B) = (f ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) := by
            funext x
            rw [hκf, Measure.dirac_apply' _ hB]
            rfl
          rw [this, lintegral_indicator (hf' hB), setLIntegral_const, one_mul,
            Measure.restrict_apply (hf' hB), Measure.map_apply hX ((hf' hB).inter (hF A hA))]
          apply measure_congr
          filter_upwards [hYf] with ω hω
          apply propext
          show (X ω ∈ A ∧ Y ω ∈ B) ↔ (f (X ω) ∈ B ∧ X ω ∈ A)
          rw [hω]
          exact and_comm)
        have h1 := avg κF (by
          intro B hB
          have := hFc Set.univ (@MeasurableSet.univ _ F) B hB
          simpa using this)
        rw [← h1]
        unfold xiEps
        apply lintegral_congr_ae
        filter_upwards [hae] with x hx
        rw [hx, hκf, dirac, lintegral_dirac]
      have fdc : OTSensitivity.MaxFun.MK k (P.map Y) < ⊤ →
          xiEps k ε P X Y κF = OTSensitivity.MaxFun.MK k (P.map Y) →
          OTSensitivity.MaxFun.IsFunctionallyDependent P X Y F := by
        intro hfin hEq
        obtain ⟨hM, hFm, hFc⟩ := hκF
        have hν : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
        have hμ : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
        let _ := TopologicalSpace.upgradeIsCompletelyMetrizable 𝒴
        have hkm : Measurable (fun w : 𝒴 × 𝒴 => k w.1 w.2) := hk.1.measurable
        have hmarg : ∀ B : Set 𝒴, MeasurableSet B → P (Y ⁻¹' B) = ∫⁻ x, κF x B ∂(P.map X) := by
          intro B hB
          have := hFc Set.univ (@MeasurableSet.univ _ F) B hB
          simpa using this
        have h1 := avg κF hmarg
        have hm : Measurable (fun y' => ∫⁻ y, k y y' ∂(P.map Y)) := hkm.lintegral_prod_left'
        have hUm : Measurable (fun x => ∫⁻ y', ∫⁻ y, k y y' ∂(P.map Y) ∂(κF x)) := hm.lintegral_kernel
        have hae1 : ∀ᵐ x ∂(P.map X), entropicTransportCost k ε (P.map Y) (κF x) =
            ∫⁻ y', ∫⁻ y, k y y' ∂(P.map Y) ∂(κF x) := by
          refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun x => upper (P.map Y) (κF x)) ?_ hUm.aemeasurable ?_
          · exact (hEq.trans_lt hfin).ne
          · rw [h1]; exact hEq.ge
        have hae2 : ∀ᵐ x ∂(P.map X), ∫⁻ y', ∫⁻ y, k y y' ∂(P.map Y) ∂(κF x) < ⊤ :=
          ae_lt_top hUm (by rw [h1]; exact hfin.ne)
        have hSm : MeasurableSet (P.map Y).supportᶜ := Measure.isClosed_support.measurableSet.compl
        have hae3 : ∀ᵐ x ∂(P.map X), κF x (P.map Y).supportᶜ = 0 := by
          have h2 := hmarg _ hSm
          rw [← Measure.map_apply hY hSm, Measure.measure_compl_support] at h2
          exact (lintegral_eq_zero_iff (κF.measurable_coe hSm)).1 h2.symm
        have hae4 : ∀ᵐ x ∂(P.map X), ∃ y, κF x = Measure.dirac y := by
          filter_upwards [hae1, hae2, hae3] with x h1 h2 h3
          exact strict (P.map Y) (κF x) h3 h2 h1
        have hne : Nonempty 𝒴 := nonempty_of_isProbabilityMeasure (P.map Y)
        let e : 𝒴 → ℝ := embeddingReal 𝒴
        have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal 𝒴
        obtain ⟨G, hGm, hGe⟩ := he.exists_measurable_extend (g := (id : 𝒴 → 𝒴)) measurable_id (fun _ => hne)
        let φ : 𝒴 → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (e y))
        have hφ : Measurable φ := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp he.measurable)
        let f : 𝒳 → 𝒴 := fun x => G (Real.log (∫⁻ y, φ y ∂(κF x)).toReal)
        have hF1 : @Measurable 𝒳 (Measure 𝒴) F _ (fun x => κF x) :=
          @Measure.measurable_of_measurable_coe 𝒴 𝒳 _ F _ hFm
        have hf : Measurable[F] f := by
          have h2 : @Measurable 𝒳 ℝ≥0∞ F _ (fun x => ∫⁻ y, φ y ∂(κF x)) :=
            (Measure.measurable_lintegral hφ).comp hF1
          exact hGm.comp (Real.measurable_log.comp (ENNReal.measurable_toReal.comp h2))
        have hdir : ∀ᵐ x ∂(P.map X), κF x = Measure.dirac (f x) := by
          filter_upwards [hae4] with x hx
          obtain ⟨y, hy⟩ := hx
          have : f x = y := by
            simp only [f]
            rw [hy, lintegral_dirac]
            simp only [φ]
            rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
            exact congrFun hGe y
          rw [this, hy]
        refine ⟨f, hf, ?_⟩
        have hf' : Measurable[m𝒳] f := hf.mono hF le_rfl
        have hfX : Measurable (fun ω => f (X ω)) := hf'.comp hX
        have hlaw : P.map (fun ω => (f (X ω), Y ω)) = P.map (fun ω => (f (X ω), f (X ω))) := by
          have := Measure.isProbabilityMeasure_map (μ := P) (hfX.prodMk hY).aemeasurable
          refine Measure.ext_prod (μ := P.map (fun ω => (f (X ω), Y ω))) ?_
          intro s t hs ht
          rw [Measure.map_apply (hfX.prodMk hY) (hs.prod ht), Measure.map_apply (hfX.prodMk hfX) (hs.prod ht)]
          have e1 : (fun ω => (f (X ω), Y ω)) ⁻¹' (s ×ˢ t) = X ⁻¹' (f ⁻¹' s) ∩ Y ⁻¹' t := by
            ext ω; simp
          have e2 : (fun ω => (f (X ω), f (X ω))) ⁻¹' (s ×ˢ t) = X ⁻¹' (f ⁻¹' t ∩ f ⁻¹' s) := by
            ext ω; simp [and_comm]
          rw [e1, e2, hFc _ (hf hs) t ht]
          have e3 : ∫⁻ x in f ⁻¹' s, κF x t ∂(P.map X) =
              ∫⁻ x in f ⁻¹' s, (f ⁻¹' t).indicator (fun _ => (1 : ℝ≥0∞)) x ∂(P.map X) := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_of_ae hdir] with x hx
            rw [hx, Measure.dirac_apply' _ ht]
            rfl
          rw [e3, lintegral_indicator (hf' ht), setLIntegral_const, one_mul,
            Measure.restrict_apply (hf' ht), Measure.map_apply hX ((hf' ht).inter (hf' hs))]
        have hdiag : MeasurableSet {w : 𝒴 × 𝒴 | w.2 = w.1} :=
          measurableSet_eq_fun measurable_snd measurable_fst
        have h3 : ∀ᵐ w ∂(P.map (fun ω => (f (X ω), Y ω))), w.2 = w.1 := by
          rw [hlaw]
          rw [ae_map_iff (hfX.prodMk hfX).aemeasurable hdiag]
          exact ae_of_all _ fun ω => rfl
        exact (ae_map_iff (hfX.prodMk hY).aemeasurable hdiag).1 h3
      have gmono : xiEps k ε P X Y κF ≤ xiEps k ε P X Y κ := by
        obtain ⟨hM, hFm, hFc⟩ := hκF
        obtain ⟨hM', hFm', hFc'⟩ := hκ
        have hν : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
        have hμ : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
        exact mono (P.map X) κF κ ⟨F, hF⟩ hFm (fun A hA B hB => by
          rw [← hFc A hA B hB, ← hFc' A (hF A hA) B hB]) (P.map Y)
      have gg : xiEps k ε P X Y κg ≤ xiEps k ε P X Y κ := by
        obtain ⟨hM, hFm, hFc⟩ := hκg
        obtain ⟨hM', hFm', hFc'⟩ := hκ
        have hν : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
        have hμ : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
        exact mono (P.map X) κg κ ⟨MeasurableSpace.comap g m𝒰, hg.comap_le⟩ hFm (fun A hA B hB => by
          rw [← hFc A hA B hB, ← hFc' A (hg.comap_le A hA) B hB]) (P.map Y)
      have gU : xiEps k ε P (g ∘ X) Y κU = xiEps k ε P X Y κg := by
        obtain ⟨hM, hFm, hFc⟩ := hκg
        obtain ⟨hM', hFm', hFc'⟩ := hκU
        have hν : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
        have hμ : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
        have hmap : P.map (g ∘ X) = (P.map X).map g := (Measure.map_map hg hX).symm
        have hTm : Measurable (fun u => entropicTransportCost k ε (P.map Y) (κU u)) := by
          refine measurable_of_Iic fun a => ?_
          obtain ⟨S, hS, hSa⟩ := meas (P.map Y) a
          have : (fun u => entropicTransportCost k ε (P.map Y) (κU u)) ⁻¹' Set.Iic a = κU ⁻¹' S := by
            ext x
            exact hSa (κU x) inferInstance
          rw [this]
          exact κU.measurable hS
        let κc : Kernel 𝒳 𝒴 := κU.comap g hg
        have hκc : ∀ x, κc x = κU (g x) := fun x => Kernel.comap_apply κU hg x
        have hMc : IsMarkovKernel κc := by simp only [κc]; infer_instance
        have hae := uniq (P.map X) κc κg ⟨MeasurableSpace.comap g m𝒰, hg.comap_le⟩ (by
          intro B hB
          have h1 : Measurable (fun u => κU u B) := κU.measurable_coe hB
          exact h1.comp (comap_measurable g)) hFm (by
          rintro A hA B hB
          rw [← hFc A hA B hB]
          obtain ⟨A', hA', rfl⟩ := hA
          have h2 := hFc' A' hA' B hB
          rw [hmap, setLIntegral_map hA' (κU.measurable_coe hB) hg] at h2
          simp only [hκc]
          rw [← h2]
          rfl)
        unfold xiEps
        rw [hmap, lintegral_map hTm hg]
        apply lintegral_congr_ae
        filter_upwards [hae] with x hx
        rw [← hx, hκc]
      have ginj : OTSensitivity.Info.IsInjectiveAE (P.map X) g → xiEps k ε P X Y κ = xiEps k ε P X Y κg := by
        rintro ⟨S, hS, hS0, hinj⟩
        obtain ⟨hM, hFm, hFc⟩ := hκg
        obtain ⟨hM', hFm', hFc'⟩ := hκ
        have hμ : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
        let _ := TopologicalSpace.upgradeIsCompletelyMetrizable 𝒰
        have hae := uniq (P.map X) κ κg ⟨m𝒳, le_rfl⟩ hFm' (fun B hB => κg.measurable_coe hB) (by
          intro A hA B hB
          rw [← hFc' A hA B hB]
          have hAS : MeasurableSet (A ∩ S) := MeasurableSet.inter hA hS
          let A' : Set 𝒳 := g ⁻¹' (g '' (A ∩ S))
          have hA'' : MeasurableSet (g '' (A ∩ S)) :=
            hAS.image_of_measurable_injOn hg (hinj.mono Set.inter_subset_right)
          have hA' : MeasurableSet[MeasurableSpace.comap g m𝒰] A' := ⟨_, hA'', rfl⟩
          have hAA : ∀ x ∈ S, (x ∈ A ↔ x ∈ A') := by
            intro x hx
            constructor
            · intro h; exact ⟨x, ⟨h, hx⟩, rfl⟩
            · rintro ⟨z, ⟨hz, hzS⟩, hzx⟩
              rwa [← hinj hzS hx hzx]
          have hSae : ∀ᵐ x ∂(P.map X), x ∈ S := by rw [ae_iff]; exact hS0
          have hAe : A =ᵐ[P.map X] A' := by
            filter_upwards [hSae] with x hx
            exact propext (hAA x hx)
          rw [setLIntegral_congr hAe, ← hFc A' hA' B hB]
          apply measure_congr
          filter_upwards [ae_of_ae_map hX.aemeasurable hSae] with ω hω
          apply propext
          show (X ω ∈ A ∧ Y ω ∈ B) ↔ (X ω ∈ A' ∧ Y ω ∈ B)
          rw [hAA _ hω])
        unfold xiEps
        apply lintegral_congr_ae
        filter_upwards [hae] with x hx
        rw [hx]
      have levy : Tendsto (fun n => xiEps k ε P X Y (κs n)) atTop (𝓝 (xiEps k ε P X Y κsup)) := by
        obtain ⟨hM, hFm, hFc⟩ := hκsup
        have hM' : ∀ n, IsMarkovKernel (κs n) := fun n => (hκs n).1
        have hν : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
        have hμ : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
        have hsup : (⨆ n, Fs n) ≤ m𝒳 := iSup_le hle
        have hset : ∀ n, ∀ A : Set 𝒳, MeasurableSet[Fs n] A → ∀ B : Set 𝒴, MeasurableSet B →
            ∫⁻ x in A, κs n x B ∂(P.map X) = ∫⁻ x in A, κsup x B ∂(P.map X) := by
          intro n A hA B hB
          rw [← (hκs n).2.2 A hA B hB, ← hFc A (le_iSup Fs n A hA) B hB]
        have hupper : ∀ n, xiEps k ε P X Y (κs n) ≤ xiEps k ε P X Y κsup := fun n =>
          mono (P.map X) (κs n) κsup ⟨Fs n, hle n⟩ (hκs n).2.1 (hset n) (P.map Y)
        obtain ⟨D, hDc, hDm, hDw, -⟩ := basis
        have : Countable D := hDc.to_subtype
        let ℱ : Filtration ℕ m𝒳 := ⟨Fs, hmono, hle⟩
        have hconv : ∀ᵐ x ∂(P.map X), ∀ B : D,
            Tendsto (fun n => (κs n x B).toReal) atTop (𝓝 (κsup x B).toReal) := by
          rw [ae_all_iff]
          rintro ⟨B, hB⟩
          have hBm := hDm B hB
          have h1 := tendsto_ae_condExp (μ := P.map X) (ℱ := ℱ) (fun x => (κsup x B).toReal)
          have h2 := cexp (P.map X) κsup κsup ⟨⨆ n, Fs n, hsup⟩ hFm (fun _ _ _ _ => rfl) B hBm
          have h3 : ∀ᵐ x ∂(P.map X), ∀ n, (κs n x B).toReal =
              ((P.map X)[fun x => (κsup x B).toReal | Fs n]) x := by
            rw [ae_all_iff]
            exact fun n => cexp (P.map X) (κs n) κsup ⟨Fs n, hle n⟩ (hκs n).2.1 (hset n) B hBm
          filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
          have hx2' : (κsup x B).toReal = ((P.map X)[fun x => (κsup x B).toReal | ⨆ n, Fs n]) x := hx2
          simp only [hx3]
          rw [hx2']
          exact hx1
        have hlow : xiEps k ε P X Y κsup ≤ liminf (fun n => xiEps k ε P X Y (κs n)) atTop := by
          unfold xiEps
          refine le_trans ?_ (lintegral_liminf_le fun n => measK (P.map Y) (κs n))
          apply lintegral_mono_ae
          filter_upwards [hconv] with x hx
          exact (lscc (P.map Y)).1 (fun n => κs n x) (κsup x) (fun n => inferInstance) inferInstance
            (hDw _ _ (fun n => inferInstance) inferInstance fun B hB => hx ⟨B, hB⟩)
        exact tendsto_of_le_liminf_of_limsup_le hlow
          (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hupper))
      have hν : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
      have hMF := hκF.1
      have hup : xiEps k ε P X Y κF ≤ OTSensitivity.MaxFun.MK k (P.map Y) := by
        rw [← avg κF (fun B hB => by
          have := hκF.2.2 Set.univ (@MeasurableSet.univ _ F) B hB
          simpa using this)]
        exact lintegral_mono fun x => upper (P.map Y) (κF x)
      refine ⟨⟨?_, hup, fun h => hup.trans_lt h⟩, fd, fdc, gmono, ⟨gU.le.trans gg, gU, fun h => (ginj h).trans gU.symm⟩, levy⟩
      unfold OTSensitivity.MaxFun.xi xiEps
      refine lintegral_mono fun x => ?_
      unfold RWPI.SqrtLasso.transportCost entropicTransportCost
      exact iInf₂_mono fun π hπ => le_self_add
