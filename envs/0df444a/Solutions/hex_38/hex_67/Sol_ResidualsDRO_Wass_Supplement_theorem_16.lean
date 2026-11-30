-- Prove2me | solution 1 for ResidualsDRO.Wass.Supplement.theorem_16
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:17:11.975827+00:00
-- url     : https://prove2.me/submissions/238244b5-21a3-41bb-a228-d43506ce00e1

import Mathlib
import Definitions.hex_da.hex_e4.Def_ResidualsDRO_Wass_Supplement_Infinity

open MeasureTheory Filter
open scoped ENNReal Topology

open ResidualsDRO
open ResidualsDRO.Wass
open ResidualsDRO.Wass.Supplement

/-- Full source conclusion, at a fixed covariate satisfying the almost-everywhere hypotheses; sample sizes start at one. -/
theorem solution
    {dx dy dz : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model dx dy dz Ω) (P : Measure Ω) (x : E dx)
    (ps : E dx → (n : ℕ) → Set (Fin n → ℝ)) (μ : E dx → ℕ → ℝ)
    (L : E dz → ℝ) (Cζ ρ : ℝ) (h : UAssumptions M P x ps μ L Cζ ρ)
    : Vanishes P (fun n ω => error (uvalue M ps μ x n ω) (vstar M x)) ∧
    Vanishes P (fun n ω => deviation (usolutions M ps μ x n ω) (solutions M x)) ∧
    Vanishes P (fun n ω => ⨆ z ∈ usolutions M ps μ x n ω,
      error (g M x z) (vstar M x)) := by
        obtain ⟨hS, hUR, hA9, hA10, hA11, hA12, hA13, hμ⟩ := h
        obtain ⟨hxX, hP, hPε, hPX, hPXc, hZne, hZc, hYne, hYc, hYconv, hproj, hmproj, hmf, hint,
          hmean, hae1, hae2, hintc, hlsc⟩ := hS
        obtain ⟨z0, hz0Z, hz0min⟩ := hlsc.exists_isMinOn hZne hZc
        have hgv : ∀ z ∈ M.Z, vstar M x ≤ g M x z := by
          intro z hz
          exact csInf_le ⟨g M x z0, by rintro _ ⟨u, hu, rfl⟩; exact hz0min hu⟩ ⟨z, hz, rfl⟩
        have hv : vstar M x = g M x z0 :=
          le_antisymm (hgv z0 hz0Z) (le_csInf (hZne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hz0min hu))
        have hU : Vanishes P (fun n ω => uniformError M (uobj M ps μ x n ω) x) := by
          intro η hη
          obtain ⟨hρ, hCζ, N, hN⟩ := hA12
          obtain ⟨hL, Lb, hLb⟩ := hA9
          obtain ⟨hc2int, ⟨Bd, hBd⟩, hT13⟩ := hA13
          have hLb' : ∀ z ∈ M.Z, L z ≤ Lb := fun z hz => hLb ⟨z, hz, rfl⟩
          have hLb0 : 0 ≤ Lb := (hL z0 hz0Z).1.trans (hLb' z0 hz0Z)
          have hBd' : ∀ z ∈ M.Z, ∫ e, (M.c z (M.D.fstar x + e)) ^ 2 ∂M.Pε ≤ Bd :=
            fun z hz => hBd ⟨z, hz, rfl⟩
          obtain ⟨u, hu⟩ : ∃ u : ℝ, u = η / (16 * (Lb + 1)) := ⟨_, rfl⟩
          have hu0 : 0 < u := by rw [hu]; exact div_pos hη (by linarith)
          have hLu : Lb * u ≤ η / 16 := by
            have : (Lb + 1) * u = η / 16 := by rw [hu]; field_simp
            nlinarith
          obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (min 1 (η / 4)) (min u (u ^ 2 / (Cζ + 1))) := ⟨_, rfl⟩
          have hδ0 : 0 < δ := by
            rw [hδ]
            exact lt_min (lt_min one_pos (by linarith)) (lt_min hu0 (div_pos (pow_pos hu0 2) (by linarith)))
          have hδ1 : δ ≤ 1 := hδ ▸ (min_le_left _ _).trans (min_le_left _ _)
          have hδ2 : δ ≤ η / 4 := hδ ▸ (min_le_left _ _).trans (min_le_right _ _)
          have hδ3 : δ ≤ u := hδ ▸ (min_le_right _ _).trans (min_le_left _ _)
          have hδ4 : δ ≤ u ^ 2 / (Cζ + 1) := hδ ▸ (min_le_right _ _).trans (min_le_right _ _)
          have hδ5 : (Cζ + 1) * δ ≤ u ^ 2 := by
            rw [le_div_iff₀ (by linarith)] at hδ4; linarith
          -- rates
          have hw : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(ρ - 1))) atTop (𝓝 0) :=
            (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
          have hev1 : ∀ᶠ n in atTop, Lb * μ x n ≤ η / 4 := by
            have : Tendsto (fun n => Lb * μ x n) atTop (𝓝 0) := by simpa using hμ.const_mul Lb
            exact this.eventually (eventually_le_nhds (by linarith))
          have hev2 : ∀ᶠ n : ℕ in atTop, Cζ * (n : ℝ) ^ (-(ρ - 1)) * (Bd + 1) ≤ (η / 8) ^ 2 := by
            have : Tendsto (fun n : ℕ => Cζ * (n : ℝ) ^ (-(ρ - 1)) * (Bd + 1)) atTop (𝓝 0) := by
              simpa using (hw.const_mul Cζ).mul_const (Bd + 1)
            exact this.eventually (eventually_le_nhds (by positivity))
          have hG : ∀ᵐ ω ∂P, ∀ i : ℕ, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴 := by
            rw [ae_all_iff]; intro i
            filter_upwards [hae2 i] with ω hω using hω.2
          -- Cauchy–Schwarz against the ambiguity weights
          have hCS : ∀ n : ℕ, N ≤ n → 1 ≤ n → ∀ p ∈ ps x n, ∀ a : Fin n → ℝ,
              (∑ i, (p i - (n : ℝ)⁻¹) * a i) ^ 2 ≤ Cζ * (n : ℝ) ^ (-ρ) * ∑ i, a i ^ 2 := by
            intro n hnN hn1 p hp a
            have hpos : 0 < Cζ * (n : ℝ) ^ (-ρ) :=
              mul_pos hCζ (Real.rpow_pos_of_pos (by exact_mod_cast hn1) _)
            have hle : ∑ i, (p i - (n : ℝ)⁻¹) ^ 2 ≤ Cζ * (n : ℝ) ^ (-ρ) := by
              rw [← hN n hnN hn1]
              have hbdd : BddAbove (Set.range fun q : ps x n => ∑ i, ((q : Fin n → ℝ) i - (n : ℝ)⁻¹) ^ 2) := by
                by_contra hnb
                have := Real.iSup_of_not_bddAbove hnb
                rw [hN n hnN hn1] at this
                linarith
              exact le_ciSup (f := fun q : ps x n => ∑ i, ((q : Fin n → ℝ) i - (n : ℝ)⁻¹) ^ 2) hbdd ⟨p, hp⟩
            exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
              (mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun i _ => sq_nonneg _))
          -- deterministic key bound
          have hkey : ∀ n : ℕ, N ≤ n → 1 ≤ n → Lb * μ x n ≤ η / 4 →
              Cζ * (n : ℝ) ^ (-(ρ - 1)) * (Bd + 1) ≤ (η / 8) ^ 2 → ∀ ω : Ω,
              (∀ i : ℕ, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴) →
              uniformError M (Unified.gstarN M.c M.D x n ω) x ≤ ENNReal.ofReal δ →
              (⨆ z ∈ M.Z, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i : Fin n, (M.c z (M.D.fstar x + M.D.eps i ω)) ^ 2 -
                ∫ e, (M.c z (M.D.fstar x + e)) ^ 2 ∂M.Pε|) ≤ ENNReal.ofReal δ →
              ENNReal.ofReal ‖M.D.fstar x - M.D.fhat n ω x‖ ≤ ENNReal.ofReal δ →
              ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i : Fin n,
                ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ 2) ≤ ENNReal.ofReal δ →
              uniformError M (uobj M ps μ x n ω) x ≤ ENNReal.ofReal η := by
            intro n hnN hn1 h1 h2 ω hω hA hTb hd he
            obtain ⟨hμ0, hpne, hpsimp, hreg⟩ := hUR n hn1
            have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
            have hwle : (n : ℝ) ^ (-(ρ - 1)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
            have hw0 : 0 ≤ (n : ℝ) ^ (-(ρ - 1)) := Real.rpow_nonneg hn0.le _
            have hwn : (n : ℝ) ^ (-ρ) * n = (n : ℝ) ^ (-(ρ - 1)) := by
              rw [← Real.rpow_add_one hn0.ne']; congr 1; ring
            set d := ‖M.D.fstar x - M.D.fhat n ω x‖ with hd_def
            set r : Fin n → ℝ := fun i => ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ with hr_def
            have hdδ : d ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ0.le).1 hd
            have heδ : (n : ℝ)⁻¹ * ∑ i, r i ^ 2 ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ0.le).1 he
            have he0 : 0 ≤ (n : ℝ)⁻¹ * ∑ i, r i ^ 2 :=
              mul_nonneg (inv_nonneg.2 hn0.le) (Finset.sum_nonneg fun i _ => sq_nonneg _)
            have hδu2 : δ ≤ u ^ 2 := hδ4.trans (div_le_self (sq_nonneg _) (by linarith))
            have hJ : |(n : ℝ)⁻¹ * ∑ i, r i| ≤ u := by
              apply abs_le_of_sq_le_sq _ hu0.le
              have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) r
              simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one] at hc
              have : ((n : ℝ)⁻¹ * ∑ i, r i) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, r i ^ 2 := by
                rw [mul_pow]
                calc (n : ℝ)⁻¹ ^ 2 * (∑ i, r i) ^ 2 ≤ (n : ℝ)⁻¹ ^ 2 * (n * ∑ i, r i ^ 2) :=
                      mul_le_mul_of_nonneg_left hc (sq_nonneg _)
                  _ = (n : ℝ)⁻¹ * ∑ i, r i ^ 2 := by field_simp
              linarith
            have hpb : ∀ z ∈ M.Z, ∀ p ∈ ps x n,
                |∑ i, p i * (⨆ y : Unified.scenarioBall M.D x (μ x n) n ω i, M.c z y) -
                  Unified.gstarN M.c M.D x n ω z| ≤ η / 4 + 3 * η / 8 + η / 8 := by
              intro z hz p hp
              obtain ⟨hp0, hp1⟩ := hpsimp p hp
              obtain ⟨hLz0, hLip⟩ := hL z hz
              have hLz := hLb' z hz
              set c : Fin n → ℝ := fun i => M.c z (M.D.fstar x + M.D.eps i ω) with hc_def
              set s : Fin n → ℝ := fun i => ⨆ y : Unified.scenarioBall M.D x (μ x n) n ω i, M.c z y
                with hs_def
              have hsi : ∀ i, |s i - c i| ≤ Lb * (μ x n + 2 * (d + r i)) := by
                intro i
                have hwY : M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴 := hω i
                obtain ⟨hscY, hscmin⟩ : Unified.scenario M.D x n ω i ∈ M.D.𝒴 ∧ ∀ y ∈ M.D.𝒴,
                    ‖(M.D.fhat n ω x + Unified.residual M.D n ω i) - Unified.scenario M.D x n ω i‖ ≤
                      ‖(M.D.fhat n ω x + Unified.residual M.D n ω i) - y‖ :=
                  hproj (M.D.fhat n ω x + Unified.residual M.D n ω i)
                have hvw : ‖(M.D.fhat n ω x + Unified.residual M.D n ω i) -
                    (M.D.fstar x + M.D.eps i ω)‖ ≤ d + r i := by
                  have : (M.D.fhat n ω x + Unified.residual M.D n ω i) - (M.D.fstar x + M.D.eps i ω) =
                      -(M.D.fstar x - M.D.fhat n ω x) +
                        (M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)) := by
                    simp only [Unified.residual]; abel
                  rw [this]
                  exact (norm_add_le _ _).trans (by rw [norm_neg])
                have hsw : ‖Unified.scenario M.D x n ω i - (M.D.fstar x + M.D.eps i ω)‖ ≤
                    2 * (d + r i) := by
                  have h1 := hscmin _ hwY
                  have h2 := norm_sub_le_norm_sub_add_norm_sub (Unified.scenario M.D x n ω i)
                    (M.D.fhat n ω x + Unified.residual M.D n ω i) (M.D.fstar x + M.D.eps i ω)
                  rw [norm_sub_rev] at h1
                  linarith
                have hr0 : 0 ≤ r i := norm_nonneg _
                have hd0 : 0 ≤ d := norm_nonneg _
                have hK0 : 0 ≤ μ x n + 2 * (d + r i) := by linarith
                have hLzn : L z * (μ x n + 2 * (d + r i)) ≤ Lb * (μ x n + 2 * (d + r i)) :=
                  mul_le_mul_of_nonneg_right hLz hK0
                have hmemsc : Unified.scenario M.D x n ω i ∈ Unified.scenarioBall M.D x (μ x n) n ω i :=
                  ⟨hscY, by rw [sub_self, norm_zero]; exact hμ0⟩
                have hne : Nonempty (Unified.scenarioBall M.D x (μ x n) n ω i) := ⟨⟨_, hmemsc⟩⟩
                have hbdd : BddAbove (Set.range fun y : Unified.scenarioBall M.D x (μ x n) n ω i =>
                    M.c z y) := by
                  have := (hreg ω).2 z hz i
                  rwa [Set.image_eq_range] at this
                have hup : s i ≤ c i + L z * (μ x n + 2 * (d + r i)) := by
                  refine ciSup_le fun y => ?_
                  obtain ⟨hyY, hyb⟩ := y.2
                  have h1 := abs_le.1 (hLip y hyY _ hwY)
                  have h2 := norm_sub_le_norm_sub_add_norm_sub (y : E dy) (Unified.scenario M.D x n ω i)
                    (M.D.fstar x + M.D.eps i ω)
                  have h3 : L z * ‖(y : E dy) - (M.D.fstar x + M.D.eps i ω)‖ ≤
                      L z * (μ x n + 2 * (d + r i)) := mul_le_mul_of_nonneg_left (by linarith) hLz0
                  show M.c z y ≤ M.c z (M.D.fstar x + M.D.eps i ω) + _
                  linarith
                have hlo : c i - L z * (μ x n + 2 * (d + r i)) ≤ s i := by
                  refine le_trans ?_ (le_ciSup hbdd ⟨_, hmemsc⟩)
                  have h1 := abs_le.1 (hLip _ hscY _ hwY)
                  have h3 : L z * ‖Unified.scenario M.D x n ω i - (M.D.fstar x + M.D.eps i ω)‖ ≤
                      L z * (μ x n + 2 * (d + r i)) := mul_le_mul_of_nonneg_left (by linarith) hLz0
                  show M.c z (M.D.fstar x + M.D.eps i ω) - _ ≤ M.c z (Unified.scenario M.D x n ω i)
                  linarith
                rw [abs_le]; constructor <;> linarith
              have hsplit : ∑ i, p i * s i - Unified.gstarN M.c M.D x n ω z =
                  ∑ i, p i * (s i - c i) + ∑ i, (p i - (n : ℝ)⁻¹) * c i := by
                simp only [Unified.gstarN, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, c]
                ring
              have hA : |∑ i, p i * (s i - c i)| ≤ Lb * (μ x n + 2 * d) + 2 * Lb * ∑ i, p i * r i := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                calc ∑ i, |p i * (s i - c i)| ≤ ∑ i, p i * (Lb * (μ x n + 2 * (d + r i))) :=
                      Finset.sum_le_sum fun i _ => by
                        rw [abs_mul, abs_of_nonneg (hp0 i)]
                        exact mul_le_mul_of_nonneg_left (hsi i) (hp0 i)
                  _ = (Lb * (μ x n + 2 * d)) * ∑ i, p i + 2 * Lb * ∑ i, p i * r i := by
                      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl fun i _ => by ring
                  _ = _ := by rw [hp1, mul_one]
              have hpr : ∑ i, p i * r i = ∑ i, (p i - (n : ℝ)⁻¹) * r i + (n : ℝ)⁻¹ * ∑ i, r i := by
                simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]; ring
              have hTr : |∑ i, (p i - (n : ℝ)⁻¹) * r i| ≤ u := by
                apply abs_le_of_sq_le_sq _ hu0.le
                refine (hCS n hnN hn1 p hp r).trans ?_
                have : Cζ * (n : ℝ) ^ (-ρ) * ∑ i, r i ^ 2 =
                    Cζ * (n : ℝ) ^ (-(ρ - 1)) * ((n : ℝ)⁻¹ * ∑ i, r i ^ 2) := by
                  rw [← hwn]; field_simp
                rw [this]
                calc Cζ * (n : ℝ) ^ (-(ρ - 1)) * ((n : ℝ)⁻¹ * ∑ i, r i ^ 2) ≤ Cζ * 1 * δ :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hwle hCζ.le) heδ he0 (by linarith)
                  _ ≤ u ^ 2 := by linarith
              have hTc : |∑ i, (p i - (n : ℝ)⁻¹) * c i| ≤ η / 8 := by
                apply abs_le_of_sq_le_sq _ (by linarith)
                refine (hCS n hnN hn1 p hp c).trans ?_
                have hc2 : |(n : ℝ)⁻¹ * ∑ i, c i ^ 2 - ∫ e, (M.c z (M.D.fstar x + e)) ^ 2 ∂M.Pε| ≤ δ :=
                  (ENNReal.ofReal_le_ofReal_iff hδ0.le).1 ((le_iSup₂ (f := fun z (_ : z ∈ M.Z) =>
                    ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i : Fin n, (M.c z (M.D.fstar x + M.D.eps i ω)) ^ 2 -
                      ∫ e, (M.c z (M.D.fstar x + e)) ^ 2 ∂M.Pε|) z hz).trans hTb)
                have hc3 : (n : ℝ)⁻¹ * ∑ i, c i ^ 2 ≤ Bd + 1 := by
                  linarith [(abs_le.1 hc2).2, hBd' z hz]
                have hc0 : 0 ≤ (n : ℝ)⁻¹ * ∑ i, c i ^ 2 :=
                  mul_nonneg (inv_nonneg.2 hn0.le) (Finset.sum_nonneg fun i _ => sq_nonneg _)
                have : Cζ * (n : ℝ) ^ (-ρ) * ∑ i, c i ^ 2 =
                    Cζ * (n : ℝ) ^ (-(ρ - 1)) * ((n : ℝ)⁻¹ * ∑ i, c i ^ 2) := by
                  rw [← hwn]; field_simp
                rw [this]
                exact (mul_le_mul_of_nonneg_left hc3 (mul_nonneg hCζ.le hw0)).trans h2
              have hb1 : Lb * d ≤ Lb * u := mul_le_mul_of_nonneg_left (hdδ.trans hδ3) hLb0
              have hb2 : Lb * ∑ i, p i * r i ≤ Lb * (u + u) := by
                refine mul_le_mul_of_nonneg_left ?_ hLb0
                rw [hpr]
                linarith [le_abs_self (∑ i, (p i - (n : ℝ)⁻¹) * r i), le_abs_self ((n : ℝ)⁻¹ * ∑ i, r i)]
              rw [hsplit]
              refine (abs_add_le _ _).trans ?_
              linarith
            have hfin : ∀ z ∈ M.Z, |uobj M ps μ x n ω z - g M x z| ≤ η := by
              intro z hz
              have hpb' := hpb z hz
              have hne : Nonempty (ps x n) := hpne.to_subtype
              have hgz : |Unified.gstarN M.c M.D x n ω z - g M x z| ≤ δ :=
                (ENNReal.ofReal_le_ofReal_iff hδ0.le).1 ((le_iSup₂ (f := fun z (_ : z ∈ M.Z) =>
                  error (Unified.gstarN M.c M.D x n ω z) (g M x z)) z hz).trans hA)
              have hup : uobj M ps μ x n ω z ≤ Unified.gstarN M.c M.D x n ω z + (η / 4 + 3 * η / 8 + η / 8) :=
                ciSup_le fun p => by linarith [(abs_le.1 (hpb' p p.2)).2]
              have hbdd : BddAbove (Set.range fun p : ps x n => ∑ i, (p : Fin n → ℝ) i *
                  (⨆ y : Unified.scenarioBall M.D x (μ x n) n ω i, M.c z y)) :=
                ⟨Unified.gstarN M.c M.D x n ω z + (η / 4 + 3 * η / 8 + η / 8), by
                  rintro _ ⟨p, rfl⟩; linarith [(abs_le.1 (hpb' p p.2)).2]⟩
              obtain ⟨p0, hp0⟩ := hpne
              have hlo : Unified.gstarN M.c M.D x n ω z - (η / 4 + 3 * η / 8 + η / 8) ≤ uobj M ps μ x n ω z :=
                le_trans (by linarith [(abs_le.1 (hpb' p0 hp0)).1]) (le_ciSup hbdd ⟨p0, hp0⟩)
              rw [abs_le]; constructor <;> linarith [abs_le.1 hgz]
            exact iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal (hfin z hz)
          have hmeas : ∀ᶠ n in atTop, P {ω | ENNReal.ofReal η < uniformError M (uobj M ps μ x n ω) x} ≤
              P {ω | ENNReal.ofReal δ < uniformError M (Unified.gstarN M.c M.D x n ω) x} +
              P {ω | ENNReal.ofReal δ < ⨆ z ∈ M.Z, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i : Fin n,
                (M.c z (M.D.fstar x + M.D.eps i ω)) ^ 2 - ∫ e, (M.c z (M.D.fstar x + e)) ^ 2 ∂M.Pε|} +
              P {ω | ENNReal.ofReal δ < ENNReal.ofReal ‖M.D.fstar x - M.D.fhat n ω x‖} +
              P {ω | ENNReal.ofReal δ < ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i : Fin n,
                ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ 2)} := by
            filter_upwards [hev1, hev2, eventually_ge_atTop N, eventually_ge_atTop 1] with n h1 h2 h3 h4
            refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
              (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
            filter_upwards [hG] with ω hω hmem
            by_contra hnot
            change ω ∉ (_ : Set Ω) at hnot
            have hmem2 : ENNReal.ofReal η < uniformError M (uobj M ps μ x n ω) x := hmem
            simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt] at hnot
            exact absurd (hkey n h3 h4 h1 h2 ω hω hnot.1.1.1 hnot.1.1.2 hnot.1.2 hnot.2) (not_le.2 hmem2)
          have hlim := (((hA10 δ hδ0).add (hT13 δ hδ0)).add (hA11.1 δ hδ0)).add (hA11.2 δ hδ0)
          simp only [add_zero] at hlim
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
            (Eventually.of_forall fun n => zero_le) hmeas
        have hUle : ∀ n ω (t : ℝ), 0 ≤ t → ¬ (ENNReal.ofReal t < uniformError M (uobj M ps μ x n ω) x) →
            ∀ z ∈ M.Z, |uobj M ps μ x n ω z - g M x z| ≤ t := by
          intro n ω t ht hn z hz
          have h1 : error (uobj M ps μ x n ω z) (g M x z) ≤ ENNReal.ofReal t :=
            (le_iSup₂ (f := fun z (_ : z ∈ M.Z) => error (uobj M ps μ x n ω z) (g M x z)) z hz).trans
              (not_lt.1 hn)
          exact (ENNReal.ofReal_le_ofReal_iff ht).1 h1
        have hT : ∀ V : ℕ → Ω → ℝ≥0∞, (∀ η : ℝ, 0 < η → ∃ η' : ℝ, 0 < η' ∧ ∀ n ω,
            ENNReal.ofReal η < V n ω → ENNReal.ofReal η' < uniformError M (uobj M ps μ x n ω) x) →
            Vanishes P V := by
          intro V hV η hη
          obtain ⟨η', hη', hinc⟩ := hV η hη
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hU η' hη')
            (fun n => zero_le) (fun n => measure_mono (fun ω hω => hinc n ω hω))
        refine ⟨?_, ?_, ?_⟩
        · refine hT _ fun η hη => ⟨η, hη, fun n ω hlt => ?_⟩
          by_contra hnot
          have hb := hUle n ω η hη.le hnot
          have hbdd : BddBelow (uobj M ps μ x n ω '' M.Z) := ⟨vstar M x - η, by
            rintro _ ⟨z, hz, rfl⟩
            have h1 := (abs_le.1 (hb z hz)).1
            have h2 := hgv z hz
            linarith⟩
          have hup : uvalue M ps μ x n ω ≤ uobj M ps μ x n ω z0 := csInf_le hbdd ⟨z0, hz0Z, rfl⟩
          have hlo : vstar M x - η ≤ uvalue M ps μ x n ω := le_csInf (hZne.image _) (by
            rintro _ ⟨z, hz, rfl⟩
            have h1 := (abs_le.1 (hb z hz)).1
            have h2 := hgv z hz
            linarith)
          have h0 := (abs_le.1 (hb z0 hz0Z)).2
          have : error (uvalue M ps μ x n ω) (vstar M x) ≤ ENNReal.ofReal η :=
            ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, by linarith⟩)
          exact absurd hlt (not_lt.2 this)
        · refine hT _ fun η hη => ?_
          -- compactness: a near-optimal point is near the solution set
          have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ M.Z, g M x z < vstar M x + δ →
              (⨅ w ∈ solutions M x, edist z w) ≤ ENNReal.ofReal η := by
            set K := M.Z ∩ {z | ∀ w ∈ solutions M x, η ≤ dist z w} with hK
            have hnotK : ∀ z ∈ M.Z, z ∉ K → (⨅ w ∈ solutions M x, edist z w) ≤ ENNReal.ofReal η := by
              intro z hz hzK
              have : ¬ ∀ w ∈ solutions M x, η ≤ dist z w := fun h' => hzK ⟨hz, h'⟩
              push Not at this
              obtain ⟨w, hw, hdw⟩ := this
              refine (iInf₂_le w hw).trans ?_
              rw [edist_dist]
              exact ENNReal.ofReal_le_ofReal hdw.le
            by_cases hKne : K.Nonempty
            · have hKc : IsCompact K := by
                refine hZc.inter_right ?_
                simp only [Set.ofPred_forall]
                exact isClosed_biInter fun w _ => isClosed_le continuous_const
                  (continuous_id.dist continuous_const)
              obtain ⟨z1, hz1K, hz1min⟩ :=
                (hlsc.mono Set.inter_subset_left).exists_isMinOn hKne hKc
              have hz1 : ¬ (z1 ∈ solutions M x) := by
                intro hs
                have := hz1K.2 z1 hs
                rw [dist_self] at this
                linarith
              have hgt : vstar M x < g M x z1 := by
                have : ¬ ∀ u ∈ M.Z, g M x z1 ≤ g M x u := fun h' => hz1 ⟨hz1K.1, h'⟩
                push Not at this
                obtain ⟨u, hu, hlt⟩ := this
                linarith [hgv u hu]
              refine ⟨g M x z1 - vstar M x, by linarith, fun z hz hlt => hnotK z hz fun hzK => ?_⟩
              have := hz1min hzK
              simp only [Set.mem_ofPred_eq] at this
              linarith
            · exact ⟨1, one_pos, fun z hz _ => hnotK z hz fun hzK => hKne ⟨z, hzK⟩⟩
          obtain ⟨δ, hδ0, hδ⟩ := hδ
          refine ⟨δ / 3, by linarith, fun n ω hlt => ?_⟩
          by_contra hnot
          have hb := hUle n ω (δ / 3) (by linarith) hnot
          have : deviation (usolutions M ps μ x n ω) (solutions M x) ≤ ENNReal.ofReal η := by
            refine iSup₂_le fun z hz => hδ z hz.1 ?_
            have h1 := (abs_le.1 (hb z hz.1)).1
            have h2 := (abs_le.1 (hb z0 hz0Z)).2
            have h3 := hz.2 z0 hz0Z
            linarith
          exact absurd hlt (not_lt.2 this)
        · refine hT _ fun η hη => ⟨η / 2, by linarith, fun n ω hlt => ?_⟩
          by_contra hnot
          have hb := hUle n ω (η / 2) (by linarith) hnot
          have : (⨆ z ∈ usolutions M ps μ x n ω, error (g M x z) (vstar M x)) ≤ ENNReal.ofReal η := by
            refine iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩)
            · linarith [hgv z hz.1]
            · have h1 := (abs_le.1 (hb z hz.1)).1
              have h2 := (abs_le.1 (hb z0 hz0Z)).2
              have h3 := hz.2 z0 hz0Z
              linarith
          exact absurd hlt (not_lt.2 this)
