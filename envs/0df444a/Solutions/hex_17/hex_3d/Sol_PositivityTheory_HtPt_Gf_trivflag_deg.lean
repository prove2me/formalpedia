-- Prove2me | solution 1 for PositivityTheory.HtPt.Gf.trivflag_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:15:13.110137+00:00
-- url     : https://prove2.me/submissions/930b5b4b-c275-45ed-8dc0-521c05a75140

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_7b.hex_f1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsMinorNeZero
import Definitions.hex_af.hex_8d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfCurve
import Definitions.hex_e8.hex_9d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsVanishingIdeal
import Theorems.hex_8c.hex_f4.Thm_PositivityTheory_HtPt_Gf_det_mem
import Theorems.hex_e2.hex_02.Thm_PositivityTheory_HtPt_Gf_det_add_smul
import Theorems.hex_0f.hex_72.Thm_PositivityTheory_HtPt_Gf_exists_vanishing_ideal
import Theorems.hex_d8.hex_22.Thm_PositivityTheory_HtPt_Gf_sum_filter_lt
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_fb.hex_33.Thm_PositivityTheory_HtPt_Gf_chartMon_ne_zero
import Theorems.hex_6d.hex_c0.Thm_PositivityTheory_HtPt_Gf_chartMon_neg
import Theorems.hex_89.hex_1d.Thm_PositivityTheory_HtPt_Gf_chartMon_sum
import Theorems.hex_48.hex_d7.Thm_PositivityTheory_HtPt_Gf_curve_sec_nef
import Theorems.hex_43.hex_0e.Thm_PositivityTheory_HtPt_Gf_exists_pow_mul_trans_mem
import Theorems.hex_16.hex_d7.Thm_PositivityTheory_HtPt_Gf_geoNum_one_linear
import Theorems.hex_8f.hex_e5.Thm_PositivityTheory_HtPt_Gf_lead_minor
import Theorems.hex_5c.hex_9d.Thm_PositivityTheory_HtPt_Gf_minor_mul_upper
import Theorems.hex_ce.hex_45.Thm_PositivityTheory_HtPt_Gf_mseg_ne_zero
import Theorems.hex_83.hex_cd.Thm_PositivityTheory_HtPt_Gf_natCast_mem_of_charOf
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gf
namespace PositivityTheory.HtPt.Gf
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (p : ℕ) [Fact p.Prime] (o : Type) [CommRing o] [Algebra o Ω] (ho : ∀ x : Ω, x ∈ (algebraMap o Ω).range ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x = (a : Ω) / (b : Ω)) (W : Ideal (MRing J)) (N : ℕ) (b : Fin N → K → ℤ), IsMultiProjPrime W → mCoordIdeal y ≤ W → charOf W = p → ringKrullDim (MRing J ⧸ W) = ((1 + Fintype.card K : ℕ) : WithBot ℕ∞) → Num.TrivFlagMod o (p : o) y N b → (∀ i : ℕ, i ≤ N → ∑ l ∈ Finset.univ.filter (fun l : Fin N => (l : ℕ) < i), geoNum 1 W (fun _ => b l) ≤ 0) ∧ ∑ l, geoNum 1 W (fun _ => b l) = 0 := by
  intro Ω _ _ K _ J _ y p _ o _ _ ho W N b hW hle hch hdim ⟨g, h1, h2⟩
  have hpW := natCast_mem_of_charOf hch
  choose s₀ hs₀ using hW.2.2
  have hs0 := mseg_ne_zero hle hs₀
  obtain ⟨I, hI, hpI, hrep⟩ := exists_vanishing_ideal ho hW.1 hle hpW hs₀
  obtain ⟨c, hc⟩ := geoNum_one_linear W
  simp only [map_natCast] at h1 h2
  have hg : ∀ s, mseg y s ≠ 0 → ∀ i j, g s i j ∈ chartRing o (mseg y) s := fun s hs => (h1 s hs).1
  choose! h hh ρ hρ hdet using fun s hs => (h1 s hs).2
  have hsum : ∀ {ι : Type} [Fintype ι] (β : ι → K → ℤ),
      geoNum 1 W (fun _ => ∑ l, β l) = ∑ l, geoNum 1 W (fun _ => β l) := by
    intro ι _ β
    simp only [hc, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hneg : ∀ a : K → ℤ, geoNum 1 W (fun _ => -a) = -geoNum 1 W (fun _ => a) := by
    intro a
    simp [hc]

  have hmin : ∀ (i : ℕ) (hi : i ≤ N) (J₀ : Fin i → Fin N) s t, mseg y s ≠ 0 → mseg y t ≠ 0 →
      ∃ (m : ℕ) (z : Ω), z ∈ chartRing o (mseg y) t ∧
        (mseg y s / mseg y t) ^ m * (((g s).submatrix J₀ (Fin.castLE hi)).det -
          ((g t).submatrix J₀ (Fin.castLE hi)).det * (chartMon y s (∑ l, b (Fin.castLE hi l)) /
            chartMon y t (∑ l, b (Fin.castLE hi l)))) = p * z := by
    intro i hi J₀ s t hs ht
    obtain ⟨m, U, Z, hU, hZ, hU0, hUd, -, e⟩ := h2 s t hs ht
    obtain ⟨z, hz, ez⟩ := det_add_smul (chartRing o (mseg y) t)
      (M := (g t * U).submatrix J₀ (Fin.castLE hi)) (Z := Z.submatrix J₀ (Fin.castLE hi)) (c := p)
      (fun a a' => by
        rw [Matrix.submatrix_apply, Matrix.mul_apply]
        exact sum_mem fun l _ => mul_mem (hg t ht _ _) (hU _ _))
      (fun a a' => hZ _ _) (natCast_mem _ _)
    refine ⟨m * i, z, hz, ?_⟩
    have e1 : (g t * U).submatrix J₀ (Fin.castLE hi) + (p : Ω) • Z.submatrix J₀ (Fin.castLE hi) =
        (mseg y s / mseg y t) ^ m • (g s).submatrix J₀ (Fin.castLE hi) :=
      (congrArg (fun M : Matrix (Fin N) (Fin N) Ω => M.submatrix J₀ (Fin.castLE hi)) e).symm
    rw [e1, Matrix.det_smul, minor_mul_upper hi _ _ _ hU0] at ez
    simp only [hUd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_div_distrib, ← pow_mul] at ez
    rw [chartMon_sum hs, chartMon_sum ht]
    linear_combination ez

  let G : Matrix (Fin N) (Fin N) (chartRing o (mseg y) s₀) := fun i j => ⟨g s₀ i j, hg s₀ hs0 i j⟩
  have hG : ∀ {i : ℕ} (u v : Fin i → Fin N), (((G.submatrix u v).det : chartRing o (mseg y) s₀) : Ω) =
      ((g s₀).submatrix u v).det := fun u v => (chartRing o (mseg y) s₀).val.map_det _
  have hone : Ideal.Quotient.mk I G.det * Ideal.Quotient.mk I ⟨h s₀, hh s₀ hs0⟩ = 1 := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    have : G.det * ⟨h s₀, hh s₀ hs0⟩ - 1 = p * ⟨ρ s₀, hρ s₀ hs0⟩ := by
      apply Subtype.ext
      have := hG id id
      simp only [Matrix.submatrix_id_id] at this
      simp [this, hdet s₀ hs0]
    rw [this]
    exact I.mul_mem_right _ hpI
  have hnt : Nontrivial (chartRing o (mseg y) s₀ ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have hstep : ∀ (i : ℕ) (hi : i ≤ N), ∑ l : Fin i, geoNum 1 W (fun _ => b (Fin.castLE hi l)) ≤ 0 := by
    intro i hi
    obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : Fin i → Fin N, (G.submatrix J₀ (Fin.castLE hi)).det ∉ I := by
      by_contra hall
      push Not at hall
      have := (lead_minor _ N i hi).2 ((Ideal.Quotient.mk I).mapMatrix G)
        (by rw [← RingHom.map_det]; exact IsUnit.of_mul_eq_one _ hone)
      refine bot_ne_top (α := Ideal (chartRing o (mseg y) s₀ ⧸ I)) (le_antisymm bot_le (this ▸ ?_))
      rw [Ideal.span_le]
      rintro _ ⟨J₀, rfl⟩
      have e : ((Ideal.Quotient.mk I).mapMatrix G).submatrix J₀ (Fin.castLE hi) =
        (Ideal.Quotient.mk I).mapMatrix (G.submatrix J₀ (Fin.castLE hi)) := rfl
      simp only [e, ← RingHom.map_det, SetLike.mem_coe, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      exact hall J₀
    obtain ⟨n, d, f, e1, e2, e3, e4⟩ := hrep _ hJ₀
    rw [hG] at e4
    have key := curve_sec_nef Ω K J y p o ho W (-∑ l, b (Fin.castLE hi l))
      (fun s => ((g s).submatrix J₀ (Fin.castLE hi)).det) hW hle hch hdim
      (fun s hs => det_mem _ fun a a' => hg s hs _ _) (fun s t hs ht => ?_) ⟨s₀, n, d, f, hs₀, e1, e2, e3, e4⟩
    · rw [hneg, hsum] at key
      linarith
    · obtain ⟨m, z, hz, e⟩ := hmin i hi J₀ s t hs ht
      obtain ⟨n', hn'⟩ := exists_pow_mul_trans_mem (o := o) hs ht (-∑ l, b (Fin.castLE hi l))
      refine ⟨n' + m, _, mul_mem hn' hz, ?_⟩
      have a1 := chartMon_ne_zero hs (∑ l, b (Fin.castLE hi l))
      have a2 := chartMon_ne_zero ht (∑ l, b (Fin.castLE hi l))
      rw [chartMon_neg, chartMon_neg, mul_left_comm, ← e]
      field_simp
      ring
  refine ⟨fun i hi => by rw [sum_filter_lt hi]; exact hstep i hi, le_antisymm (hstep N le_rfl) ?_⟩
  have hhI : (⟨h s₀, hh s₀ hs0⟩ : chartRing o (mseg y) s₀) ∉ I := fun hm => by
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hm, mul_zero] at hone
    exact zero_ne_one hone
  obtain ⟨n, d, f, e1, e2, e3, e4⟩ := hrep _ hhI
  rw [← hsum]
  refine curve_sec_nef Ω K J y p o ho W (∑ l, b l) h hW hle hch hdim hh (fun s t hs ht => ?_)
    ⟨s₀, n, d, f, hs₀, e1, e2, e3, e4⟩
  obtain ⟨m, z, hz, e⟩ := hmin N le_rfl id s t hs ht
  change (mseg y s / mseg y t) ^ m * ((g s).det - (g t).det * (chartMon y s (∑ l, b l) /
    chartMon y t (∑ l, b l))) = p * z at e
  obtain ⟨n₁, hn₁⟩ := exists_pow_mul_trans_mem (o := o) hs ht (∑ l, b l)
  obtain ⟨n₂, hn₂⟩ := exists_pow_mul_mem_chartRing (mseg y) s t hs (hh s hs)
  obtain ⟨n₃, hn₃⟩ := exists_pow_mul_mem_chartRing (mseg y) s t hs (hρ s hs)
  have hf := div_mem_chartRing (o := o) (mseg y) t s
  have d1 := hdet s hs
  have d2 := hdet t ht
  rw [mul_div_assoc]
  generalize chartMon y s (∑ l, b l) / chartMon y t (∑ l, b l) = γ at *
  generalize mseg y s / mseg y t = φ at *
  refine ⟨m + n₁ + n₂ + n₃, φ ^ (m + n₁ + n₂) * (φ ^ n₃ * ρ s) * h t - φ ^ (m + n₃) * (φ ^ n₁ * γ) * (φ ^ n₂ * h s) * ρ t -
    φ ^ (n₁ + n₃) * z * (φ ^ n₂ * h s) * h t, sub_mem (sub_mem (mul_mem (mul_mem (pow_mem hf _) hn₃) (hh t ht))
      (mul_mem (mul_mem (mul_mem (pow_mem hf _) hn₁) hn₂) (hρ t ht)))
      (mul_mem (mul_mem (mul_mem (pow_mem hf _) hz) hn₂) (hh t ht)), ?_⟩
  linear_combination (-φ ^ (n₁ + n₂ + n₃) * h s * h t) * e + φ ^ (m + n₁ + n₂ + n₃) * h t * d1 -
    φ ^ (m + n₁ + n₂ + n₃) * γ * h s * d2
end PositivityTheory.HtPt.Gf
