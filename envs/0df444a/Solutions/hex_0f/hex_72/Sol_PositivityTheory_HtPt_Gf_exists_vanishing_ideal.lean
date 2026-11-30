-- Prove2me | solution 1 for PositivityTheory.HtPt.Gf.exists_vanishing_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:42:04.56462+00:00
-- url     : https://prove2.me/submissions/4dc85c2b-fe8e-4078-afce-c324ed553c1a

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_7b.hex_f1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsMinorNeZero
import Definitions.hex_af.hex_8d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfCurve
import Definitions.hex_e8.hex_9d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsVanishingIdeal
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_1d.hex_94.Thm_PositivityTheory_HtPt_Gf_aeval_mon_const
import Theorems.hex_b4.hex_e6.Thm_PositivityTheory_HtPt_Gf_exists_rep
import Theorems.hex_80.hex_f0.Thm_PositivityTheory_HtPt_Gf_hom_add
import Theorems.hex_4b.hex_1b.Thm_PositivityTheory_HtPt_Gf_hom_mon
import Theorems.hex_e5.hex_d0.Thm_PositivityTheory_HtPt_Gf_hom_mul
import Theorems.hex_f1.hex_b6.Thm_PositivityTheory_HtPt_Gf_hom_nat_mul
import Theorems.hex_18.hex_8a.Thm_PositivityTheory_HtPt_Gf_hom_sub
import Theorems.hex_0c.hex_81.Thm_PositivityTheory_HtPt_Gf_hom_zero
import Theorems.hex_f8.hex_76.Thm_PositivityTheory_HtPt_Gf_mem_mCoordIdeal
import Theorems.hex_04.hex_a8.Thm_PositivityTheory_HtPt_Gf_mon_not_mem
import Theorems.hex_ce.hex_45.Thm_PositivityTheory_HtPt_Gf_mseg_ne_zero
import Theorems.hex_91.hex_81.Thm_PositivityTheory_HtPt_Gf_natCast_not_mem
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
variable {Ω : Type} [Field Ω] [CharZero Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  {y : (Σ k, J k) → Ω} {p : ℕ} [hp : Fact p.Prime] {o : Type} [CommRing o] [Algebra o Ω]
namespace PositivityTheory.HtPt.Gf
theorem _root_.solution
    (ho : ∀ x : Ω, x ∈ (algebraMap o Ω).range ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x = (a : Ω) / (b : Ω))
    {W : Ideal (MRing J)} (hP : W.IsPrime) (hle : mCoordIdeal y ≤ W) (hpW : (p : MRing J) ∈ W) {s : ∀ k, J k}
    (hs : ∀ k, (X ⟨k, s k⟩ : MRing J) ∉ W) :
    ∃ I : Ideal (chartRing o (mseg y) s), I ≠ ⊤ ∧ (p : chartRing o (mseg y) s) ∈ I ∧ ∀ x, x ∉ I →
      ∃ (n d : ℕ) (g : MRing J), ¬ p ∣ n ∧ IsMultiHomog g (fun _ => d) ∧ g ∉ W ∧
        n * (x : Ω) * mseg y s ^ d = aeval y g := by
  have hs0 := mseg_ne_zero hle hs
  let I : Ideal (chartRing o (mseg y) s) :=
    { carrier := {x | ∃ (n d : ℕ) (g : MRing J), ¬ p ∣ n ∧ IsMultiHomog g (fun _ => d) ∧ g ∈ W ∧
        n * (x : Ω) * mseg y s ^ d = aeval y g}
      zero_mem' := ⟨1, 0, 0, hp.out.not_dvd_one, hom_zero _, zero_mem _, by simp⟩
      add_mem' := by
        rintro u v ⟨n, d, g, h1, h2, h3, h4⟩ ⟨n', d', g', h1', h2', h3', h4'⟩
        refine ⟨n * n', d + d', n' * (g * mon s fun _ => d') + n * (mon s (fun _ => d) * g'),
          fun h => (hp.out.dvd_mul.1 h).elim h1 h1',
          hom_add (hom_nat_mul _ (hom_mul h2 (hom_mon _ _))) (hom_nat_mul _ (hom_mul (hom_mon _ _) h2')),
          add_mem (W.mul_mem_left _ (W.mul_mem_right _ h3)) (W.mul_mem_left _ (W.mul_mem_left _ h3')), ?_⟩
        simp only [map_add, map_mul, map_natCast, aeval_mon_const, ← h4, ← h4']
        push_cast; ring
      smul_mem' := by
        rintro u v ⟨n', d', g', h1', h2', h3', h4'⟩
        obtain ⟨n, d, g, h1, h2, h4⟩ := exists_rep ho hs0 u.2
        refine ⟨n * n', d + d', g * g', fun h => (hp.out.dvd_mul.1 h).elim h1 h1', hom_mul h2 h2',
          W.mul_mem_left _ h3', ?_⟩
        simp only [map_mul, ← h4, ← h4', smul_eq_mul]
        push_cast; ring }
  refine ⟨I, fun h => ?_, ⟨1, 0, p * mon s fun _ => 0, hp.out.not_dvd_one, hom_nat_mul _ (hom_mon _ _),
    W.mul_mem_right _ hpW, by simp [aeval_mon_const]⟩, fun x hx => ?_⟩
  · obtain ⟨n, d, g, h1, h2, h3, h4⟩ := (Ideal.eq_top_iff_one I).1 h
    have h5 : (n : MRing J) * mon s (fun _ => d) - g ∈ W := hle (mem_mCoordIdeal
      (hom_sub (hom_nat_mul _ (hom_mon _ _)) h2) (by simp [aeval_mon_const, ← h4]))
    have h6 : (n : MRing J) * mon s (fun _ => d) ∈ W := by simpa using add_mem h5 h3
    exact (hP.mem_or_mem h6).elim (natCast_not_mem hP.ne_top hpW h1) (mon_not_mem hP hs _)
  · obtain ⟨n, d, g, h1, h2, h4⟩ := exists_rep ho hs0 x.2
    exact ⟨n, d, g, h1, h2, fun h3 => hx ⟨n, d, g, h1, h2, h3, h4⟩, h4⟩
end PositivityTheory.HtPt.Gf
