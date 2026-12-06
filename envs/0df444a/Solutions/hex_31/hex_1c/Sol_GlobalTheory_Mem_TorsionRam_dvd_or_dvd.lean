-- Prove2me | solution 1 for GlobalTheory.Mem.TorsionRam.dvd_or_dvd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:06:21.979581+00:00
-- url     : https://prove2.me/submissions/60c6a478-2cf5-4e06-a8be-13e00105b927

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
import Theorems.hex_80.hex_14.Thm_GlobalTheory_DifferentBound_not_dvd_of_inertia
import Theorems.hex_58.hex_34.Thm_GlobalTheory_Mem_TorsionRam_exists_dvd_different
import Theorems.hex_e1.hex_5b.Thm_GlobalTheory_Mem_TorsionRam_exists_point
import Theorems.hex_c2.hex_4f.Thm_GlobalTheory_Mem_TorsionRam_inertia_fixes
import Theorems.hex_c6.hex_6d.Thm_GlobalTheory_Mem_TorsionRam_isGalois
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
variable {F H M : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Field M] [NumberField M]
  [Algebra F H] [Algebra H M] [Algebra F M] [IsScalarTower F H M] [Algebra F ℂ] [Algebra H ℂ] [Algebra M ℂ]
  [IsScalarTower F M ℂ] [IsScalarTower H M ℂ] [IsScalarTower F H ℂ] (A : WeierstrassCurve F)
  (hsub : ∀ z ∈ torsionCoords (A.baseChange ℂ) 12, ∃ x : M, algebraMap M ℂ x = z)
  (hgen : ∀ T : Subfield M, (∀ a : H, algebraMap H M a ∈ T) →
    (∀ z : M, algebraMap M ℂ z ∈ torsionCoords (A.baseChange ℂ) 12 → z ∈ T) → ∀ z, z ∈ T)
include hsub
include hgen
theorem solution (d : ℕ) (hA : HasGoodReductionOutside d A) (p : ℕ) (hp : p.Prime)
    (h : p ∣ (discr M).natAbs) : p ∣ 6 * d ∨ p ∣ (discr H).natAbs := by
  by_contra hc
  rw [not_or] at hc
  have := isGalois A hsub hgen
  obtain ⟨w, hpw, hw⟩ := exists_dvd_different hp h hc.2
  have hn : ∀ n : ℕ, n ∣ 6 * d → (n : 𝓞 M) ∉ w.asIdeal := by
    intro n hn hnw
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2
      ((Nat.Prime.coprime_iff_not_dvd hp).2 fun e => hc.1 (e.trans hn))
    have h4 := congrArg (Int.cast : ℤ → 𝓞 M) hab
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_one] at h4
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (h4 ▸ add_mem (Ideal.mul_mem_left _ _ hpw) (Ideal.mul_mem_left _ _ hnw)))
  have := w.isPrime
  let v : HeightOneSpectrum (𝓞 F) :=
    ⟨w.asIdeal.under (𝓞 F), inferInstance, mt Ideal.eq_bot_of_comap_eq_bot w.ne_bot⟩
  obtain ⟨C, hC⟩ := hA v fun e => hn d (Dvd.intro_left _ rfl) (by simpa using Ideal.mem_comap.1 e)
  refine GlobalTheory.DifferentBound.not_dvd_of_inertia H M w.asIdeal w.ne_bot (fun σ hσ => ?_) hw
  ext z
  refine hgen (RingHom.eqLocusField (σ : M →+* M) (RingHom.id M)) σ.commutes (fun z hz => ?_) z
  obtain ⟨x, y, h, h12, hz⟩ := exists_point A hsub hz
  have := inertia_fixes A w v rfl (hn 2 ⟨3 * d, by ring⟩) (hn 3 ⟨2 * d, by ring⟩) C hC σ hσ h h12
  rcases hz with rfl | rfl
  · exact this.1
  · exact this.2
