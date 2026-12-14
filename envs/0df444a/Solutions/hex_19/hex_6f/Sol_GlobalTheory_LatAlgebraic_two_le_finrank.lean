-- Prove2me | solution 1 for GlobalTheory.LatAlgebraic.two_le_finrank
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:01:36.597276+00:00
-- url     : https://prove2.me/submissions/cd9d6f35-fdf3-4efc-a14c-d51bb9ab5104

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodConstantEqOfCardCmType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatAlgebraic

theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E] (h : UnramFin E) :
    2 ≤ Module.finrank ℚ (maximalRealSubfield E) := by
  by_contra hlt
  have hEF : Module.finrank (maximalRealSubfield E) E = 2 :=
    Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E
  have htower : Module.finrank ℚ (maximalRealSubfield E) * Module.finrank (maximalRealSubfield E) E
      = Module.finrank ℚ E := Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E
  have hFpos : 0 < Module.finrank ℚ (maximalRealSubfield E) := Module.finrank_pos
  have hF1 : Module.finrank ℚ (maximalRealSubfield E) = 1 := by omega
  have hE2 : Module.finrank ℚ E = 2 := by rw [← htower, hF1, hEF]
  have hgt : 2 < |NumberField.discr E| := NumberField.abs_discr_gt_two (K := E) (by omega)
  have hdisc := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    (maximalRealSubfield E) (𝓞 (maximalRealSubfield E)) E (𝓞 E)
  have hu : differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤ := h
  rw [hu, Ideal.absNorm_top, _root_.one_mul] at hdisc
  have hbot : (⊥ : Subalgebra ℚ (maximalRealSubfield E)) = ⊤ :=
    Subalgebra.bot_eq_top_of_finrank_eq_one hF1
  have hsurj : Function.Surjective (Algebra.ofId ℚ (maximalRealSubfield E)) := by
    intro x
    have hx : x ∈ (⊥ : Subalgebra ℚ (maximalRealSubfield E)) := hbot ▸ Algebra.mem_top
    obtain ⟨q, hq⟩ := Algebra.mem_bot.mp hx
    exact ⟨q, hq⟩
  let e : ℚ ≃ₐ[ℚ] (maximalRealSubfield E) :=
    AlgEquiv.ofBijective (Algebra.ofId ℚ (maximalRealSubfield E))
      ⟨(algebraMap ℚ (maximalRealSubfield E)).injective, hsurj⟩
  have hdF : NumberField.discr ℚ = NumberField.discr (maximalRealSubfield E) :=
    NumberField.discr_eq_discr_of_algEquiv (K := ℚ) e
  rw [← hdF, NumberField.discr_rat] at hdisc
  simp only [Int.natAbs_one, _root_.one_pow] at hdisc
  have habs : |NumberField.discr E| = 1 := by
    rw [Int.abs_eq_natAbs, hdisc]
    rfl
  rw [habs] at hgt
  omega
