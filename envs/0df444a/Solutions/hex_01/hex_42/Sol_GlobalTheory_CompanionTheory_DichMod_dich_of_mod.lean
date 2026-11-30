-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DichMod.dich_of_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:37:14.481789+00:00
-- url     : https://prove2.me/submissions/9b5a17ba-158a-4baa-abee-d44a157d37ff

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_a8.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DivisibilityChainPowerFactorization
import Definitions.hex_79.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DichotomyOfComparableModSquare
import Theorems.hex_06.hex_fe.Thm_GlobalTheory_CompanionTheory_DichMod_dvd_or_dvd
import Theorems.hex_b7.hex_1c.Thm_GlobalTheory_CompanionTheory_DichMod_comparable
import Theorems.hex_83.hex_2f.Thm_GlobalTheory_CompanionTheory_DichMod_dvd_of_high
import Theorems.hex_bb.hex_7b.Thm_GlobalTheory_CompanionTheory_DichMod_dvd_of_lt
import Theorems.hex_15.hex_33.Thm_GlobalTheory_CompanionTheory_NormalForm_normal_form_of_dichotomy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DichMod
variable {S : Type} [CommRing S]
namespace GlobalTheory.CompanionTheory.DichMod
theorem _root_.solution : ∀ {S : Type} [CommRing S] (ϖ : S), ϖ ∈ (⊥ : Ideal S).jacobson →
    (∀ f g : S, f ∈ Ideal.span {g, ϖ ^ 2} ∨ g ∈ Ideal.span {f, ϖ ^ 2}) → Dich ϖ := by
  intro S _ ϖ hJ hc f g hN
  obtain ⟨N, hN⟩ := hN
  obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.mp hN
  have hd := dvd_or_dvd hJ hc
  rcases GlobalTheory.CompanionTheory.NormalForm.normal_form_of_dichotomy ϖ hd f (N + 1) with hf | ⟨i, f', hf, hf'⟩
  · exact Or.inl (dvd_of_high hJ e hf)
  rcases GlobalTheory.CompanionTheory.NormalForm.normal_form_of_dichotomy ϖ hd g (N + 1) with hg | ⟨j, g', hg, hg'⟩
  · exact Or.inr (dvd_of_high hJ (by rw [add_comm]; exact e) hg)
  rcases lt_trichotomy i j with hij | hij | hij
  · exact Or.inr (dvd_of_lt hf hg hf' hij)
  · subst hij
    rw [hf, hg]
    rcases comparable hc hf' hg' with h | h
    · exact Or.inl (mul_dvd_mul_left _ h)
    · exact Or.inr (mul_dvd_mul_left _ h)
  · exact Or.inl (dvd_of_lt hg hf hg' hij)
end GlobalTheory.CompanionTheory.DichMod
