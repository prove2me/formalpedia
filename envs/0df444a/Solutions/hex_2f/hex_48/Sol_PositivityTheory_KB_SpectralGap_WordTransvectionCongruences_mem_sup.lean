-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.mem_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:33:38.873127+00:00
-- url     : https://prove2.me/submissions/34a96baa-936d-43ef-a1cd-906b5cc18607

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_ad.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensG
import Definitions.hex_18.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensM
import Definitions.hex_0b.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_IntegralTransvectionMemSlIntegersConjugateZero
import Theorems.hex_09.hex_58.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_exists_third
import Theorems.hex_c6.hex_f6.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_integral_transvection_mem_slIntegers_conjugate_zero
import Theorems.hex_d7.hex_91.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_mem_parahoricTimesPrincipalCongruence_iff
import Theorems.hex_47.hex_e8.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_comm_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap
open PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
theorem _root_.solution (π : 𝓞 L) (hπ : (π : L) ≠ 0) (hN : 3 ≤ N) (m : ℕ) :
    ∀ {i j : Fin N} (h : i ≠ j) (t : 𝓞 L),
      SpecialLinearGroup.transvection h ((t : L) / (π : L) ^ m) ∈ Kg L N π 0 ⊔ Kg L N π 1 := by
  obtain ⟨z, hz⟩ : ∃ z : Fin N, (z : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  induction m with
  | zero =>
    intro i j h t
    simpa using Subgroup.mem_sup_left (S := Kg L N π 0) (T := Kg L N π 1) (integral_transvection_mem_slIntegers_conjugate_zero π h t)
  | succ m ih =>
    have hK1 : ∀ {j : Fin N} (hzj : z ≠ j),
        SpecialLinearGroup.transvection hzj (((1 : 𝓞 L) : L) / π) ∈ Kg L N π 0 ⊔ Kg L N π 1 :=
      fun hzj => Subgroup.mem_sup_right (mem_parahoricTimesPrincipalCongruence_iff π hπ hzj hz 1)
    have hK0 : ∀ {i j : Fin N} (hij : i ≠ j),
        SpecialLinearGroup.transvection hij (((1 : 𝓞 L) : L)) ∈ Kg L N π 0 ⊔ Kg L N π 1 :=
      fun hij => Subgroup.mem_sup_left (integral_transvection_mem_slIntegers_conjugate_zero π hij 1)
    have c1 : ∀ {i j : Fin N} (h : i ≠ j) (t : 𝓞 L), i ≠ z → j ≠ z →
        SpecialLinearGroup.transvection h ((t : L) / (π : L) ^ (m + 1)) ∈ Kg L N π 0 ⊔ Kg L N π 1 := by
      intro i j h t hiz hjz
      have := comm_mem hiz (Ne.symm hjz) h (ih hiz t) (hK1 (Ne.symm hjz))
      convert this using 2
      push_cast
      field_simp
      ring
    have c0 : ∀ {j : Fin N} (h : z ≠ j) (t : 𝓞 L),
        SpecialLinearGroup.transvection h ((t : L) / (π : L) ^ (m + 1)) ∈ Kg L N π 0 ⊔ Kg L N π 1 := by
      intro j h t
      obtain ⟨k, hkz, hkj⟩ := exists_third hN z j
      have := comm_mem (Ne.symm hkz) hkj h (hK1 (Ne.symm hkz)) (ih hkj t)
      convert this using 2
      push_cast
      field_simp
      ring
    have c2 : ∀ {i : Fin N} (h : i ≠ z) (t : 𝓞 L),
        SpecialLinearGroup.transvection h ((t : L) / (π : L) ^ (m + 1)) ∈ Kg L N π 0 ⊔ Kg L N π 1 := by
      intro i h t
      obtain ⟨k, hki, hkz⟩ := exists_third hN i z
      have := comm_mem (Ne.symm hki) hkz h (c1 (Ne.symm hki) t h hkz) (hK0 hkz)
      convert this using 2
      push_cast
      ring
    intro i j h t
    by_cases hi : i = z
    · subst hi
      exact c0 h t
    · by_cases hj : j = z
      · subst hj
        exact c2 h t
      · exact c1 h t hi hj
end PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
