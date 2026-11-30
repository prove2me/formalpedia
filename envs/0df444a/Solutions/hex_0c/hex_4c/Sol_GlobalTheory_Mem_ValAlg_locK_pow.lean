-- Prove2me | solution 1 for GlobalTheory.Mem.ValAlg.locK_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:16:43.183882+00:00
-- url     : https://prove2.me/submissions/c3f70139-3114-4bfb-bcaf-258fde014bbc

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_b8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevelStatement
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_ba.Thm_GlobalTheory_T_heckeCharacter_unramified_ae_and_exists_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr Classical
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ValAlg
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.ValAlg
theorem _root_.solution (χ : HChar L) (w : HeightOneSpectrum (𝓞 L)) :
    ∃ N : ℕ, 0 < N ∧ ∀ (a : 𝓞 L) (ha : a ≠ 0), a ∉ w.asIdeal → χ.locK w (uOf a ha) ^ N = 1 := by
  obtain ⟨n, hn⟩ := (GlobalTheory.T.heckeCharacter_unramified_ae_and_exists_level L χ).2 w
  have : Finite (𝓞 L ⧸ w.asIdeal ^ n) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ w.ne_bot)
  refine ⟨Nat.card (𝓞 L ⧸ w.asIdeal ^ n)ˣ, Nat.card_pos, fun a ha hw => ?_⟩
  have hco : IsCoprime (Ideal.span {a}) (w.asIdeal ^ n) := by
    refine IsCoprime.pow_right ?_
    rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
    refine w.isMaximal.out.2 _ (lt_of_le_of_ne le_sup_left fun e => hw ?_)
    rw [e]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.1 hco
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  have hu : IsUnit (Ideal.Quotient.mk (w.asIdeal ^ n) a) := by
    refine IsUnit.of_mul_eq_one_right (Ideal.Quotient.mk _ b) ?_
    rw [← map_mul, ← (Ideal.Quotient.mk _).map_one, ← hxy, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hy, add_zero]
  obtain ⟨u, hu⟩ := hu
  have h1 : a ^ Nat.card (𝓞 L ⧸ w.asIdeal ^ n)ˣ - 1 ∈ w.asIdeal ^ n := by
    rw [← Ideal.Quotient.eq, map_pow, ← hu, ← Units.val_pow_eq_pow_val, pow_card_eq_one', map_one, Units.val_one]
  set N := Nat.card (𝓞 L ⧸ w.asIdeal ^ n)ˣ
  rw [← map_pow]
  have hval : ∀ z : 𝓞 L, Valued.v (algebraMap L (w.adicCompletion L) (algebraMap (𝓞 L) L z)) = w.intValuation z := by
    intro z
    rw [← HeightOneSpectrum.valuation_of_algebraMap (K := L)]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
  have hc : ((atFin w (uOf a ha ^ N) : (w.adicCompletion L)ˣ) : w.adicCompletion L) =
      algebraMap L (w.adicCompletion L) (algebraMap (𝓞 L) L (a ^ N)) := by
    rw [map_pow, map_pow, map_pow, Units.val_pow_eq_pow_val]
    rfl
  refine hn _ ?_ ?_
  · unfold IsUnitAt
    rw [hc, hval, map_pow, HeightOneSpectrum.intValuation_eq_one_iff.2 hw, one_pow]
  · rw [hc, ← (algebraMap L (w.adicCompletion L)).map_one, ← map_sub, ← (algebraMap (𝓞 L) L).map_one, ← map_sub, hval]
    exact (w.intValuation_le_pow_iff_mem _ _).2 h1
end GlobalTheory.Mem.ValAlg
