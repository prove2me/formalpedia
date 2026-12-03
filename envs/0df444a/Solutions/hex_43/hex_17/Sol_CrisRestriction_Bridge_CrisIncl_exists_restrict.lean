-- Prove2me | solution 1 for CrisRestriction.Bridge.CrisIncl.exists_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:35.744724+00:00
-- url     : https://prove2.me/submissions/c7aeb5e6-0b90-4f74-9445-84670d521bbb

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Theorems.hex_8c.hex_c5.Thm_CrisRestriction_Bridge_CrisIncl_CrisRestrictionLemmas_exists_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrisRestriction
namespace CrisRestriction
namespace Bridge.CrisIncl
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (ι : (Reformulated.AutPerF.Bcris l ↥(PadicComplexInt l)) →+* (Reformulated.AutPerF.BdR l ↥(PadicComplexInt l))) (h : IsCrisDR l ι), ∃ j : (Reformulated.AutPerF.Acris l ↥(PadicComplexInt l)) →+* (Reformulated.AutPerF.BdRPlus l ↥(PadicComplexInt l)), (∀ x : (Reformulated.AutPerF.Acris l ↥(PadicComplexInt l)), ι (algebraMap ((Reformulated.AutPerF.Acris l ↥(PadicComplexInt l))) ((Reformulated.AutPerF.Bcris l ↥(PadicComplexInt l))) x) = algebraMap ((Reformulated.AutPerF.BdRPlus l ↥(PadicComplexInt l))) ((Reformulated.AutPerF.BdR l ↥(PadicComplexInt l))) (j x)) ∧ (∀ s : ↥(Reformulated.AutPerF.acrisZero l ↥(PadicComplexInt l)), j (algebraMap (↥(Reformulated.AutPerF.acrisZero l ↥(PadicComplexInt l))) ((Reformulated.AutPerF.Acris l ↥(PadicComplexInt l))) s) = algebraMap ((Reformulated.AutPerF.AinfInv l ↥(PadicComplexInt l))) ((Reformulated.AutPerF.BdRPlus l ↥(PadicComplexInt l))) (s : (Reformulated.AutPerF.AinfInv l ↥(PadicComplexInt l)))) ∧ ∀ n : ℕ, ∃ N : ℕ, ∀ x : (Reformulated.AutPerF.Acris l ↥(PadicComplexInt l)), ∃ a : (Reformulated.AutPerF.Ainf l ↥(PadicComplexInt l)), Reformulated.AutPerF.BdRPlus.eval l ↥(PadicComplexInt l) n (((l : ℕ) : (Reformulated.AutPerF.BdRPlus l ↥(PadicComplexInt l))) ^ N * j x) = Ideal.Quotient.mk _ (algebraMap ((Reformulated.AutPerF.Ainf l ↥(PadicComplexInt l))) ((Reformulated.AutPerF.AinfInv l ↥(PadicComplexInt l))) a) := by
  intro l _ ι h
  have hg : Function.Injective (algebraMap (Reformulated.AutPerF.BdRPlus l ↥(PadicComplexInt l))
      (Reformulated.AutPerF.BdR l ↥(PadicComplexInt l))) := IsFractionRing.injective _ _
  obtain ⟨j, hj⟩ := Bridge.CrisIncl.CrisRestrictionLemmas.exists_factor
    (ι.comp (algebraMap (Reformulated.AutPerF.Acris l ↥(PadicComplexInt l))
      (Reformulated.AutPerF.Bcris l ↥(PadicComplexInt l)))) _ hg (fun x => by
      obtain ⟨N, hN⟩ := h.bdd 0
      obtain ⟨y, a, hy, -⟩ := hN x
      exact ⟨y, hy⟩)
  refine ⟨j, hj, fun s => hg ((hj _).symm.trans (h.on0 s)), fun n => ?_⟩
  obtain ⟨N, hN⟩ := h.bdd n
  refine ⟨N, fun x => ?_⟩
  obtain ⟨y, a, hy, ha⟩ := hN x
  have e : j x = y := hg ((hj x).symm.trans hy)
  exact ⟨a, e ▸ ha⟩
end Bridge.CrisIncl
end CrisRestriction
