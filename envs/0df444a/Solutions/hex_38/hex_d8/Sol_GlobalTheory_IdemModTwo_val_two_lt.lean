-- Prove2me | solution 1 for GlobalTheory.IdemModTwo.val_two_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:55:07.571383+00:00
-- url     : https://prove2.me/submissions/b669f5e7-7abb-4724-ab30-2025af4293c0

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Theorems.hex_ac.hex_fd.Thm_GlobalTheory_IdemModTwo_val_dichotomy
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
namespace GlobalTheory.IdemModTwo
theorem _root_.solution (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (hv : (2 : 𝓞 F) ∈ v.asIdeal) (t : F) (ht : IsIntegral ℤ t) (a : Fv F v)
    (ha : a - a * a = evalV F v (algebraMap F (Af F) (2 * t))) :
    ∃ g : v.adicCompletionIntegers F, a = 2 * (g : Fv F v) ∨ 1 - a = 2 * (g : Fv F v) := by
  rw [AlgHom.commutes, RingHom.map_mul, map_ofNat] at ha
  have hv2 : Valued.v (2 : Fv F v) < 1 := by
    rw [← map_ofNat (algebraMap F (Fv F v)) 2]
    have h2 : Valued.v (algebraMap F (Fv F v) (2 : F)) = v.valuation F (2 : F) :=
      v.valuedAdicCompletion_eq_valuation' _
    rw [h2, ← map_ofNat (algebraMap (𝓞 F) F) 2]
    exact (v.valuation_lt_one_iff_mem _).2 hv
  have hvt : Valued.v (algebraMap F (Fv F v) t) ≤ 1 := by
    have h2 : Valued.v (algebraMap F (Fv F v) t) = v.valuation F t :=
      v.valuedAdicCompletion_eq_valuation' _
    rw [h2]
    exact v.valuation_le_one (K := F) (⟨t, ht⟩ : 𝓞 F)
  have h20 : (2 : Fv F v) ≠ 0 := by
    rw [← map_ofNat (algebraMap F (Fv F v)) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  obtain ⟨g, hg, hga⟩ := val_dichotomy Valued.v hv2 h20 a _ hvt ha
  exact ⟨⟨g, hg⟩, hga⟩
end GlobalTheory.IdemModTwo
