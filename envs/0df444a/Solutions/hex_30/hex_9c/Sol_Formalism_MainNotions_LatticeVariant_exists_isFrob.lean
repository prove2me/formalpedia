-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.exists_isFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:12:46.124244+00:00
-- url     : https://prove2.me/submissions/c1495cea-6604-482f-a4ea-7a96781d9174

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_7d.hex_55.Thm_Formalism_MainNotions_LatticeVariant_val_le_one_of_isIntegral
import Theorems.hex_5f.hex_96.Thm_Formalism_MainNotions_LatticeVariant_exists_frob_generic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open NumberField IsDedekindDomain
namespace Formalism.MainNotions.LatticeVariant
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 F)) (h : Formalism.ConjugateSelfDual.IsPlaceOver A v) :
    ∃ σ : Formalism.ConjugateSelfDual.G F Ω, Formalism.ConjugateSelfDual.IsFrob A (Formalism.ConjugateSelfDual.normV v) σ := by
  have : Algebra.IsAlgebraic F Ω := IsAlgClosure.isAlgebraic
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : IsGalois F Ω := ⟨⟩
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have hR : ∀ r : 𝓞 F, A.valuation (algebraMap (𝓞 F) Ω r) ≤ 1 := by
    intro r
    have h1 : IsIntegral ℤ (algebraMap (𝓞 F) Ω r) := (RingOfIntegers.isIntegral r).map
      ((IsScalarTower.toAlgHom ℤ (𝓞 F) Ω))
    refine val_le_one_of_isIntegral A (R := ℤ) (fun n => ?_) h1
    rw [A.valuation_le_one_iff]
    rw [eq_intCast]
    exact intCast_mem A n
  exact exists_frob_generic (R := 𝓞 F) (F := F) A v.asIdeal hR h
end Formalism.MainNotions.LatticeVariant
