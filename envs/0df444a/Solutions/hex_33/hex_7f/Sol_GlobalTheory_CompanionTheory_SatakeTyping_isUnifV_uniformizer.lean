-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeTyping.isUnifV_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:31.9269+00:00
-- url     : https://prove2.me/submissions/7d31004f-ca82-44ec-99c7-9df96c24473d

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_2c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinusculeSetEqDoubleCoset
import Theorems.hex_32.hex_87.Thm_GlobalTheory_CompanionTheory_SatakeTyping_val_eq_of_mul
import Theorems.hex_b9.hex_b7.Thm_GlobalTheory_CompanionTheory_SatakeTyping_integer_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_25.hex_90.Thm_GlobalTheory_LFun_exists_isUnifV
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LFun GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
  GroundTheory.Automorphic.GLnLocal PositivityTheory.JacquetShalikaLocal Matrix
open ValuativeRel (valuation)
open scoped ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeTyping
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
namespace GlobalTheory.CompanionTheory.SatakeTyping
theorem _root_.solution :
    Formalism.UG.IsUnifV E w (uniformizer (w.adicCompletion E) : w.adicCompletion E) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUnifV w
  have hmem : ∀ x : w.adicCompletion E, x ∈ 𝒪[w.adicCompletion E] ↔ Valued.v x ≤ 1 := fun x => by
    rw [integer_eq w]
    exact Iff.rfl
  have hϖ1 : Valued.v ϖ ≤ 1 := by
    rw [hϖ]
    exact (by decide : ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤ 1)
  let t : 𝒪[w.adicCompletion E] := ⟨ϖ, (hmem ϖ).2 hϖ1⟩
  have hπ1 : Valued.v (uniformizer (w.adicCompletion E) : w.adicCompletion E) ≤ 1 :=
    (hmem _).1 (uniformizer _).2
  have hlt : Valued.v (uniformizer (w.adicCompletion E) : w.adicCompletion E) < 1 := by
    haveI : (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ))).Compatible :=
      Valuation.Compatible.ofValuation _
    exact (ValuativeRel.isEquiv (valuation (w.adicCompletion E))
      (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ)))).lt_one_iff_lt_one.1
        (valuation_uniformizer_lt_one _)
  have hne : ¬ IsUnit t := fun hu => by
    obtain ⟨u, hu⟩ := hu.exists_right_inv
    have h1 : ϖ * (u : w.adicCompletion E) = 1 := congrArg Subtype.val hu
    have h2 : Valued.v ϖ * Valued.v (u : w.adicCompletion E) = 1 := by
      rw [← map_mul, h1, map_one]
    have h3 : Valued.v ϖ * Valued.v (u : w.adicCompletion E) ≤ Valued.v ϖ * 1 :=
      mul_le_mul_right ((hmem _).1 u.2) _
    rw [h2, mul_one, hϖ] at h3
    exact absurd h3 (by decide)
  have hm : t ∈ IsLocalRing.maximalIdeal 𝒪[w.adicCompletion E] := hne
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).1
    (irreducible_uniformizer (w.adicCompletion E)), Ideal.mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  have h4 : Valued.v (uniformizer (w.adicCompletion E) : w.adicCompletion E) *
      Valued.v (c : w.adicCompletion E) = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    rw [← map_mul, ← hϖ]
    exact congrArg Valued.v (congrArg Subtype.val hc).symm
  exact val_eq_of_mul hlt ((hmem _).1 c.2) h4
end GlobalTheory.CompanionTheory.SatakeTyping
