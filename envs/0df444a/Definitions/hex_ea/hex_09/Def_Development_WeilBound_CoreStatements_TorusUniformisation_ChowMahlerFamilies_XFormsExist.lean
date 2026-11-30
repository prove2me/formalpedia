-- Prove2me | Definitions.hex_ea.hex_09.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFormsExist
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFormsExist
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:56:27.678122+00:00
-- url     : https://prove2.me/theorems/ea0910d5-ea02-5438-9a73-6cd1bc38edcd
-- title:
--   XForms Exist
-- statement:
--   Definitions and structural lemmas for XForms Exist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XFormsExist.lean

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
namespace PositivityTheory.Xgn.A_forms_exist
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω] {K : Type} [Fintype K] [DecidableEq K]
  {ι : K → Type}
theorem shift (x : (Σ k, ι k) → Ω) (t : ∀ k, ι k) (e : K → ℕ) {F : MRing ι O} {d : K → ℕ}
    (hF : IsMultiHomog F d) :
    ∃ G : MRing ι O, IsMultiHomog G (d + e) ∧ aeval x G = aeval x F * ∏ k, x ⟨k, t k⟩ ^ e k := by
  have h := IsWeightedHomogeneous.prod (Finset.univ : Finset K)
    (fun k => (X ⟨k, t k⟩ : MRing ι O) ^ e k) (fun k => e k • blockWeight ι ⟨k, t k⟩)
    (w := blockWeight ι)
    (fun k _ => (isWeightedHomogeneous_X O (blockWeight ι) ⟨k, t k⟩).pow (e k))
  have he : ∑ k, e k • blockWeight ι ⟨k, t k⟩ = e := by
    ext k'
    simp [blockWeight, Finset.sum_apply, Pi.single_apply]
  rw [he] at h
  refine ⟨F * ∏ k, (X ⟨k, t k⟩ : MRing ι O) ^ e k, IsWeightedHomogeneous.mul hF h, ?_⟩
  simp [map_prod]
def fracs (O : Type) [CommRing O] [Algebra O Ω] (x : (Σ k, ι k) → Ω) (s : ∀ k, ι k) : Subalgebra O Ω where
  carrier := {v | ∃ (d : K → ℕ) (F : MRing ι O), IsMultiHomog F d ∧ aeval x F = v * ∏ k, x ⟨k, s k⟩ ^ d k}
  mul_mem' := by
    rintro v w ⟨d, F, hF, eF⟩ ⟨e, G, hG, eG⟩
    refine ⟨d + e, F * G, IsWeightedHomogeneous.mul hF hG, ?_⟩
    simp only [map_mul, eF, eG, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring
  add_mem' := by
    rintro v w ⟨d, F, hF, eF⟩ ⟨e, G, hG, eG⟩
    obtain ⟨F', hF', eF'⟩ := shift x s e hF
    obtain ⟨G', hG', eG'⟩ := shift x s d hG
    rw [add_comm e d] at hG'
    refine ⟨d + e, F' + G', IsWeightedHomogeneous.add hF' hG', ?_⟩
    simp only [map_add, eF', eG', eF, eG, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring
  algebraMap_mem' r := ⟨0, C r, isWeightedHomogeneous_C _ _, by simp⟩
end PositivityTheory.Xgn.A_forms_exist


