-- Prove2me | Definitions.hex_35.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceFirstFactorLocalFrame
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceFirstFactorLocalFrame
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:49:23.413284+00:00
-- url     : https://prove2.me/theorems/3541e29c-a6af-5960-99d4-8cd092419fa1
-- title:
--   Split Place First Factor Local Frame
-- statement:
--   Definitions and structural lemmas for Split Place First Factor Local Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitPlaceFirstFactorLocalFrame.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_f9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponentsStatement
import Definitions.hex_9e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicPropertiesStatement
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstComponentsBasisLocalLatticeSplitStatement
import Definitions.hex_6a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIffStatement
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.St.G.FirstFactorFrame
theorem res_key {R : Type} [CommRing R] [IsLocalRing R] (f : R → ℂ) (hadd : ∀ a b, f (a + b) = f a * f b)
    (hm : ∀ a ∈ IsLocalRing.maximalIdeal R, f a = 1) (a b : R)
    (h : IsLocalRing.residue R a = IsLocalRing.residue R b) : f a = f b := by
  have hm' : a - b ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, h, sub_self]
  have := hadd b (a - b)
  rw [show b + (a - b) = a by ring, hm _ hm', mul_one] at this
  exact this
theorem res_surjInv {R : Type} [CommRing R] [IsLocalRing R] (x : IsLocalRing.ResidueField R) :
    IsLocalRing.residue R (Function.surjInv IsLocalRing.residue_surjective x) = x :=
  Function.surjInv_eq (f := IsLocalRing.residue R) IsLocalRing.residue_surjective x
def resChar {R : Type} [CommRing R] [IsLocalRing R] (f : R → ℂ) (hadd : ∀ a b, f (a + b) = f a * f b)
    (hm : ∀ a ∈ IsLocalRing.maximalIdeal R, f a = 1) : AddChar (IsLocalRing.ResidueField R) ℂ where
  toFun x := f (Function.surjInv IsLocalRing.residue_surjective x)
  map_zero_eq_one' := by
    rw [res_key f hadd hm _ 0 (by rw [res_surjInv, map_zero])]
    exact hm 0 (Ideal.zero_mem _)
  map_add_eq_mul' x y := by
    rw [← hadd]
    exact res_key f hadd hm _ _ (by rw [map_add, res_surjInv, res_surjInv, res_surjInv])
section Split
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} (σ : E →ₐ[F] E)
  (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
end Split
section Split2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)}
  (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
end Split2
end GlobalTheory.St.G.FirstFactorFrame


