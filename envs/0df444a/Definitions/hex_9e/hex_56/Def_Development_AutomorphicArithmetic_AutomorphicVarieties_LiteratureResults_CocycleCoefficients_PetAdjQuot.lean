-- Prove2me | Definitions.hex_9e.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_PetAdjQuot
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_PetAdjQuot
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:33:30.638258+00:00
-- url     : https://prove2.me/theorems/9e56579a-69b3-5905-95ba-7e8777505bbf
-- title:
--   Pet Adj Quot
-- statement:
--   Definitions and structural lemmas for Pet Adj Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/CocycleCoefficients/PetAdjQuot.lean

import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolMap
import Definitions.hex_36.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripIm
import Definitions.hex_0e.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_TailFin
import Definitions.hex_46.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_FdNull
import Definitions.hex_c6.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_FdCount
import Definitions.hex_1d.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolumeOpenPosUpperHalfPlane
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set UpperHalfPlane CongruenceSubgroup UpperTheory.V.Af
open scoped MatrixGroups ENNReal
namespace UpperTheory.V.Lit.KT
def quotInt (H : Subgroup SL(2, ℤ)) (φ : ℍ → ℂ) : ℂ :=
  ∑ᶠ γ : SL(2, ℤ) ⧸ H, ∫ z in ModularGroup.fd, φ (γ.out⁻¹ • z)
def wt (H : Subgroup SL(2, ℤ)) (z : ℍ) : ℝ≥0∞ :=
  ∑' q : SL(2, ℤ) ⧸ H, ModularGroup.fd.indicator (fun _ => (1 : ℝ≥0∞)) (q.out • z)
instance : Countable SL(2, ℤ) :=
  haveI : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  Subtype.countable
instance (H : Subgroup SL(2, ℤ)) : Countable (SL(2, ℤ) ⧸ H) := QuotientGroup.mk_surjective.countable
def mu (H : Subgroup SL(2, ℤ)) : Measure ℍ :=
  Measure.sum fun q : SL(2, ℤ) ⧸ H => Measure.map (fun z : ℍ => q.out⁻¹ • z) (volume.restrict ModularGroup.fd)
end UpperTheory.V.Lit.KT


