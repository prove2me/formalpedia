-- Prove2me | Definitions.hex_0a.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_ExistsWeightFourAuxiliaryCharacters
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_ExistsWeightFourAuxiliaryCharacters
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T03:45:28.418718+00:00
-- url     : https://prove2.me/theorems/0ad03e33-95c8-5faf-8c44-ce168278fa8a
-- title:
--   Exists Weight Four Auxiliary Characters
-- statement:
--   Definitions and structural lemmas for Exists Weight Four Auxiliary Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/ExistsWeightFourAuxiliaryCharacters.lean

import Definitions.hex_43.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_ExistsSplittingAuxiliaryCharacterForTower
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_b4.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CyclotomicCharPowNTrivial
import Definitions.hex_8e.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsSplitPrimeCmDatum
import Definitions.hex_ad.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsThetaCharacterCmDatum
import Definitions.hex_f0.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_DirGPowOne
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open UpperTheory.V.Cu
open scoped Matrix
namespace UpperTheory.V.Cu2
section
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}
end
end UpperTheory.V.Cu2
end


