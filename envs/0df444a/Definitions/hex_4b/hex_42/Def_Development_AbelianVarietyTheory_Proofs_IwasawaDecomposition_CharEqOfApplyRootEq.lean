-- Prove2me | Definitions.hex_4b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharEqOfApplyRootEq
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharEqOfApplyRootEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:26:01.557403+00:00
-- url     : https://prove2.me/theorems/4b421355-7878-51c6-9c95-fedff8c4b009
-- title:
--   Char Eq Of Apply Root Eq
-- statement:
--   Definitions and structural lemmas for Char Eq Of Apply Root Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharEqOfApplyRootEq.lean

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_80.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootEqOfClose
import Definitions.hex_36.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaActsOnTameRootStatement
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterTameQuotientJointPowersTameGeneratorStatement
import Definitions.hex_03.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameCharacterIndependentUniformizer
import Definitions.hex_ff.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRootOfUnityCongrUnitAtPlaceStatement
import Definitions.hex_33.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameRepConjugateInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2
namespace GlobalTheory.TameTau
end GlobalTheory.TameTau


