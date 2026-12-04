-- Prove2me | Definitions.hex_fe.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterAbsoluteValuePower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterAbsoluteValuePower
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:46:46.883161+00:00
-- url     : https://prove2.me/theorems/fe646a3d-60fa-5dca-a876-f6ac876b724d
-- title:
--   Hecke Character Absolute Value Power
-- statement:
--   Definitions and structural lemmas for Hecke Character Absolute Value Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterAbsoluteValuePower.lean

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_05.hex_7c.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacterDecomposition
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
noncomputable section
namespace GlobalTheory.HeckeNormPow
def toQC {K : Type} [Field K] [NumberField K] (χ : HChar K) : GroundTheory.Global.QuasiCharacter K where
  toMonoidHom := QuotientGroup.lift _ χ.1 (by
    rintro _ ⟨a, rfl⟩
    exact χ.2.2 a)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 χ.2.1
end GlobalTheory.HeckeNormPow


