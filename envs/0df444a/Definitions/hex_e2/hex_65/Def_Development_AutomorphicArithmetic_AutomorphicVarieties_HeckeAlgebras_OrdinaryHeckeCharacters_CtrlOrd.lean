-- Prove2me | Definitions.hex_e2.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlOrd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlOrd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:50.162563+00:00
-- url     : https://prove2.me/theorems/e2656353-22a1-4198-baa8-0eda116456ba
-- title:
--   Ctrl Ord
-- statement:
--   Definitions and structural lemmas for Ctrl Ord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/CtrlOrd.lean

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_41.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CtrlDefs
import Definitions.hex_ea.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdFree
import Definitions.hex_a0.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlEq
import Definitions.hex_91.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpNat
import Definitions.hex_31.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemLatticeOfValuesAtDoubleCosetReps
import Definitions.hex_80.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIntegralFormLiftingControlMap
import Definitions.hex_20.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UpOperatorMapsLatticeOfControlValues
import Definitions.hex_d4.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ClassicalFormsLevelMonotoneAndUpStable
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InjectiveOnSpanOfIntegralFreeSubmodule
import Definitions.hex_f2.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsAutomorphicFormWithPrescribedIwahoriValues
import Definitions.hex_15.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFreeLatticeSpanningOrdinaryPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
section
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {O Ω : Type} [CommRing O] [IsCNL O]
  [Field Ω] [Algebra O Ω] (W : WtRep X.I O Ω) {m : ℕ}
end


