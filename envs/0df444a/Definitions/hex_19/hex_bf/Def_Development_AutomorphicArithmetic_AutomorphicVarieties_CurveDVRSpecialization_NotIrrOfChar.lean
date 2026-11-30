-- Prove2me | Definitions.hex_19.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NotIrrOfChar
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NotIrrOfChar
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:02:01.928713+00:00
-- url     : https://prove2.me/theorems/19bffcb7-5721-5d89-aa8f-1413ec5ba899
-- title:
--   Not Irr Of Char
-- statement:
--   Definitions and structural lemmas for Not Irr Of Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/NotIrrOfChar.lean

import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial UpperTheory.V.U3 Formalism.MainNotions.N
noncomputable def diagRep {G κ : Type} [Group G] [Field κ] {n : ℕ} (χ : Fin n → G →* κˣ) :
    G →* GL (Fin n) κ :=
  (Units.map (Matrix.diagonalRingHom (Fin n) κ).toMonoidHom).comp
    ((MulEquiv.piUnits (M := fun _ : Fin n => κ)).symm.toMonoidHom.comp (MonoidHom.pi χ))


