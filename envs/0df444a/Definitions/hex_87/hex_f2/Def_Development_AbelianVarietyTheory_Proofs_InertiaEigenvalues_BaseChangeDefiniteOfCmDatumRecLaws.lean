-- Prove2me | Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteOfCmDatumRecLaws
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteOfCmDatumRecLaws
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:34:42.008403+00:00
-- url     : https://prove2.me/theorems/87f2c5ec-2714-569e-8839-2c4580f618c2
-- title:
--   Base Change Definite Of Cm Datum Rec Laws
-- statement:
--   Definitions and structural lemmas for Base Change Definite Of Cm Datum Rec Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseChangeDefiniteOfCmDatumRecLaws.lean

import Mathlib
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.DefiniteBC
namespace GlobalTheory.DefiniteBCFrozen
attribute [local instance] GlobalTheory.CuspRep.host_isCMField
end GlobalTheory.DefiniteBCFrozen
end


