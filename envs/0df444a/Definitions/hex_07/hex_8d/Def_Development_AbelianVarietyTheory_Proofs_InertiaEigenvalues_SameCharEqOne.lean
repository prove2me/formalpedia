-- Prove2me | Definitions.hex_07.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameCharEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameCharEqOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:44:20.147664+00:00
-- url     : https://prove2.me/theorems/078da7cf-55d3-53e8-80ff-e7e2ee496985
-- title:
--   Same Char Eq One
-- statement:
--   Definitions and structural lemmas for Same Char Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SameCharEqOne.lean

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_00.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedRhoConjLatTpsi
import Definitions.hex_67.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SPiTopEqSTLoc
import Definitions.hex_11.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalHomOfNatCast
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NlenLeLenN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
namespace GlobalTheory.PtSel
end GlobalTheory.PtSel
end


