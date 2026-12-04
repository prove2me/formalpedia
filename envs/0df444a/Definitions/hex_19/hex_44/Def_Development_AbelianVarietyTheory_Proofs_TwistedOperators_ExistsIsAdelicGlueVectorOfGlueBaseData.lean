-- Prove2me | Definitions.hex_19.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsAdelicGlueVectorOfGlueBaseData
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsAdelicGlueVectorOfGlueBaseData
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T07:13:59.78948+00:00
-- url     : https://prove2.me/theorems/1944c376-32b3-5742-9238-88739947cf33
-- title:
--   Exists Is Adelic Glue Vector Of Glue Base Data
-- statement:
--   Definitions and structural lemmas for Exists Is Adelic Glue Vector Of Glue Base Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsAdelicGlueVectorOfGlueBaseData.lean

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP)
namespace GlobalTheory.AdIsom.BaseVec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end GlobalTheory.AdIsom.BaseVec
end


