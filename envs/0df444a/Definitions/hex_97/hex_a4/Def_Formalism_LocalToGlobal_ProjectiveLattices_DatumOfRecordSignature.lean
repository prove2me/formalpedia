-- Prove2me | Definitions.hex_97.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatumOfRecordSignature
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_DatumOfRecordSignature
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T20:32:04.709135+00:00
-- url     : https://prove2.me/theorems/97a449ed-6a14-4ddb-a5ec-e38e0334c792
-- title:
--   Datum Of Record Signature
-- statement:
--   Definitions and structural lemmas for Datum Of Record Signature, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DatumOfRecordSignature.lean

import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Theorems.hex_8e.hex_0f.Thm_Formalism_L2_Pj_datInt_of
import Theorems.hex_9a.hex_49.Thm_Formalism_L2_Pj_efW_unimod_of
import Theorems.hex_0c.hex_49.Thm_Formalism_L2_Pj_latW_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open Formalism.BasicNotions
def DatDom (D : D7) (j : ℕ) (hI : DatInt D j) : Prop := DomFor D j (efW D j hI)
def datumOfRecord (D : D7) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ D.R.m) (hP : FactPrincipalDatum)
    (hd : DatDom D j (datInt_of hP D j)) : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum (hostOfRecord D) :=
  datumOf D j (datInt_of hP D j)
    { unimod := efW_unimod_of hP D j _, rank := latW_rank D j hj, dom := hd }
end Formalism.L2.Pj


