-- Prove2me | Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:41:06.003569+00:00
-- url     : https://prove2.me/theorems/12d45bbb-f9e2-5a3d-af57-a4d830519e57
-- title:
--   One Scale Datum Relabel Rec
-- statement:
--   Definitions and structural lemmas for One Scale Datum Relabel Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/OneScaleDatumRelabelRec.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Diag.PG
open Formalism.BasicNotions
set_option maxHeartbeats 1000000 in

def relabelRec (D : D7) (Lw : ℕ) (h : 2 ≤ Lw) : D7 :=
  { D with
    host := relabel D.host Lw h
    nd := { D.nd with }
    ntw := { D.ntw with }
    naut := { D.naut with }
    nbc := { D.nbc with }
    nexp := { D.nexp with }
    ntypes := { D.ntypes with }
    nth := { D.nth with }
    jet := { D.jet with } }
variable {D : D7} {Lw : ℕ} {h : 2 ≤ Lw}
end GlobalTheory.Diag.PG
end


