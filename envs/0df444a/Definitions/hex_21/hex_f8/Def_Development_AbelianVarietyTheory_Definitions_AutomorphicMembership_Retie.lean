-- Prove2me | Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Retie
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Retie
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:44:55.972952+00:00
-- url     : https://prove2.me/theorems/21f8bcb5-eaa3-5833-9043-3ea9b6460223
-- title:
--   Retie
-- statement:
--   Definitions and structural lemmas for Retie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/Retie.lean

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
import Theorems.hex_16.hex_59.Thm_GlobalTheory_Mem_Vol_trueScale_pos
import Theorems.hex_3a.hex_4c.Thm_GlobalTheory_Mem_Vol_trueVol_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField
namespace GlobalTheory.Mem
def retie (D : D7) : D7 :=
  letI := D.host.cmStar
  { D with
    vol := fun W => Vol.trueVol D.sp.cm (Formalism.BasicNotions.TH.tauE D) D.cd W
    vol_pos := fun W => Vol.trueVol_pos D.sp.cm (Formalism.BasicNotions.TH.tauE D) D.cd W
    dsig := fun τ => Per.posOr1 (Vol.trueDsig D.R (D.hc τ))
    dsig_pos := fun _ => Per.posOr1_pos _
    s := { D.s with cdScale := Vol.trueScale D.cd, cdScale_pos := Vol.trueScale_pos D.cd }
    gx := Per.trueGx D.host D.what₂.embLL D.embE D.eTau }
end GlobalTheory.Mem


