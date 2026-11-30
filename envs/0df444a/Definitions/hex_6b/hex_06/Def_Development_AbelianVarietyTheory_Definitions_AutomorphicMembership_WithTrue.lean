-- Prove2me | Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WithTrue
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WithTrue
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:36:05.037645+00:00
-- url     : https://prove2.me/theorems/6b06faef-6eb6-5ef3-b060-f1dbd4a9ae64
-- title:
--   With True
-- statement:
--   Definitions and structural lemmas for With True, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/WithTrue.lean

import Mathlib
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ResCharThetaJetPlaceDegOne
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
def GJStage.withTrue {B : Base} {C : Cols B} (G : GJStage B C) : GJStage B C :=
  letI := B.host.cmStar
  { G with
    vol := fun W => Vol.trueVol B.sp.cm (fun g : Tau B.R => B.host.emb g.1) G.cd W
    vol_pos := fun W => Vol.trueVol_pos B.sp.cm (fun g : Tau B.R => B.host.emb g.1) G.cd W
    gx := Per.trueGx B.host B.embLL B.embE (Equiv.refl _) }
def Base.dsigTrue (B : Base) (τ : Tau B.R) : ℝ := Vol.trueDsig B.R (B.hc τ)
end GlobalTheory.Mem


