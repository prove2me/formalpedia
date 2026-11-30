-- Prove2me | Definitions.hex_ff.hex_9f.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAtY
-- name    : Formalism_SharpRestriction_InertJacobiLevels_TiesAtY
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T22:18:35.566152+00:00
-- url     : https://prove2.me/theorems/ff9ff22c-9c7b-5d85-9155-03fe25429a43
-- title:
--   Ties At Y
-- statement:
--   Definitions and structural lemmas for Ties At Y, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAtY.lean

import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
import Theorems.hex_93.hex_54.Thm_Formalism_MainNotions_Inhab_LatHyp_latTied
import Theorems.hex_0b.hex_82.Thm_Formalism_MainNotions_Inhab_TieHyp_drop_iff
import Theorems.hex_a9.hex_15.Thm_Formalism_MainNotions_Inhab_TieHyp_fills
import Theorems.hex_23.hex_f2.Thm_Formalism_MainNotions_Inhab_TieHyp_latTied
import Theorems.hex_9b.hex_2f.Thm_Formalism_MainNotions_Inhab_TieHyp_supp_sat
import Theorems.hex_63.hex_6a.Thm_Formalism_MainNotions_Inhab_TieHyp_tw_supp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
def TieHyp.tiesAtY {D : D7} {gatT : GatTies D} {L0 : SizeData₂ D} {kapI : KapI} {ep : ℕ → ℕ}
    (H : TieHyp gatT L0 kapI ep) (C : FC) (Λ : LatIn D) (Gy : G.LatInst D)
    (hGy : G.LatTied gatT (H.Gx C.GK C.Cr Λ) Gy)
    (hl : ∀ w, G.LatticeLengthsAtPlace (H.Gx C.GK C.Cr Λ) Gy C.GK w) : TiesAt C (H.L C.GK C.Cr Λ) gatT where
  Gx := H.Gx C.GK C.Cr Λ
  Gy := Gy
  supp_sat := H.supp_sat C.GK C.Cr Λ
  tw_supp := H.tw_supp C.GK C.Cr Λ
  fills := H.fills C.GK C.Cr Λ
  lats0 := fun w u h1 h2 => (hl w).2 u h1 h2
  latTied := hGy
  drop_iff := fun p _ => H.drop_iff C.GK C.Cr Λ p
def TieHyp.tiesAt {D : D7} {gatT : GatTies D} {L0 : SizeData₂ D} {kapI : KapI} {ep : ℕ → ℕ}
    (H : TieHyp gatT L0 kapI ep) (C : FC) (Λ : LatIn D)
    (hl : ∀ w, G.LatticeLengthsAtPlace (H.Gx C.GK C.Cr Λ) (H.Gy C.GK C.Cr Λ) C.GK w) : TiesAt C (H.L C.GK C.Cr Λ) gatT where
  Gx := H.Gx C.GK C.Cr Λ
  Gy := H.Gy C.GK C.Cr Λ
  supp_sat := H.supp_sat C.GK C.Cr Λ
  tw_supp := H.tw_supp C.GK C.Cr Λ
  fills := H.fills C.GK C.Cr Λ
  lats0 := fun w u h1 h2 => (hl w).2 u h1 h2
  latTied := H.latTied C.GK C.Cr Λ
  drop_iff := fun p _ => H.drop_iff C.GK C.Cr Λ p
end Formalism.MainNotions.Inhab
end


