-- Prove2me | Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:57:23.916222+00:00
-- url     : https://prove2.me/theorems/e7c39290-049c-4416-bac9-418b51d7bb88
-- title:
--   Cfg Top False Iff
-- statement:
--   Definitions and structural lemmas for Cfg Top False Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CfgTopFalseIff.lean

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open Classical in

def cfgOf (D : D7) (τ : D.what₂.Tau) : Sz.Cfg where
  k := D.R.k
  m := D.R.m
  Del := (D.s.Del : ℝ)
  vlast := vOne D τ (D.R.k - 1)
  b := bOne D τ
  a := uOne D D.u₀ τ 1
  top := decide (IsTop D τ)
  bp := bTop D τ
def deOf (D : D7) (u : D.what₂.Word) (l : ℕ) : ℝ :=
  if h : 1 ≤ l ∧ l ≤ D.R.k - 2 then (if D.s.letter u ⟨l - 1, by omega⟩ then 1 else 0) else 0
end Formalism.MainNotions.BridgeLemma
end


