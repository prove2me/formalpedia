-- Prove2me | Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:49:47.159879+00:00
-- url     : https://prove2.me/theorems/ebf6ceaa-5a03-5b73-9c18-3d498d2f8c94
-- title:
--   Critical Level Low Of Refined
-- statement:
--   Definitions and structural lemmas for Critical Level Low Of Refined, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CriticalLevelLowOfRefined.lean

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.S.UnitaryVolumeMass Formalism.MainNotions.S.Bridge
structure TfFacts (D : D7) (large₂ : SizeData₂ D) (C' Cl Cu C0 : ℝ) : Prop where
  hGam : 8 * large₂.CGam ≤ C'
  hk : C' * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L ≤ D.R.k
  hfk : D.R.f ≤ D.R.k
  hb1 : ∀ τ j, 1 ≤ j → j ≤ D.R.m → Cl * ((D.R.m : ℝ) * D.R.k * D.s.Del) ≤ bOne D τ j
  hg0 : ((D.R.k : ℝ) * large₂.sc.b) ^ 8 ≤ (D.host.g 0 : ℝ)
  hg1 : ((D.R.k : ℝ) * large₂.sc.b) ^ 8 ≤ (D.host.g 1 : ℝ)
  hbk : ∀ τ j, 1 ≤ j → j ≤ D.R.m → (D.R.k : ℝ) ^ Cl ≤ bOne D τ j
  hu1 : ∀ u τ, uOne D u τ 1 ≤ large₂.sc.b ^ Cu
  hv : 1 ≤ D.host.v
  hDel : ((D.R.k : ℝ) * D.R.f * large₂.sc.L) ^ Cl ≤ D.s.Del
  hCl0 : 0 < Cl
  dv : ∀ τ l, 1 ≤ l → l ≤ D.R.k - 1 → 0 ≤ vOne D τ l
  du : ∀ u τ, 4 * (D.R.k : ℝ) * D.s.Del ≤ uOne D u τ 1 - vOne D τ 1
  dn : ∀ u τ, ¬ IsTop D τ → uOne D u τ 1 - vOne D τ 1 ≤ 8 * (D.R.k : ℝ) * D.s.Del
  dt : ∀ τ, IsTop D τ → 3 ≤ bOne D τ 1 - bTop D τ ∧ bOne D τ 1 / 2 ≤ bTop D τ
  dw : ∀ u, (D.mem u).A.GamP ^ (-2 : ℤ) * D.what₂.Dstar / C0 ≤ (D.duS u : ℝ)
  hC0 : 1 ≤ C0
section Rec
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cu C0 : ℝ}
end Rec
section Rec2
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cu C0 : ℝ}
end Rec2
section Rec3
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cu C0 : ℝ}
end Rec3
section Fam
variable {eps : ℝ} (Fm : FamP eps)
end Fam
section Check
variable {eps : ℝ} (Fm : FamP eps)
end Check
end Formalism.MainNotions.BridgeLemma
end


