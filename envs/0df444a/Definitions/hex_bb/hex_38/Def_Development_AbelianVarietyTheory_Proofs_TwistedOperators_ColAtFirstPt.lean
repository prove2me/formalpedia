-- Prove2me | Definitions.hex_bb.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColAtFirstPt
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColAtFirstPt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:45:31.134463+00:00
-- url     : https://prove2.me/theorems/bb38c070-7734-59fb-ad30-58a0dea9b169
-- title:
--   Col At First Pt
-- statement:
--   Definitions and structural lemmas for Col At First Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColAtFirstPt.lean

import Mathlib
import Definitions.hex_a1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEq
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_46.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingColumnArgsMovedPointConjAtPlace
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.TopZeroInv GlobalTheory.TopLevelInv GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
namespace GlobalTheory.TopZeroFirst
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
theorem zero_lt_m (D : D7) : 0 < D.R.m := by
  have h2 := D.R.two_le_m
  omega
def kapTop0 (S : GridChoice W U) (t : T) (k : FinPt G (.top 0)) (w : Pl D.host.E) :
    GL (Fin (topRank (locGrid G t w) 0)) (Kw w) :=
  inBasis (topRank_eq G t w (Nat.zero_le _)) (S.βp 0) w (finG (G.V (.top 0)) k)
def firstPt (t : T) (g : FinPt G (.top 0)) (x : ∀ j : Fin D.R.m, WO (G.pS (.top t j : Pair T)) (G.pT (.top t j : Pair T))) :
    ∀ j : Fin D.R.m, WO (G.pS (.top t j : Pair T)) (G.pT (.top t j : Pair T)) :=
  Function.update x ⟨0, zero_lt_m D⟩ (actO _ _ (g : GA D (G.V (.top 0)))⁻¹ 1⁻¹ (x ⟨0, zero_lt_m D⟩))
def datFn {t : T} (d : PureDat G t) : ∀ l : Arr D, WO (G.pS (arrP t l)) (G.pT (arrP t l)) → ℂ
  | .inl j => (d.1 j).fn
  | .inr i => (d.2 i).fn
end GlobalTheory.TopZeroFirst
end


