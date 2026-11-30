-- Prove2me | Definitions.hex_fe.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_DetOfFrame
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_DetOfFrame
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:41:17.316238+00:00
-- url     : https://prove2.me/theorems/fee29b8d-077a-53fa-9d38-7eeae8839920
-- title:
--   Det Of Frame
-- statement:
--   Definitions and structural lemmas for Det Of Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/DetOfFrame.lean

import Definitions.hex_b8.hex_97.Def_Formalism_PeriodIntegrals_TripleFrameDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.TripleFrameDeterminant.W
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def DetOfFrame : Prop :=
  ∀ {D : D7} (X : TermTie D) {u : D.what₂.Word} (t : D.s.Term u u), LatticeIndexAndWeightTheory.FrameHyp X t →
    Formalism.MainNotions.S.Dl (X.fl t).fl (X.fl' t).fl (LatticeIndexAndWeightTheory.jOf X t) ≠ 0 → FrameDeterminantBound X t
def NFAll : Prop :=
  ∀ {D : D7} (X : TermTie D) (u : D.what₂.Word), LatticeIndexAndWeightTheory.TieOK X u →
    ∀ t : D.s.Term u u, LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement t → LatticeIndexAndWeightTheory.NF X t
def DjOfNF : Prop :=
  ∀ {D : D7} (X : TermTie D) {u : D.what₂.Word} (t : D.s.Term u u), LatticeIndexAndWeightTheory.NF X t →
    Formalism.MainNotions.S.Dl (X.fl t).fl (X.fl' t).fl (LatticeIndexAndWeightTheory.jOf X t) ≠ 0
def IdxOfNF : Prop :=
  ∀ {D : D7} (X : TermTie D) (u : D.what₂.Word), LatticeIndexAndWeightTheory.TieOK X u →
    ∀ t : D.s.Term u u, LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement t → LatticeIndexAndWeightTheory.NF X t → BOneComparison X t
end PI.TripleFrameDeterminant.W
end


