-- Prove2me | Definitions.hex_b8.hex_97.Def_Formalism_PeriodIntegrals_TripleFrameDeterminant
-- name    : Formalism_PeriodIntegrals_TripleFrameDeterminant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:02:16.484817+00:00
-- url     : https://prove2.me/theorems/b89751f8-ff72-516a-ac8d-3ab80db419e4
-- title:
--   Triple Frame Determinant
-- statement:
--   Definitions and structural lemmas for Triple Frame Determinant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/TripleFrameDeterminant.lean

import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.TripleFrameDeterminant
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section RecDet
variable {D : D7} (X : TermTie D)
def b1T' {u : D.what₂.Word} (t : D.s.Term u u) : ℕ :=
  idx (hS D) (XLam (X.abelian₂ t) (X.fl' t))
    ((X.abelian₂ t ⊓ toO (hS D) (Xflag (X.fl' t) (LatticeIndexAndWeightTheory.jOf X t))) ⊔ (X.abelian₂ t ⊓ toO (hS D) (LatticeIndexAndWeightTheory.Iof X t)))
def FrameDeterminantBound {u : D.what₂.Word} (t : D.s.Term u u) : Prop :=
  latDet (hS D) ((X.abelian₂ t ⊓ toO (hS D) (Xflag (X.fl t) (LatticeIndexAndWeightTheory.jOf X t))) ⊔
    (X.abelian₂ t ⊓ toO (hS D) (Xflag (X.fl' t) (LatticeIndexAndWeightTheory.jOf X t)))) ≤ LatticeIndexAndWeightTheory.DelJ X t
def BOneComparison {u : D.what₂.Word} (t : D.s.Term u u) : Prop := LatticeIndexAndWeightTheory.b1T X t ≤ b1T' X t
end RecDet
def DetBound : Prop :=
  ∀ {D : D7} (X : TermTie D) (u : D.what₂.Word), LatticeIndexAndWeightTheory.TieOK X u →
    ∀ t : D.s.Term u u, LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement t → FrameDeterminantBound X t
def IdxLe : Prop :=
  ∀ {D : D7} (X : TermTie D) (u : D.what₂.Word), LatticeIndexAndWeightTheory.TieOK X u →
    ∀ t : D.s.Term u u, LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement t → BOneComparison X t
end PI.TripleFrameDeterminant
end


