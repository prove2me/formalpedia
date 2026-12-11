-- Prove2me | Definitions.hex_b7.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymFamilyWordEqHeadMulMonomial
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymFamilyWordEqHeadMulMonomial
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T05:11:04.94408+00:00
-- url     : https://prove2.me/theorems/b721f754-205c-5824-b778-0abb6b8f74eb
-- title:
--   Sym Family Word Eq Head Mul Monomial
-- statement:
--   Definitions and structural lemmas for Sym Family Word Eq Head Mul Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SymFamilyWordEqHeadMulMonomial.lean

import Definitions.hex_4f.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialWeightedHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin
def l2P (C0 CE1 CE2 mu : ℝ) (X : Loc) (β : GlobalTheory X) (j : Fin (numSeg X.TT)) (i : Fin (BDk C0 CE1 CE2 mu X β j).T.t) : ℕ :=
  (X.seg C0 CE1 CE2 j).P X.p (uTop (X.seg C0 CE1 CE2 j) i)
def l2x (C0 CE1 CE2 mu : ℝ) (X : Loc) (β : GlobalTheory X) (j : Fin (numSeg X.TT)) (i : Fin (BDk C0 CE1 CE2 mu X β j).T.t) : X.TT :=
  topOdd X j (uTop (X.seg C0 CE1 CE2 j) i)
section Ctx
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O] {β : GlobalTheory X}
def l2sR (O : Type) [CommRing O] [IsDomain O] (L : LvDat C0 CE1 CE2 mu X β) (a0 : Fin (numSeg X.TT) → ℕ)
    (j0 : Fin (numSeg X.TT)) : RHH O X :=
  (∏ j, hTop O X (topEnd X j) ^ L.jp j) * monomial (rig L a0 j0) 1
end Ctx
end Formalism.MainNotions.ColumnSystems.Pf


