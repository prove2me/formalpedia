-- Prove2me | Definitions.hex_29.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_TripleMultiplicationConstantCoeff
-- name    : Formalism_LocalToGlobal_CharacterGerms_TripleMultiplicationConstantCoeff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:49:39.189579+00:00
-- url     : https://prove2.me/theorems/292021e4-0cd0-5918-b8e2-0c07d6e89840
-- title:
--   Triple Multiplication Constant Coeff
-- statement:
--   Definitions and structural lemmas for Triple Multiplication Constant Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/TripleMultiplicationConstantCoeff.lean

import Definitions.hex_f5.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_IndexRaiseFirst
import Theorems.hex_dd.hex_01.Thm_ReciprocityTheory_PGsh_Up_u1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
abbrev p3 (k : Fin 3) : Pt C 3 dd := pt C (n := 3) dd k
def SS (G : FGLaw C dd) : Pt C 3 dd := addOf G.F (p3 1) (p3 2)
def m3 (G : FGLaw C dd) (n : ℕ) : Pt C 3 dd := fun k => ev ![(p3 0 : Pt C 3 dd)] (mulL G.F n k)
def UU (Y : FBChart C V O dd) (w : Pt C 3 dd) : PS C 3 dd := ev (n := 3) ![p3 0, w] Y.u1
def QQ (Y : FBChart C V O dd) : PS C 3 dd := ev (n := 3) ![m3 Y.B.G V.l, p3 1, p3 2] Y.B.ph2
end Formalism.L2.FormalSeriesBounds.FunEq


