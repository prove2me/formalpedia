-- Prove2me | Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:49:23.38913+00:00
-- url     : https://prove2.me/theorems/b92f694b-aada-5bd6-b936-295a186af470
-- title:
--   Minor Cols BEq Zero
-- statement:
--   Definitions and structural lemmas for Minor Cols BEq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorColsBEqZero.lean

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
namespace PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
structure Swp (N j : ℕ) (a b ca cb : Fin N) : Prop where
  hj : j ≤ N
  hb : (b : ℕ) = a + 1
  hab : (b : ℕ) < j ∨ j ≤ (a : ℕ)
  hca : (ca : ℕ) = lastCol N j a
  hcb : (cb : ℕ) = ca + 1
namespace Swp
variable {a b ca cb : Fin N} (s : Swp N j a b ca cb)
include s
variable {R : Type} [CommRing R]
end Swp
def facI {E : Type} [Field E] (N j : ℕ) (a : Fin N) (lam : Fin N → E) (g : Matrix (Fin N) (Fin N) E) (i : Fin N) : E :=
  if IsProperStep N j i then 1 else lam i * (if (i : ℕ) + 1 = j then
    (if (a : ℕ) < j then minorIJ g (wIdx N j) (wIdx N j) else 1) else minorIJ g (omIdx N j) (omIdx N j))
def nI {E : Type} [Field E] (N j : ℕ) (lam : Fin N → E) (T bb : Matrix (Fin N) (Fin N) E) (i : Fin N) : E :=
  if IsProperStep N j i then detFac j i T * ∏ c ∈ stepCols N j i, bb c c else lam i * detFac j i T
def muI {R : Type} [CommRing R] (N j : ℕ) (b : Fin N) (H : Matrix (Fin N) (Fin N) R) : R :=
  if IsProperStep N j b then 1 else minorIJ H (stepCols N j b) (stepCols N j b)
end PositivityTheory.Xgp.W


