-- Prove2me | Definitions.hex_7e.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlZIdealEqCoord
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlZIdealEqCoord
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:26:01.019323+00:00
-- url     : https://prove2.me/theorems/7e45edde-a9c4-5b9a-ad0d-68f3295f7d68
-- title:
--   PFl ZIdeal Eq Coord
-- statement:
--   Definitions and structural lemmas for PFl ZIdeal Eq Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlZIdealEqCoord.lean

import Mathlib
import Definitions.hex_1c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZIdealEqCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace FlZIdealEqCoord
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
abbrev ConeRing : Type := MvPolynomial (Ψ × Fin (N - 1)) (ΩFl Ψ N)
abbrev ConeFrac : Type := FractionRing (ConeRing Ψ N)
def tVar (τ : Ψ) (k : ℕ) : ConeFrac Ψ N :=
  if h : k < N - 1 then algebraMap (ConeRing Ψ N) (ConeFrac Ψ N) (X (τ, ⟨k, h⟩)) else 1
def rowFac (τ : Ψ) (a : ℕ) : ConeFrac Ψ N :=
  tVar Ψ N τ a / (if a = 0 then 1 else tVar Ψ N τ (a - 1))
def gEnt : MvPolynomial (Ψ × Fin N × Fin N) ℚ →+* ConeFrac Ψ N :=
  (algebraMap (ConeRing Ψ N) (ConeFrac Ψ N)).comp
    ((C : ΩFl Ψ N →+* ConeRing Ψ N).comp (algebraMap (MvPolynomial (Ψ × Fin N × Fin N) ℚ) (ΩFl Ψ N)))
def scaleMap : MvPolynomial (Ψ × Fin N × Fin N) ℤ →+* ConeFrac Ψ N :=
  eval₂Hom (Int.castRingHom _) fun v => rowFac Ψ N v.1 v.2.1 * gEnt Ψ N (X v)
end FlZIdealEqCoord
end GroundTheory.Heights₂.Heights.LowerBoundFree


