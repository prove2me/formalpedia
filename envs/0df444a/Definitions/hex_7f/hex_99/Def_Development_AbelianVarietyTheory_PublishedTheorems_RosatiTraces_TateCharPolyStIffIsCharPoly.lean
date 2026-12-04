-- Prove2me | Definitions.hex_7f.hex_99.Def_Development_AbelianVarietyTheory_PublishedTheorems_RosatiTraces_TateCharPolyStIffIsCharPoly
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_RosatiTraces_TateCharPolyStIffIsCharPoly
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:02:48.570357+00:00
-- url     : https://prove2.me/theorems/7f99095c-97e4-5092-a046-80b1ddcc2783
-- title:
--   Tate Char Poly St Iff Is Char Poly
-- statement:
--   Definitions and structural lemmas for Tate Char Poly St Iff Is Char Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/RosatiTraces/TateCharPolyStIffIsCharPoly.lean

import Mathlib
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RosatiNormLEOfStarNormLE
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Published
def TateCharPolySt : Prop := EndCharPolySt
end GlobalTheory.Published
namespace GlobalTheory.TateCharPoly
open ThetaDetCompare ThetaCoord
variable {K : Type} [Field K] {P : PolAV (Sp K)}
def IsCharPoly (P : PolAV (Sp K)) (ψ : P.A ⟶ P.A) (χ : Polynomial ℤ) : Prop :=
  ∀ l r : ℕ, l.Prime → (l : K) ≠ 0 → ∀ y, Frame P (l ^ r) y →
    ∀ B : Matrix (Fin (2 * P.g)) (Fin (2 * P.g)) (ZMod (l ^ r)), Rep y ψ B →
      B.charpoly = χ.map (Int.castRingHom (ZMod (l ^ r)))
variable [IsAlgClosed K]
end GlobalTheory.TateCharPoly


