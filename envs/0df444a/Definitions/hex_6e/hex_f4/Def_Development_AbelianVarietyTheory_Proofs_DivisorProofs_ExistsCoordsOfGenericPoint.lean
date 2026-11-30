-- Prove2me | Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsOfGenericPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsOfGenericPoint
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T23:01:54.722311+00:00
-- url     : https://prove2.me/theorems/6ef459b1-1366-5172-ae9d-8b8a67fc5d10
-- title:
--   Exists Coords Of Generic Point
-- statement:
--   Definitions and structural lemmas for Exists Coords Of Generic Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordsOfGenericPoint.lean

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
namespace GlobalTheory.TateGlue
def glue {G : Type} [CommGroup G] (N P : ℕ) (a b : G) : G := a ^ N.gcdA P * b ^ N.gcdB P
def sys {G : Type} [CommGroup G] (p : ℕ) (f g : ℕ → G) (n : ℕ) : G :=
  glue (n / p ^ n.factorization p) (p ^ n.factorization p) (f (n.factorization p)) (g (n / p ^ n.factorization p))
end GlobalTheory.TateGlue


