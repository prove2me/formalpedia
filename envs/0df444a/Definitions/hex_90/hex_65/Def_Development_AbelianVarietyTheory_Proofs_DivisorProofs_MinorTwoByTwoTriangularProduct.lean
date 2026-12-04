-- Prove2me | Definitions.hex_90.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorTwoByTwoTriangularProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorTwoByTwoTriangularProduct
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:27:39.086904+00:00
-- url     : https://prove2.me/theorems/906557c1-1a9a-5a2a-a977-fa3a615636cd
-- title:
--   Minor Two By Two Triangular Product
-- statement:
--   Definitions and structural lemmas for Minor Two By Two Triangular Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorTwoByTwoTriangularProduct.lean

import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option autoImplicit false
namespace GlobalTheory.FlagPush.LowMul
variable {K : Type} [Field K] {n : ℕ}
def Lo (L : Matrix (Fin n) (Fin n) K) : Prop := ∀ i j, i < j → L i j = 0
def AL (E : Fin n → Fin n → Prop) (C : Matrix (Fin n) (Fin n) K) : Prop := ∀ i j, i < j → ¬ E i j → C i j = 0
section Pair
variable {a b : Fin n} {L C R : Matrix (Fin n) (Fin n) K}
end Pair
section Root
variable {ι : Type} {m : ι → ℕ} {τ : ι} {a b : Fin (m τ)}
end Root
end GlobalTheory.FlagPush.LowMul
namespace GlobalTheory.FlagPush
end GlobalTheory.FlagPush


