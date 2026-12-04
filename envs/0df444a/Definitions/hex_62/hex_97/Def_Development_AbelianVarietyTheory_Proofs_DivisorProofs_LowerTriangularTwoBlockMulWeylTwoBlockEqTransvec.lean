-- Prove2me | Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:33:54.763866+00:00
-- url     : https://prove2.me/theorems/62977364-2e54-51cb-b893-90389f767398
-- title:
--   Lower Triangular Two Block Mul Weyl Two Block Eq Transvec
-- statement:
--   Definitions and structural lemmas for Lower Triangular Two Block Mul Weyl Two Block Eq Transvec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FrameEval
namespace GlobalTheory.NonDomVanish
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Mat
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {S : Type} [CommRing S]
def trv (a b : n) (x : S) : Matrix n n S := 1 + single a b x
def lowerTriangularTwoBlockMatrix (a b : n) (s y : S) : Matrix n n S := 1 + single a a (s - 1) + single b a 1 + single b b (y - 1)
def weylTwoBlockMatrix (a b : n) (y : S) : Matrix n n S := 1 + single a a (y - 1) + single a b 1 - single b a 1 - single b b 1
def weylTwoBlockMatrixInv (a b : n) (y : S) : Matrix n n S := 1 - single a a 1 - single a b 1 + single b a 1 + single b b (y - 1)
variable {S' : Type} [CommRing S'] (g : S →+* S')
end Mat
section Fam
variable {J : Type} [DecidableEq J] {m : J → ℕ} {S : Type} [CommRing S]
def famU (τ₀ : J) (M : Matrix (Fin (m τ₀)) (Fin (m τ₀)) S) : ∀ τ, Matrix (Fin (m τ)) (Fin (m τ)) S :=
  Function.update (fun _ => 1) τ₀ M
end Fam
end GlobalTheory.NonDomVanish


