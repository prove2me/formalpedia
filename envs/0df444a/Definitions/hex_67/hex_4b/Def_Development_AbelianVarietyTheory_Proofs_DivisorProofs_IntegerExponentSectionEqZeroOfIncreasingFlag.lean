-- Prove2me | Definitions.hex_67.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionEqZeroOfIncreasingFlag
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionEqZeroOfIncreasingFlag
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:11:31.267639+00:00
-- url     : https://prove2.me/theorems/674b6fc9-fae1-52da-8028-895d02db39fe
-- title:
--   Integer Exponent Section Eq Zero Of Increasing Flag
-- statement:
--   Definitions and structural lemmas for Integer Exponent Section Eq Zero Of Increasing Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegerExponentSectionEqZeroOfIncreasingFlag.lean

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IncrZero
open Formalism.L2.Pj LaurentPolynomial
section TestRings
variable {K : Type} [Field K]
end TestRings
section Laurent
variable {R : Type} [CommRing R]
end Laurent
section Mat
variable {S : Type} [CommRing S] {n : ℕ} (i j : Fin n)
def uniM (x : S) : Matrix (Fin n) (Fin n) S := 1 + Matrix.single i j x
def swpM (w : S) : Matrix (Fin n) (Fin n) S :=
  1 + Matrix.single i i (w - 1) + Matrix.single i j 1 + Matrix.single j i 1 - Matrix.single j j 1
def swpInv (w : S) : Matrix (Fin n) (Fin n) S :=
  1 - Matrix.single i i 1 + Matrix.single i j 1 + Matrix.single j i 1 + Matrix.single j j (-w - 1)
def triM (x ξ : S) : Matrix (Fin n) (Fin n) S :=
  1 + Matrix.single i i (x - 1) + Matrix.single j i 1 + Matrix.single j j (-ξ - 1)
variable {i j}
end Mat
open Classical
open AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.FlagTan GlobalTheory.AllWt LaurentPolynomial
section Upd
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
def upd {S : Type} [CommRing S] (τ : E →+* ℂ) (M : Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) S) :
    ∀ τ' : E →+* ℂ, Matrix (Fin (Dw.mult τ')) (Fin (Dw.mult τ')) S :=
  Function.update (fun τ' => (1 : Matrix (Fin (Dw.mult τ')) (Fin (Dw.mult τ')) S)) τ M
variable {S : Type} [CommRing S]
end Upd
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
end GlobalTheory.IncrZero


