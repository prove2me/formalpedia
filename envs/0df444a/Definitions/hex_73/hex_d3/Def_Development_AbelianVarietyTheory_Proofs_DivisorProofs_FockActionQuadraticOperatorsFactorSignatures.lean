-- Prove2me | Definitions.hex_73.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionQuadraticOperatorsFactorSignatures
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionQuadraticOperatorsFactorSignatures
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:28:41.133899+00:00
-- url     : https://prove2.me/theorems/73d345c9-fe65-5b64-a10b-31689ea08560
-- title:
--   Fock Action Quadratic Operators Factor Signatures
-- statement:
--   Definitions and structural lemmas for Fock Action Quadratic Operators Factor Signatures, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionQuadraticOperatorsFactorSignatures.lean

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_29.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchwartzIntertwinesMetaplecticQuadratic
import Definitions.hex_5b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetaplecticQuadraticOperatorEqSumSymplecticDualStatement
import Definitions.hex_2f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAct2EqSymmetrisedHeisenbergQuadraticStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
open GlobalTheory.HoweD
noncomputable section
namespace GlobalTheory.HoweD.QuadFockD
open GlobalTheory.RealLift.QuadFock
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ι → ℕ}
abbrev MD (P Q R S : ι → ℕ) (w : ι) : Type := Matrix (Ix (P w) (Q w)) (Ix (R w) (S w)) ℂ
def eS (w : ι) (a : Ix (P w) (Q w)) (b : Ix (R w) (S w)) (x : ℂ) : ∀ w', MD P Q R S w' :=
  Pi.single w (Matrix.single a b x)
abbrev Idx (P Q R S : ι → ℕ) : Type := Σ w : ι, Ix (P w) (Q w) × Ix (R w) (S w) × Bool
def cu (i : Idx P Q R S) : ∀ w, MD P Q R S w :=
  if i.2.2.2 then (sgn i.2.1 i.2.2.1 / 2) • eS i.1 i.2.1 i.2.2.1 1
  else (-(sgn i.2.1 i.2.2.1 / 2)) • eS i.1 i.2.1 i.2.2.1 Complex.I
def cv (i : Idx P Q R S) : ∀ w, MD P Q R S w :=
  if i.2.2.2 then eS i.1 i.2.1 i.2.2.1 Complex.I else eS i.1 i.2.1 i.2.2.1 1
end GlobalTheory.HoweD.QuadFockD
namespace GlobalTheory.HoweD.QuadFockD
open GlobalTheory.RealLift.QuadFock
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ι → ℕ}
end GlobalTheory.HoweD.QuadFockD
namespace GlobalTheory.HoweD
open GlobalTheory.RealLift.QuadFock GlobalTheory.HoweD.QuadFockD
end GlobalTheory.HoweD


