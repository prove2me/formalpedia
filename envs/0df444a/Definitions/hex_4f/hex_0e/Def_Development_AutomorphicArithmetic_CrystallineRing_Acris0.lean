-- Prove2me | Definitions.hex_4f.hex_0e.Def_Development_AutomorphicArithmetic_CrystallineRing_Acris0
-- name    : Development_AutomorphicArithmetic_CrystallineRing_Acris0
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:26.474812+00:00
-- url     : https://prove2.me/theorems/4f0eea2c-d9eb-4fff-a667-554aaed68051
-- title:
--   Acris0
-- statement:
--   Definitions and structural lemmas for Acris0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CrystallineRing/Acris0.lean

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
namespace UpperTheory.Ring.Comp
open Reformulated.AutPerF
abbrev Fl (l : ℕ) [Fact (Nat.Prime l)] : Type := Tilt l (PadicComplexInt l)
abbrev Ainf (l : ℕ) [Fact (Nat.Prime l)] : Type := Reformulated.AutPerF.Ainf l (PadicComplexInt l)
abbrev AinfP (l : ℕ) [Fact (Nat.Prime l)] : Type := AinfInv l (PadicComplexInt l)
abbrev BdRp (l : ℕ) [Fact (Nat.Prime l)] : Type := BdRPlus l (PadicComplexInt l)
abbrev BdR (l : ℕ) [Fact (Nat.Prime l)] : Type := Reformulated.AutPerF.BdR l (PadicComplexInt l)
abbrev Acris0 (l : ℕ) [Fact (Nat.Prime l)] : Subalgebra (Ainf l) (AinfP l) := acrisZero l (PadicComplexInt l)
abbrev Acris (l : ℕ) [Fact (Nat.Prime l)] : Type := Reformulated.AutPerF.Acris l (PadicComplexInt l)
abbrev Bcris (l : ℕ) [Fact (Nat.Prime l)] : Type := Reformulated.AutPerF.Bcris l (PadicComplexInt l)
abbrev Gq (l : ℕ) [Fact (Nat.Prime l)] : Type := PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l
def pcMap (l : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    AdicCompletion (span {(l : A)}) A →+* AdicCompletion (span {(l : B)}) B :=
  adicMap _ _ f (span_natCast_le_comap l f)
def zP (l : ℕ) [Fact (Nat.Prime l)] : ℤ_[l] →+* AinfP l := algebraMap ℤ_[l] (AinfP l)
def θP (l : ℕ) [Fact (Nat.Prime l)] : AinfP l →+* ℂ_[l] :=
  (IsUnitBall.awayEquiv (PadicComplexInt l) l).toRingEquiv.toRingHom.comp (AinfInv.theta l (PadicComplexInt l))
def pD (l : ℕ) [Fact (Nat.Prime l)] : AinfP l →+* BdR l :=
  (algebraMap (BdRp l) (BdR l)).comp (algebraMap (AinfP l) (BdRp l))
def zD (l : ℕ) [Fact (Nat.Prime l)] : ℤ_[l] →+* BdR l := (pD l).comp (zP l)
def aB (l : ℕ) [Fact (Nat.Prime l)] : Ainf l →+* Bcris l :=
  (algebraMap (Acris l) (Bcris l)).comp (algebraMap (Ainf l) (Acris l))
def a0B (l : ℕ) [Fact (Nat.Prime l)] : Acris0 l →+* Bcris l :=
  (algebraMap (Acris l) (Bcris l)).comp (algebraMap (AcrisZero l (PadicComplexInt l)) (Acris l))
def zB (l : ℕ) [Fact (Nat.Prime l)] : ℤ_[l] →+* Bcris l :=
  (algebraMap (Acris l) (Bcris l)).comp (algebraMap ℤ_[l] (Acris l))
def σD {l : ℕ} [Fact (Nat.Prime l)] (g : Gq l) : BdR l →+* BdR l :=
  MulSemiringAction.toRingHom (Gq l) (BdR l) g
end UpperTheory.Ring.Comp


