-- Prove2me | Definitions.hex_0c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoboundaryOfDualCoboundaries
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoboundaryOfDualCoboundaries
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:57:37.731387+00:00
-- url     : https://prove2.me/theorems/0c392347-966e-5eed-bbe4-8125a604f3bf
-- title:
--   Coboundary Of Dual Coboundaries
-- statement:
--   Definitions and structural lemmas for Coboundary Of Dual Coboundaries, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CoboundaryOfDualCoboundaries.lean

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_d3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsAlgClosureAlgebraicClosureRat
import Definitions.hex_b3.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsLocallyConstantRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.V
namespace GlobalTheory.OrdLoc.Dcmp
open ReciprocityTheory.Gal (H0 H1 H2 Z2 B1 B2 ContAction charRep twDual cup20 TDual)
section Abstract
variable {n : ℕ} [NeZero n] {G : Type} [Group G] [TopologicalSpace G] {R : Type} [CommRing R] [Finite R]
  [Algebra (ZMod n) R] [TopologicalSpace R] [DiscreteTopology R]
variable (n) in

def mulRep (γ : G →* Rˣ) : Representation (ZMod n) G R where
  toFun g := LinearMap.mul (ZMod n) R (γ g)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_assoc]
end Abstract
variable {l : ℕ} [Fact l.Prime] {A : ValuationSubring (AlgebraicClosure ℚ)}
end GlobalTheory.OrdLoc.Dcmp


