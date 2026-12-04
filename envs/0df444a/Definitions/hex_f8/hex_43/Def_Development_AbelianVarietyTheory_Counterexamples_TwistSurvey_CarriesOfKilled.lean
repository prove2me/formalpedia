-- Prove2me | Definitions.hex_f8.hex_43.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_CarriesOfKilled
-- name    : Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_CarriesOfKilled
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:04:45.810039+00:00
-- url     : https://prove2.me/theorems/f843e901-7d7d-5b50-989f-b4787a3b2447
-- title:
--   Carries Of Killed
-- statement:
--   Definitions and structural lemmas for Carries Of Killed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/TwistSurvey/CarriesOfKilled.lean

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
namespace GlobalTheory.LiftScalarTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def shift (R : RealDat3 D A3 Ks) : RealDat3 D A3 Ks := { R with lam3 := fun i t p v => R.lam3 i t p v + 1 }
def OnePart (R : RealDat3 D A3 Ks) : Prop := ∀ i p c c', R.Carries p c → R.Carries p c' → R.Wc' i c = R.Wc' i c'
def ScalC (R : RealDat3 D A3 Ks) : Prop :=
  ∀ i t c, R.Wc' i c ≠ ⊥ → ∃ l : ℝ, ∀ x ∈ R.Wc' i c, R.thG i t (LinearMap.adjoint (R.thG i t) x) = (l : ℂ) • x
end GlobalTheory.LiftScalarTest
end


