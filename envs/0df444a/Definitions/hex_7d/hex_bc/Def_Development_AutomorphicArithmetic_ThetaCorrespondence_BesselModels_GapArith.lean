-- Prove2me | Definitions.hex_7d.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_GapArith
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_GapArith
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:16:21.371843+00:00
-- url     : https://prove2.me/theorems/7dbcfde1-0b5f-5d36-b214-203ae751318d
-- title:
--   Gap Arith
-- statement:
--   Definitions and structural lemmas for Gap Arith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/GapArith.lean

import Mathlib
import Definitions.hex_c0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelModelsOfFunctoriality
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open Formalism.IndefR.Mult IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace UpperTheory.Lit.Bur.Gap
section Num
open GlobalTheory.SignedHC GlobalTheory.PairLift
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
end Num
section Gap
open GlobalTheory.SignedHC GlobalTheory.PairLift
def LowsOver (D : D7) (g : ℚ) : Prop :=
  ∀ (τ : D.what₂.Tau) (j : ℕ) (hj : j + 1 < D.R.m), g < (D.hc τ).b ⟨j + 1, hj⟩ - (D.hc τ).b ⟨j, by omega⟩
variable {D : D7} {g : ℚ}
end Gap
end UpperTheory.Lit.Bur.Gap
end


