-- Prove2me | Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T14:27:16.55127+00:00
-- url     : https://prove2.me/theorems/a80ceaf6-3b86-5913-936f-46b44e87821f
-- title:
--   Bcris Regular Period Ring
-- statement:
--   Definitions and structural lemmas for Bcris Regular Period Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BcrisRegularPeriodRing.lean

import Mathlib
import Definitions.hex_7e.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_SemistableModelSemistable
import Definitions.hex_06.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ThetaSetupAlgebraMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
namespace CrystallineSemistableComparison
def per (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) : Per l K where
  A := ACris.ACris ℂ_[l] l
  B := BdR l
  i := iC l
  t := tA l
  z := (algebraMap (AInf ℂ_[l] l) (ACris.ACris ℂ_[l] l)).comp (IsPerfectoidField.padicIntToWitt l)
  φ := ACris.phi ℂ_[l] l
  σA g := ACris.galCris (IntermediateField.fixingSubgroupEquiv K g)
  σ g := (σD g.1 : BdR l ≃+* BdR l).toRingHom
  q := qQ l
  o := oK
  P := (algebraMap (BdRp l) (BdR l)).range
def PeriodRingFacts : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)), (per l K).Facts
def BcrisRegularPeriodRing : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K],
  (per l K).Reg (Bcr l)
def BstRegularPeriodRing : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K],
  (per l K).Reg (Bst l)
end CrystallineSemistableComparison


