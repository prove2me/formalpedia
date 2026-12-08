-- Prove2me | solution 1 for GlobalTheory.FinPl.RootKeep.transv_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:45:18.216785+00:00
-- url     : https://prove2.me/submissions/6bf61a57-01d2-44ad-af4b-6e6d9cdbca5e

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpecialLinearGeneratedByTransvections
import Definitions.hex_22.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceLatticeCompletion
import Definitions.hex_ee.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittLeviTransvectionMemCompactAtPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.RootKeep
open GlobalTheory.IwaPlace
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ}
namespace GlobalTheory.FinPl.RootKeep
theorem _root_.solution (i j : Fin ρ) (r : AE D) (u : Fin ρ → AE D) (l : Fin ρ) :
    (transvection i j r *ᵥ u) l = u l + if l = i then r * u j else 0 := by
  rw [transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec, Pi.add_apply, Function.update_apply]
  rfl
end GlobalTheory.FinPl.RootKeep
