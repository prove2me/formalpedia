-- Prove2me | solution 1 for GlobalTheory.FunObj.GivenAdm.map_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:10:37.035186+00:00
-- url     : https://prove2.me/submissions/4fc58cdd-743d-427d-b55e-f493a56ac4ec

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T}
variable {G : GridData L sc} {t : T} {w : Pl D.host.E}
namespace GlobalTheory.FunObj.GivenAdm
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] (c : A →+* A') {a b : ℕ} (β' : GL (Fin a) A) (β : GL (Fin b) A)
    (y : Matrix (Fin a) (Fin b) A) (i : Fin a) (j : Fin b) :
    (((GeneralLinearGroup.map c β')⁻¹).val * y.map c * (GeneralLinearGroup.map c β).val) i j =
      c (((β'⁻¹).val * y * β.val) i j) := by
  rw [← Matrix.map_apply (f := c), Matrix.map_mul, Matrix.map_mul]
  rfl
end GlobalTheory.FunObj.GivenAdm
