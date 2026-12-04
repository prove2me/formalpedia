-- Prove2me | solution 1 for GlobalTheory.ParahoricLift.diagOne_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:47:21.724338+00:00
-- url     : https://prove2.me/submissions/7e574a94-323b-41b0-a458-aab86f756447

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_bd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialOfSplitPlaceStabilizer
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ParahoricLift
variable {κ : Type} [CommRing κ] {n r : ℕ}
namespace GlobalTheory.ParahoricLift
theorem _root_.solution (hr : r ≤ n) (t : ℕ) (g : GL (Fin r) κ) : diagOne hr g ∈ blockTri (blkOf r t) := by
  intro i j hij
  obtain ⟨a, rfl⟩ := (splitIx hr).surjective i
  obtain ⟨b, rfl⟩ := (splitIx hr).surjective j
  show diagMat hr g.1 _ _ = 0
  unfold diagMat
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases a with a | a
  · have : blkOf r t (splitIx hr (Sum.inl a)) = 0 := if_pos a.2
    have h2 : blkOf r t (splitIx hr b) < blkOf r t (splitIx hr (Sum.inl a)) := hij
    omega
  · rcases b with b | b
    · rfl
    · refine Matrix.one_apply_ne ?_
      rintro rfl
      exact lt_irrefl _ hij
end GlobalTheory.ParahoricLift
