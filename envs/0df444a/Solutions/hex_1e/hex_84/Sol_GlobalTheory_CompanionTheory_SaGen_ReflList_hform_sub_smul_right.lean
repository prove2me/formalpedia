-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.ReflList.hform_sub_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:04:09.362581+00:00
-- url     : https://prove2.me/submissions/04b7ee3d-645d-457c-a571-5766337a0da3

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_5d.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflections
import Theorems.hex_a5.hex_a0.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_add_right
import Theorems.hex_87.hex_61.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.ReflList
open Formalism.UG (hform UJ cT)
variable {R : Type} [CommRing R] {M : ℕ} (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)
namespace GlobalTheory.CompanionTheory.SaGen.ReflList
theorem _root_.solution (s : R) (x y z : Fin M → R) :
    hform c Jm z (x - s • y) = hform c Jm z x - s * hform c Jm z y := by
  rw [sub_eq_add_neg, ← neg_smul, hform_add_right, hform_smul_right]
  ring
end GlobalTheory.CompanionTheory.SaGen.ReflList
