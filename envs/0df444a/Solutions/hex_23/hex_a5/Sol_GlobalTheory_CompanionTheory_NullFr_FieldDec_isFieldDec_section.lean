-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NullFr.FieldDec.isFieldDec_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:34:14.624127+00:00
-- url     : https://prove2.me/submissions/c4da5b5d-b109-4605-bca0-c8499a6c1f7a

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_03.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompInfSingleInfSelf
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.FieldDec
open scoped TensorProduct
open NumberField IsDedekindDomain
variable {A k R : Type} [CommRing A] [CommRing R] (s : R →ₙ+* A) (c : A →+* R)
namespace GlobalTheory.CompanionTheory.NullFr.FieldDec
theorem _root_.solution (hcs : ∀ y, c (s y) = y) (hmul : ∀ y z, s y * z = s (y * c z)) {ι : Type} [Fintype ι]
    {g : ι → R} (hg : IsFieldDec (1 : R) g) : IsFieldDec (s 1) (fun i => s (g i)) := by
  have hss : ∀ y y', s y * s y' = s (y * y') := fun y y' => by rw [hmul, hcs]
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hss, (hg.field i).idem]
  · intro h
    exact (hg.field i).ne (by rw [← hcs (g i), h, map_zero])
  · intro x hx
    have hx0 : g i * c x ≠ 0 := fun h => hx (by rw [hmul, h, map_zero])
    obtain ⟨y, hy⟩ := (hg.field i).inv (c x) hx0
    refine ⟨s y, ?_⟩
    rw [hmul, hss, hy]
  · intro i j hij
    rw [hss, hg.orth i j hij, map_zero]
  · rw [← map_sum, hg.sum]
end GlobalTheory.CompanionTheory.NullFr.FieldDec
