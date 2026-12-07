-- Prove2me | solution 1 for GlobalTheory.T.exists_irreducible_algebraicWeight_subrep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:39.9401+00:00
-- url     : https://prove2.me/submissions/331ddc9a-9f1a-4af6-83c7-1ce2c6047447

import Mathlib
import Definitions.hex_50.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleAlgebraicWeightSubrep
import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_90.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonzeroMatrixIntertwinerDescendsToSubfieldStatement
import Definitions.hex_4f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicWeightDominantIsoExistsStatement
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotypicFactorOfIsIrreduciblePiFiniteGroups
import Definitions.hex_18.hex_d1.Def_Formalism_LocalToGlobal_Columns_MtAdWt
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisConjDefiniteFormsSemilinearEquiv
import Definitions.hex_dc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleAlgebraicWeightSubrepStatement
import Theorems.hex_b0.hex_4f.Thm_GlobalTheory_AlgSubrep_exists_irreducible_algWt
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK)
open Formalism.AUTREP (GAf)
open GlobalTheory.FormInner (frameEquiv)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [Nontrivial V] (ρ : Representation ℂ (ReciprocityTheory.Aut.GQ L n) V), Formalism.AUTREP.IsAlgWeight L n ρ → ∃ (a : NG.AlgWt L n) (j : a.W →ₗ[ℂ] V), Function.Injective j ∧ ∀ γ x, j (a.ρ γ x) = ρ γ (j x) := by
  first | exact @GlobalTheory.AlgSubrep.exists_irreducible_algWt | exact GlobalTheory.AlgSubrep.exists_irreducible_algWt | (intros; apply GlobalTheory.AlgSubrep.exists_irreducible_algWt <;> assumption)
end _root_.GlobalTheory.T
