-- Prove2me | solution 1 for GlobalTheory.FockQuot.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:05:16.615264+00:00
-- url     : https://prove2.me/submissions/c3910cdb-ce6c-459e-9eae-0f6f207c9d8c

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommute
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModule
import Theorems.hex_fd.hex_f7.Thm_GlobalTheory_FockQuot_mk_fockFirstAction_eq_trace_smul
import Theorems.hex_ee.hex_c3.Thm_GlobalTheory_FockQuot_nontrivial_of_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.FockQuot
variable (P Q R S : ℕ)
namespace GlobalTheory.FockQuot
theorem _root_.solution : ∀ (P Q R S : ℕ) (x t : ℚ), GlobalTheory.RealLift.HasForm P Q R S x →
    ∃ (M : Formalism.BasicNotions.TH.GKMod R S) (pr : Formalism.BasicNotions.TH.Pol P Q R S →ₗ[ℂ] M.V),
      GlobalTheory.RealLift.IsLift x t M pr ∧ Nontrivial M.V := by
  intro P Q R S x t ⟨l, hl, hlX⟩
  refine ⟨gkQ P Q R S x t, (rel P Q R S x).mkQ, ⟨Submodule.mkQ_surjective _, ?_, ?_⟩, ?_⟩
  · intro X f
    exact mk_fockFirstAction_eq_trace_smul P Q R S x X f
  · intro Y f
    show actQ P Q R S x t Y (Submodule.Quotient.mk f) = _
    rw [actQ_mk, fockSecondActionTraceShift_apply]
    rfl
  · exact nontrivial_of_form P Q R S x l hl hlX
end GlobalTheory.FockQuot
