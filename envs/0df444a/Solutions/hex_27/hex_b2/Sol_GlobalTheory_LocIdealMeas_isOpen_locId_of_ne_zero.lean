-- Prove2me | solution 1 for GlobalTheory.LocIdealMeas.isOpen_locId_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:44:43.558527+00:00
-- url     : https://prove2.me/submissions/5bff9998-1f8b-4088-98d0-cc27dbdac2f9

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_7f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetIdelesInIdeal
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped nonZeroDivisors TensorProduct
open GlobalTheory GlobalTheory.LocIdealMeas
open GlobalTheory.LocIdeal
namespace GlobalTheory.LocIdealMeas
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : Pl F) {𝔞 : FractionalIdeal (𝓞 E)⁰ E} (h : 𝔞 ≠ 0) : IsOpen (locId v 𝔞 : Set (Fv F v ⊗[F] E)) := by
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : IsTopologicalRing (Fv F v ⊗[F] E) := GlobalTheory.Doubling.isTopologicalRing_tens
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ 𝔞, x ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h (FractionalIdeal.eq_zero_iff.2 hc)
  have key : ∀ z ∈ intLoc F E v, (1 : Fv F v) ⊗ₜ[F] x * z ∈ locId v 𝔞 := fun z hz => by
    refine intLoc_induction (p := fun z => (1 : Fv F v) ⊗ₜ[F] x * z ∈ locId v 𝔞) (fun a ha o => ?_) ?_ ?_ ?_ hz
    · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      refine tmul_mem_locId ha ?_
      have := (𝔞 : Submodule (𝓞 E) E).smul_mem o (show x ∈ (𝔞 : Submodule (𝓞 E) E) from hx)
      rw [Algebra.smul_def, mul_comm] at this
      exact this
    · rw [mul_zero]; exact zero_mem _
    · intro a b ha hb
      rw [mul_add]; exact add_mem ha hb
    · intro a ha
      rw [mul_neg]; exact neg_mem ha
  have hU : IsOpen ((fun z : Fv F v ⊗[F] E => (1 : Fv F v) ⊗ₜ[F] x⁻¹ * z) ⁻¹' (intLoc F E v : Set _)) :=
    (isCompact_isOpen_intLoc v).2.preimage (continuous_const_mul _)
  refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) (Filter.mem_of_superset (hU.mem_nhds ?_) fun z hz => ?_)
  · change (1 : Fv F v) ⊗ₜ[F] x⁻¹ * 0 ∈ intLoc F E v
    rw [mul_zero]; exact zero_mem _
  · have := key _ hz
    rwa [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ hx0,
      ← Algebra.TensorProduct.one_def, one_mul] at this
end GlobalTheory.LocIdealMeas
