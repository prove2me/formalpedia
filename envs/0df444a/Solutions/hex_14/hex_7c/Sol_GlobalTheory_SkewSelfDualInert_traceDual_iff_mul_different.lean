-- Prove2me | solution 1 for GlobalTheory.SkewSelfDualInert.traceDual_iff_mul_different
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:40:37.735077+00:00
-- url     : https://prove2.me/submissions/5ea6c1dd-75ae-4275-8596-bffc068e7298

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_24.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerAddConjEqOneUnramifiedCm
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_0f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewScalarSelfDualAtPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5e.hex_00.Thm_Formalism_L2_DIV_LiftTest_mem_one_iff
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_93.hex_84.Thm_GlobalTheory_TauLat_mem_one_iff
import Theorems.hex_97.hex_d6.Thm_GlobalTheory_WittLow_mem_dual
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SkewSelfDualInert
open Formalism.UG
open scoped nonZeroDivisors
namespace GlobalTheory.SkewSelfDualInert
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (z : E),
    (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * z))) ↔
      ∀ d ∈ differentIdeal ℤ (𝓞 E), IsIntegral ℤ ((d : E) * z) := by
  intro E _ _ z
  have hD := coeIdeal_differentIdeal ℤ ℚ E (𝓞 E)
  have h1 : (1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := one_ne_zero
  have hdual0 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ h1
  have hint : ∀ q : ℚ, IsIntegral ℤ q ↔ q ∈ (algebraMap ℤ ℚ).range := fun q => IsIntegrallyClosed.isIntegral_iff
  have hintE : ∀ e : E, IsIntegral ℤ e ↔ e ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) := fun e =>
    ⟨fun h => FractionalIdeal.mem_one_iff _ |>.2 ⟨⟨e, h⟩, rfl⟩, fun h => by
      obtain ⟨x, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 h; exact x.isIntegral_coe⟩
  have hmem : z ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) ↔
      ∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * z)) := by
    rw [FractionalIdeal.mem_dual h1]
    constructor
    · intro h o
      rw [hint, mul_comm]
      exact h _ ((FractionalIdeal.mem_one_iff _).2 ⟨o, rfl⟩)
    · intro h a ha
      obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
      rw [Algebra.traceForm_apply, ← hint, mul_comm]
      exact h o
  rw [← hmem]
  constructor
  · intro hz d hd
    rw [hintE]
    have hd' : (d : E) ∈ ((differentIdeal ℤ (𝓞 E) : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) :=
      (FractionalIdeal.mem_coeIdeal _).2 ⟨d, hd, rfl⟩
    rw [hD] at hd'
    have := FractionalIdeal.mul_mem_mul hd' hz
    rwa [inv_mul_cancel₀ hdual0] at this
  · intro h
    have : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) =
        (((differentIdeal ℤ (𝓞 E) : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := by rw [hD, inv_inv]
    rw [this, FractionalIdeal.mem_inv_iff (by rw [hD]; exact inv_ne_zero hdual0)]
    intro y hy
    obtain ⟨d, hd, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hy
    rw [mul_comm, ← hintE]
    exact h d hd
end GlobalTheory.SkewSelfDualInert
