-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisUnfold.Lattice.tsum_setIntegral_sub_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:03:02.133873+00:00
-- url     : https://prove2.me/submissions/fc8c5fd1-4441-45cc-8688-56021d1616e1

import Mathlib
import Definitions.hex_af.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColJoinColLColR
import Definitions.hex_78.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodizationIntegralUnfolding
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_3e.hex_57.Thm_GlobalTheory_WeilM_IsQuad_algebraMap_injective
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisUnfold GlobalTheory.CompanionTheory.EisUnfold.Lattice
namespace GlobalTheory.CompanionTheory.EisUnfold.Lattice
theorem _root_.solution : ∀ (D : D7) (m r : ℕ) (μr : Measure (Mx D m r)) (𝓕r : Set (Mx D m r)), IsCovolOne (ratMx D m r) μr 𝓕r →
    ∀ f : Mx D m r → ℂ, Continuous f → ∀ B : ℝ≥0, (∀ y, ∑' p : Matrix (Fin m) (Fin r) D.host.E, ‖f (y - rat p)‖ₑ ≤ B) →
      Integrable f μr ∧ ∑' p : Matrix (Fin m) (Fin r) D.host.E, ∫ y in 𝓕r, f (y - rat p) ∂μr = ∫ t, f t ∂μr := by
  intro D m r μr 𝓕r h f hf B hB
  obtain ⟨hHaar, hFD, hvol⟩ := h
  haveI := hHaar
  haveI : BorelSpace (Mx D m r) := ⟨rfl⟩
  haveI : Countable D.host.E :=
    Countable.of_equiv _ (Module.finBasis ℚ D.host.E).equivFun.toEquiv.symm
  haveI : Countable (Matrix (Fin m) (Fin r) D.host.E) :=
    inferInstanceAs (Countable (Fin m → Fin r → D.host.E))
  have hinc : Function.Injective (Formalism.L2.Theta.incA D) := by
    have h0 : Function.Injective (algebraMap ↥D.host.F (AF ↥D.host.F)) :=
      NumberField.AdeleRing.algebraMap_injective _ _
    exact Algebra.TensorProduct.includeRight_injective h0
  have hmem : ∀ p : Matrix (Fin m) (Fin r) D.host.E, rat p ∈ ratMx D m r :=
    fun p => AddMonoidHom.mem_range.mpr ⟨p, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Matrix (Fin m) (Fin r) D.host.E ≃ ratMx D m r,
      ∀ p, ((e p : ratMx D m r) : Mx D m r) = rat p := by
    refine ⟨Equiv.ofBijective (fun p => ⟨rat p, hmem p⟩) ⟨fun p q hpq => ?_, fun g => ?_⟩, fun p => rfl⟩
    · have h2 : p.map (Formalism.L2.Theta.incA D) = q.map (Formalism.L2.Theta.incA D) :=
        congrArg Subtype.val hpq
      exact Matrix.map_injective hinc h2
    · obtain ⟨p, hp⟩ := AddMonoidHom.mem_range.mp g.2
      exact ⟨p, Subtype.ext hp⟩
  haveI : Countable (ratMx D m r) := Countable.of_equiv _ e
  haveI : VAddInvariantMeasure (ratMx D m r) (Mx D m r) μr :=
    ⟨fun c s _ => measure_preimage_add μr (c : Mx D m r) s⟩
  have hv : ∀ (p : Matrix (Fin m) (Fin r) D.host.E) (x : Mx D m r), -(e p) +ᵥ x = x - rat p := by
    intro p x
    change ((-(e p) : ratMx D m r) : Mx D m r) + x = x - rat p
    rw [AddSubgroup.coe_neg, he]
    exact neg_add_eq_sub (rat p) x
  have hmeas : ∀ p : Matrix (Fin m) (Fin r) D.host.E, Measurable (fun x => ‖f (x - rat p)‖ₑ) :=
    fun p => (hf.comp (continuous_id.sub continuous_const)).measurable.enorm
  have hlin : ∫⁻ x, ‖f x‖ₑ ∂μr ≤ B := by
    rw [hFD.lintegral_eq_tsum', ← e.tsum_eq]
    simp_rw [hv]
    rw [← lintegral_tsum (fun p => (hmeas p).aemeasurable)]
    calc ∫⁻ x in 𝓕r, ∑' p, ‖f (x - rat p)‖ₑ ∂μr ≤ ∫⁻ _ in 𝓕r, (B : ℝ≥0∞) ∂μr :=
          lintegral_mono fun x => hB x
      _ = B := by rw [lintegral_const, Measure.restrict_apply_univ, hvol, mul_one]
  have hint : Integrable f μr := ⟨hf.aestronglyMeasurable, lt_of_le_of_lt hlin ENNReal.coe_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [hFD.integral_eq_tsum' f hint, ← e.tsum_eq]
  simp_rw [hv]
end GlobalTheory.CompanionTheory.EisUnfold.Lattice
