-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_isAlgebraic_adjoin_4b1ff576080f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:59:06.583162+00:00
-- url     : https://prove2.me/submissions/3ad7d50c-ef47-42d1-bd3b-10285ae9aa9e

import Mathlib
import Definitions.hex_68.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestFurther
import Definitions.hex_ba.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RenameBaseHomogeneousComponent
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_60.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAlgebraicAdjoin
import Theorems.hex_72.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_phi_apply_ef7654e29443
import Theorems.hex_1f.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_baseRen_X_cdc09f317d1c
import Theorems.hex_ef.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_baseRen_C_66e405d03b27
import Theorems.hex_fb.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_map_eq_zero_iff_b63852e89560
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RatioDim
attribute [local instance] graphIdxFintype
variable {k : Type} [Field k] {N m : ℕ}
variable (W : Ideal (NumbersDVR.MRing (graphIdx N m) k))
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RatioDim
theorem _root_.solution [W.IsPrime] (j : Fin m)
    (hrat : ∀ b : Fin m, ∃ f g : Kleiman.Poly k N, baseRen k N m g ∉ W ∧
      baseRen k N m g * X ⟨Sum.inr (), b⟩ - baseRen k N m f * X ⟨Sum.inr (), j⟩ ∈ W) :
    Algebra.IsAlgebraic (Algebra.adjoin (phi W).range (Set.range fun _ : Unit => eta W j))
      (FractionRing (NumbersDVR.MRing (graphIdx N m) k ⧸ W)) := by
  set R := NumbersDVR.MRing (graphIdx N m) k ⧸ W
  set L := FractionRing R
  set T := Algebra.adjoin (phi W).range (Set.range fun _ : Unit => eta W j)
  have hT : ∀ x ∈ T, IsAlgebraic T x := fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : T)
  have hA : ∀ f, phi W f ∈ T := fun f => T.algebraMap_mem (⟨phi W f, f, rfl⟩ : (phi W).range)
  have hη : eta W j ∈ T := Algebra.subset_adjoin ⟨(), rfl⟩
  have hbase : ∀ a : Fin (N + 1), IsAlgebraic T (algebraMap R L (Ideal.Quotient.mk W (X ⟨Sum.inl (), a⟩))) := by
    intro a
    refine hT _ ?_
    have := hA (X a)
    rwa [phi_apply, baseRen_X] at this
  have hvar : ∀ v, IsAlgebraic T (algebraMap R L (Ideal.Quotient.mk W (X v))) := by
    rintro ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, i⟩
    · exact hbase i
    · obtain ⟨f, g, hg, hfg⟩ := hrat i
      have hg0 : phi W g ≠ 0 := by
        rw [phi_apply, Ne, map_eq_zero_iff]
        exact hg
      have hrel := (map_eq_zero_iff W _).2 hfg
      simp only [map_sub, map_mul] at hrel
      have e : algebraMap R L (Ideal.Quotient.mk W (X ⟨Sum.inr (), i⟩)) = phi W f * eta W j / phi W g := by
        rw [eq_div_iff hg0, phi_apply, phi_apply]
        linear_combination hrel
      rw [e, div_eq_mul_inv]
      exact (hT _ (T.mul_mem (hA f) hη)).mul (IsAlgebraic.inv_iff.mpr (hT _ (hA g)))
  have hR : ∀ r : R, IsAlgebraic T (algebraMap R L r) := by
    intro r
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction F using MvPolynomial.induction_on with
    | C c =>
      refine hT _ ?_
      have := hA (C c)
      rwa [phi_apply, baseRen_C] at this
    | add f g hf hg => rw [map_add, map_add]; exact hf.add hg
    | mul_X f v hf => rw [map_mul, map_mul]; exact hf.mul (hvar v)
  refine ⟨fun x => ?_⟩
  obtain ⟨a, d, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [div_eq_mul_inv]
  exact (hR a).mul (IsAlgebraic.inv_iff.mpr (hR d))
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RatioDim
