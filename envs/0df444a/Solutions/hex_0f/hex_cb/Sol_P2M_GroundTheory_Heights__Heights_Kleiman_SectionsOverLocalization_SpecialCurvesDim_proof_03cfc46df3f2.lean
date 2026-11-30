-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_proof_03cfc46df3f2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:47:09.804358+00:00
-- url     : https://prove2.me/submissions/5054c5af-7ebb-4d18-8983-34fdcd187047

import Mathlib
import Definitions.hex_00.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailLast
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
import Definitions.hex_08.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesDim
import Theorems.hex_e1.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_ratio_eq_div_f96ca149d1d5
import Theorems.hex_27.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_map_toENat_add_sub_b5f07e981315
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Arith_Abelian_Jacobian_ringKrullDim_eq_trdeg
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_f1.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelGenericPoint_genPt_ne_zero_9beb5a0d7538
import Theorems.hex_a6.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelGenericPoint_mIdealOver_genPt_ddee46354dc6
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_79.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_of_mem_adjoin_3bd4e718e9b6
import Theorems.hex_38.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_trdeg_eq_of_le_of_isAlgebraic_7e922378c8c5
import Theorems.hex_c1.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_trdeg_quotient_mIdealOver_c3180b9b5657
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
theorem _root_.solution : SpecialCurvesDim.Statement := by
  intro O _ _ _ K _ _ ι _ Ω _ _ _ _ y k₀ N e hy W hW hyW
  classical
  haveI := hW.isPrime
  choose c hc using hW.relevant
  have hwc : ∀ k, ModelGenericPoint.genPt W ⟨k, c k⟩ ≠ 0 := fun k =>
    (ModelGenericPoint.genPt_ne_zero W _).2 (hc k)
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := by
    intro k h
    apply hc k
    apply hyW
    have hX : (X ⟨k, c k⟩ : MvPolynomial (Σ k, ι k) O) ∈ mIdealOver O y := by
      show mConeMapOver O y (X _) = 0
      simp [mConeMapOver, h]
    have h' := Ideal.mem_map_of_mem (MvPolynomial.map (IsLocalRing.residue O)) hX
    rw [map_X] at h'
    exact h'
  set w := ModelGenericPoint.genPt W with hw_def
  set x' : Fin (N + 1) → FractionRing (NumbersDVR.MRing ι (IsLocalRing.ResidueField O) ⧸ W) :=
    IndefiniteRowSideFullHecke.Kleiman2.blockVec w k₀ ∘ e.symm
  set c' : Unit → Fin (N + 1) := fun _ => e (c k₀)
  have hxc' : ∀ k, IndefiniteRowSideFullHecke.Kleiman2.oneBlock x' ⟨k, c' k⟩ ≠ 0 := fun _ => by
    simpa [x', c', IndefiniteRowSideFullHecke.Kleiman2.oneBlock, IndefiniteRowSideFullHecke.Kleiman2.blockVec] using hwc k₀

  have hT₀ : Algebra.adjoin (IsLocalRing.ResidueField O)
      (Set.range fun l : ι k₀ => w ⟨k₀, l⟩ / w ⟨k₀, c k₀⟩) ≤
        chartRingOver (IsLocalRing.ResidueField O) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') c' := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    exact Algebra.subset_adjoin ⟨⟨(), e l⟩, by simp [x', c', IndefiniteRowSideFullHecke.Kleiman2.oneBlock, IndefiniteRowSideFullHecke.Kleiman2.blockVec]⟩
  have hle : chartRingOver (IsLocalRing.ResidueField O) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') c' ≤
      chartRingOver (IsLocalRing.ResidueField O) w c := by
    unfold chartRingOver
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨q, rfl⟩
    exact Algebra.subset_adjoin ⟨⟨k₀, e.symm q.2⟩, by simp [x', c', IndefiniteRowSideFullHecke.Kleiman2.oneBlock, IndefiniteRowSideFullHecke.Kleiman2.blockVec]⟩
  have halg : ∀ t ∈ chartRingOver (IsLocalRing.ResidueField O) w c,
      IsAlgebraic (chartRingOver (IsLocalRing.ResidueField O) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') c') t := by
    intro t ht
    refine isAlgebraic_of_mem_adjoin _ (fun t' ht' => ?_) ht
    obtain ⟨p, rfl⟩ := ht'
    obtain ⟨a, b, ha, hb, hb0, hab⟩ := exists_ratio_eq_div y k₀ hy W hyW c hyc hwc p
    refine ⟨Polynomial.C ⟨b, hT₀ hb⟩ * Polynomial.X - Polynomial.C ⟨a, hT₀ ha⟩, fun h0 => hb0 ?_, ?_⟩
    · have h1 := congrArg (fun P => Polynomial.coeff P 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h1
      simpa using congrArg Subtype.val h1
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show b * _ - a = 0
      rw [← hab]
      ring
  have htr := trdeg_eq_of_le_of_isAlgebraic hle halg

  have hWeq : W = mIdealOver (IsLocalRing.ResidueField O) w :=
    (ModelGenericPoint.mIdealOver_genPt W hW.multiHomog).symm
  have hW₀ : baseComap (IsLocalRing.ResidueField O) k₀ e W =
      mIdealOver (IsLocalRing.ResidueField O) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') := by
    have hcomp : (mConeMapOver (IsLocalRing.ResidueField O) w).comp
        (rename fun p : (Σ _ : Unit, Fin (N + 1)) => (⟨k₀, e.symm p.2⟩ : Σ k, ι k)) =
        ((rename (R := FractionRing (NumbersDVR.MRing ι (IsLocalRing.ResidueField O) ⧸ W))
          fun _ : Unit => k₀).restrictScalars (IsLocalRing.ResidueField O)).comp
          (mConeMapOver (IsLocalRing.ResidueField O) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x')) := by
      apply MvPolynomial.algHom_ext
      intro p
      simp [mConeMapOver, IndefiniteRowSideFullHecke.Kleiman2.oneBlock, IndefiniteRowSideFullHecke.Kleiman2.blockVec, x']
    have hinj : Function.Injective (rename (R := FractionRing (NumbersDVR.MRing ι (IsLocalRing.ResidueField O) ⧸ W))
        fun _ : Unit => k₀) := rename_injective _ (fun _ _ _ => rfl)
    ext f
    rw [baseComap, Ideal.mem_comap]
    conv_lhs => rw [hWeq]
    show mConeMapOver _ w _ = 0 ↔ mConeMapOver _ (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') f = 0
    rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply]
    exact map_eq_zero_iff _ hinj
  haveI : (mIdealOver (IsLocalRing.ResidueField O) w).IsPrime := RingHom.ker_isPrime _
  haveI : (mIdealOver (IsLocalRing.ResidueField O) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x')).IsPrime := RingHom.ker_isPrime _
  haveI : Algebra.FiniteType (IsLocalRing.ResidueField O)
      (MvPolynomial (Σ k, ι k) (IsLocalRing.ResidueField O) ⧸ mIdealOver (IsLocalRing.ResidueField O) w) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ _ _) (Ideal.Quotient.mkₐ_surjective _ _)
  haveI : Algebra.FiniteType (IsLocalRing.ResidueField O)
      (MvPolynomial (Σ _ : Unit, Fin (N + 1)) (IsLocalRing.ResidueField O) ⧸
        mIdealOver (IsLocalRing.ResidueField O) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x')) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ _ _) (Ideal.Quotient.mkₐ_surjective _ _)
  have h1 := trdeg_quotient_mIdealOver (F := IsLocalRing.ResidueField O) w c hwc
  have h2 := trdeg_quotient_mIdealOver (F := IsLocalRing.ResidueField O) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') c' hxc'
  rw [hW₀]
  conv_rhs => rw [hWeq]
  unfold relDim
  rw [GroundTheory.Arith.Abelian.Jacobian.ringKrullDim_eq_trdeg (IsLocalRing.ResidueField O),
    GroundTheory.Arith.Abelian.Jacobian.ringKrullDim_eq_trdeg (IsLocalRing.ResidueField O), h1, h2, htr,
    Fintype.card_unit]
  rw [map_toENat_add_sub, map_toENat_add_sub]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
