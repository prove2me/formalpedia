-- Prove2me | Definitions.hex_0c.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLocGrowthA
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLocGrowthA
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T21:48:59.744025+00:00
-- url     : https://prove2.me/theorems/0c896e80-f87e-5101-9246-247bbccf83c5
-- title:
--   Bridge Loc Growth A
-- statement:
--   Definitions and structural lemmas for Bridge Loc Growth A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLocGrowthA.lean

import Definitions.hex_be.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfHasInfChar
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_0d.hex_34.Thm_Formalism_MainNotions_LeviCoordinates_ff_det_exp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b0.hex_44.Thm_Formalism_REAL_f1alg_exp_inUJ
import Theorems.hex_d7.hex_62.Thm_Formalism_REAL_matrix_exp_mul_exp_neg
import Theorems.hex_d7.hex_82.Thm_Formalism_REAL_matrix_exp_neg_mul_exp
import Theorems.hex_1f.hex_c5.Thm_Formalism_REAL_mem_cartanP_iff
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open Formalism.REAL Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLocGrowth
variable {n : ℕ}
abbrev q0 (ε : Fin n → Bool) : ℕ := min (pOf ε) (qOf ε)
def SUJ (ε : Fin n → Bool) : Subgroup (UJ ε) where
  carrier := {g | (toM g).det = 1}
  mul_mem' := by
    intro a b ha hb
    change (toM a * toM b).det = 1
    rw [Matrix.det_mul, show (toM a).det = 1 from ha, show (toM b).det = 1 from hb, one_mul]
  one_mem' := by
    change (1 : Matrix (Fin n) (Fin n) ℂ).det = 1
    exact Matrix.det_one
  inv_mem' := by
    intro a ha
    have ha' : (toM a).det = 1 := ha
    have hm : toM a⁻¹ * toM a = 1 := Units.inv_mul (a : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    change (toM a⁻¹).det = 1
    have h := congrArg Matrix.det hm
    rw [Matrix.det_mul, ha', mul_one, Matrix.det_one] at h
    exact h
theorem continuous_toM (ε : Fin n → Bool) : Continuous (fun g : UJ ε => toM g) :=
  Units.continuous_val.comp continuous_subtype_val
theorem isClosed_SUJ (ε : Fin n → Bool) : IsClosed (SUJ ε : Set (UJ ε)) :=
  isClosed_eq (continuous_toM ε).matrix_det continuous_const
instance instMeasurableSpaceSUJ (ε : Fin n → Bool) : MeasurableSpace (SUJ ε) := borel _
instance instBorelSpaceSUJ (ε : Fin n → Bool) : BorelSpace (SUJ ε) := ⟨rfl⟩
instance instLocallyCompactSUJ (ε : Fin n → Bool) : LocallyCompactSpace (SUJ ε) :=
  (isClosed_SUJ ε).isClosedEmbedding_subtypeVal.locallyCompactSpace
def KSU (ε : Fin n → Bool) : Subgroup (SUJ ε) := (KG ε).comap (SUJ ε).subtype
instance instCompactKSU (ε : Fin n → Bool) : CompactSpace (KSU ε) := by
  have hK : IsCompact (KG ε : Set (UJ ε)) := by
    have h := isCompact_range (continuous_subtype_val : Continuous (Subtype.val : KG ε → UJ ε))
    rwa [Subtype.range_coe] at h
  have h1 : IsCompact ((KG ε : Set (UJ ε)) ∩ SUJ ε) := hK.inter_right (isClosed_SUJ ε)
  have he : Topology.IsEmbedding (fun k : KSU ε => ((k : SUJ ε) : UJ ε)) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have himg : (fun k : KSU ε => ((k : SUJ ε) : UJ ε)) '' Set.univ = (KG ε : Set (UJ ε)) ∩ SUJ ε := by
    ext g
    constructor
    · rintro ⟨k, -, rfl⟩
      exact ⟨k.2, (k : SUJ ε).2⟩
    · rintro ⟨hk, hs⟩
      exact ⟨⟨⟨g, hs⟩, hk⟩, trivial, rfl⟩
  rw [← himg] at h1
  exact isCompact_univ_iff.mp (he.isInducing.isCompact_iff.mpr h1)
instance instMeasurableSpaceKSU (ε : Fin n → Bool) : MeasurableSpace (KSU ε) := borel _
instance instBorelSpaceKSU (ε : Fin n → Bool) : BorelSpace (KSU ε) := ⟨rfl⟩
def muKS (ε : Fin n → Bool) : Measure (KSU ε) := Measure.haarMeasure ⊤
def cartanH {m : ℕ} (ι κ : Fin m → Fin n) (t : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b => ∑ i, if (a = κ i ∧ b = ι i) ∨ (a = ι i ∧ b = κ i) then ((t i : ℝ) : ℂ) else 0
theorem cartanH_conjTranspose {m : ℕ} (ι κ : Fin m → Fin n) (t : Fin m → ℝ) :
    (cartanH ι κ t)ᴴ = cartanH ι κ t := by
  ext a b
  simp only [cartanH, conjTranspose_apply, of_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : (b = κ i ∧ a = ι i) ∨ (b = ι i ∧ a = κ i)
  · have h2 : (a = κ i ∧ b = ι i) ∨ (a = ι i ∧ b = κ i) := by
      rcases h1 with ⟨h, h'⟩ | ⟨h, h'⟩
      exacts [Or.inr ⟨h', h⟩, Or.inl ⟨h', h⟩]
    rw [if_pos h1, if_pos h2, Complex.star_def, Complex.conj_ofReal]
  · have h2 : ¬((a = κ i ∧ b = ι i) ∨ (a = ι i ∧ b = κ i)) := by
      rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      exacts [h1 (Or.inr ⟨h', h⟩), h1 (Or.inl ⟨h', h⟩)]
    rw [if_neg h1, if_neg h2, star_zero]
theorem cartanH_anti {m : ℕ} {ε : Fin n → Bool} {ι κ : Fin m → Fin n} (hs : ∀ i j, ε (ι i) ≠ ε (κ j))
    (t : Fin m → ℝ) : cartanH ι κ t * Jm ε = -(Jm ε * cartanH ι κ t) := by
  ext a b
  simp only [Jm, mul_diagonal, diagonal_mul, Matrix.neg_apply, cartanH, of_apply]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : (a = κ i ∧ b = ι i) ∨ (a = ι i ∧ b = κ i)
  · rw [if_pos h1]
    have hab : ε a ≠ ε b := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [fun h => hs i i h.symm, hs i i]
    rcases Bool.eq_false_or_eq_true (ε a) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (ε b) with hb | hb <;> simp [ha, hb] at hab ⊢
  · rw [if_neg h1]
    simp
theorem cartanH_inP {m : ℕ} {ε : Fin n → Bool} {ι κ : Fin m → Fin n} (hs : ∀ i j, ε (ι i) ≠ ε (κ j))
    (t : Fin m → ℝ) : inP ε (cartanH ι κ t) :=
  (mem_cartanP_iff ε _).2 ⟨cartanH_conjTranspose ι κ t, cartanH_anti hs t⟩
def cartanU (ε : Fin n → Bool) {m : ℕ} (ι κ : Fin m → Fin n) (hs : ∀ i j, ε (ι i) ≠ ε (κ j)) (t : Fin m → ℝ) :
    UJ ε :=
  ⟨⟨NormedSpace.exp (cartanH ι κ t), NormedSpace.exp (-cartanH ι κ t), matrix_exp_mul_exp_neg _,
    matrix_exp_neg_mul_exp _⟩, f1alg_exp_inUJ ε _ (cartanH_inP hs t).1⟩
def cartanA (ε : Fin n → Bool) {m : ℕ} (ι κ : Fin m → Fin n) (hs : ∀ i j, ε (ι i) ≠ ε (κ j)) (t : Fin m → ℝ) :
    SUJ ε :=
  ⟨cartanU ε ι κ hs t, Formalism.MainNotions.LeviCoordinates.ff_det_exp ε (cartanH_inP hs t)⟩
def aPlus (m : ℕ) : Set (Fin m → ℝ) := {t | (∀ i j, i ≤ j → t j ≤ t i) ∧ ∀ i, 0 ≤ t i}
def cartanDen (n m : ℕ) (t : Fin m → ℝ) : ℝ :=
  (∏ i, ∏ j, if i < j then (Real.sinh (t i - t j) * Real.sinh (t i + t j)) ^ 2 else 1) *
    ∏ i, (Real.sinh (2 * t i) * Real.sinh (t i) ^ (2 * (n - 2 * m)))
def CartanIntegrationFormula : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool), 1 ≤ q0 ε →
    ∃ (ι κ : Fin (q0 ε) → Fin n) (_ : Function.Injective ι) (_ : Function.Injective κ)
      (hs : ∀ i j, ε (ι i) ≠ ε (κ j)),
      ∀ μ : Measure (SUJ ε), μ.IsHaarMeasure → ∃ c : ℝ, 0 < c ∧
        ∀ F : SUJ ε → ℝ, Continuous F → HasCompactSupport F → (∀ g, 0 ≤ F g) →
          ∫⁻ g, ENNReal.ofReal (F g) ∂μ = ENNReal.ofReal c *
            ∫⁻ k₁ : KSU ε, ∫⁻ t in aPlus (q0 ε), ∫⁻ k₂ : KSU ε,
              ENNReal.ofReal (F ((k₁ : SUJ ε) * cartanA ε ι κ hs t * (k₂ : SUJ ε)) * cartanDen n (q0 ε) t)
                ∂muKS ε ∂volume ∂muKS ε
section Entries
variable {m : ℕ} {ε : Fin n → Bool} {ι κ : Fin m → Fin n}
end Entries
end Formalism.MainNotions.BridgeLocGrowth


