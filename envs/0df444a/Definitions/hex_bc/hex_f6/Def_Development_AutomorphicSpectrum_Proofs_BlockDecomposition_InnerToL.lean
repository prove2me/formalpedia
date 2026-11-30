-- Prove2me | Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:56:05.632087+00:00
-- url     : https://prove2.me/theorems/bcf64d4c-2cb9-4e01-a2b5-881cb2171de3
-- title:
--   Inner To L
-- statement:
--   Definitions and structural lemmas for Inner To L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerToL.lean

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
namespace GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
section Ops
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
def Ld (X : Mat n) (f : Mat n → V) : Mat n → V := fun g => fderiv ℝ f g (X * g)
def Lw (w : List (Bool × Fin n × Fin n)) (f : Mat n → V) : Mat n → V :=
  w.foldr (fun p h => Ld (bs p) h) f
@[simp] theorem Lw_nil (f : Mat n → V) : Lw [] f = f := rfl
def transl (x : G n) (f : Mat n → V) : Mat n → V := fun g => f ((x⁻¹ : G n).val * g)
def Ac (c : ℝ) (f : Mat n → V) : Mat n → V := (c : ℂ) • f - Om f
end Ops
def DS (E : KMod n) : Submodule ℂ (Mat n → E.V) where
  carrier := {f | f ∈ CE E ∧ Cpt f}
  add_mem' := by
    rintro f h ⟨⟨hf, hf'⟩, R, hR⟩ ⟨⟨hh, hh'⟩, S, hS⟩
    refine ⟨⟨hf.add hh, fun g hg k => ?_⟩, max R S, fun y hy hl => ?_⟩
    · simp [hf' g hg k, hh' g hg k]
    · simp [hR y hy (lt_of_le_of_lt (le_max_left _ _) hl), hS y hy (lt_of_le_of_lt (le_max_right _ _) hl)]
  zero_mem' := by
    refine ⟨⟨contDiffOn_const, fun g _ k => ?_⟩, 0, fun y _ _ => rfl⟩
    simp
  smul_mem' := by
    rintro a f ⟨⟨hf, hf'⟩, R, hR⟩
    refine ⟨⟨contDiffOn_const.smul hf, fun g hg k => ?_⟩, R, fun y hy hl => ?_⟩
    · simp [hf' g hg k]
    · simp [hR y hy hl]
section L2
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [MeasurableSpace (G n)]
def toL (μ : Measure (G n)) (f : Mat n → V) : Lp V 2 μ :=
  open Classical in if h : MemLp (fun y : G n => f y.val) 2 μ then h.toLp _ else 0
def IsRep (μ : Measure (G n)) (b : Mat n → V) (y : Lp V 2 μ) : Prop :=
  (y : G n → V) =ᵐ[μ] fun g => b g.val
variable [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
def LT (x : G n) : Lp V 2 μ →L[ℂ] Lp V 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun g : G n => x⁻¹ * g) (measurePreserving_mul_left μ x⁻¹)).toContinuousLinearMap
def RK [μ.IsMulRightInvariant] (E : KMod n) (k : Matrix.unitaryGroup (Fin n) ℂ) : Lp E.V 2 μ →L[ℂ] Lp E.V 2 μ :=
  (ContinuousLinearMap.compLpL 2 μ (E.ρ k)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (fun g : G n => g * (Unitary.toUnits k : G n))
      (measurePreserving_mul_right μ (Unitary.toUnits k : G n))).toContinuousLinearMap
end L2
end GlobalTheory.CompanionTheory.WaveCp


