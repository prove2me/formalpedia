-- Prove2me | Definitions.hex_db.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SpecialLinearMulApplyZeroZero
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_SpecialLinearMulApplyZeroZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:48:13.027804+00:00
-- url     : https://prove2.me/theorems/dbe4eca0-7ab6-5651-bc47-c7536a1e7f7e
-- title:
--   Special Linear Mul Apply Zero Zero
-- statement:
--   Definitions and structural lemmas for Special Linear Mul Apply Zero Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Theorems.hex_9f.hex_fa.Thm_CompanionTheory_D_gk_admitted_Gard_emb_toM
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open MeasureTheory Topology Set Filter CompanionTheory.D.gk.admitted.Gard
noncomputable section
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Gard
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Op
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [LocallyCompactSpace Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end Op
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)}
def GT (_ : IsLinRed G) (_ : IsClosed G) : Type := {g : Matrix (Fin n) (Fin n) ℂ // g ∈ G}
variable {hG : IsLinRed G} {hcl : IsClosed G}
def toM (x : GT hG hcl) : Matrix (Fin n) (Fin n) ℂ := x.1
theorem det_unit (x : GT hG hcl) : IsUnit (toM x).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (hG.isUnit _ x.2)
instance : Mul (GT hG hcl) := ⟨fun x y => ⟨x.1 * y.1, hG.mul_mem _ x.2 _ y.2⟩⟩
instance : One (GT hG hcl) := ⟨⟨1, hG.one_mem⟩⟩
instance : Inv (GT hG hcl) := ⟨fun x => ⟨x.1⁻¹, hG.inv_mem _ x.2⟩⟩
instance : Group (GT hG hcl) :=
  Group.ofLeftAxioms (fun x y z => Subtype.ext (Matrix.mul_assoc x.1 y.1 z.1))
    (fun x => Subtype.ext (Matrix.one_mul x.1))
    (fun x => Subtype.ext (Matrix.nonsing_inv_mul x.1 (det_unit x)))
instance : TopologicalSpace (GT hG hcl) := inferInstanceAs (TopologicalSpace {g // g ∈ G})
instance : T2Space (GT hG hcl) := inferInstanceAs (T2Space {g // g ∈ G})
instance : SecondCountableTopology (GT hG hcl) :=
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  inferInstanceAs (SecondCountableTopology {g // g ∈ G})
theorem emb_toM : IsClosedEmbedding (toM : GT hG hcl → Matrix (Fin n) (Fin n) ℂ) :=
  hcl.isClosedEmbedding_subtypeVal
instance : LocallyCompactSpace (GT hG hcl) :=
  haveI : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  emb_toM.locallyCompactSpace
instance : IsTopologicalGroup (GT hG hcl) where
  continuous_mul := by
    rw [emb_toM.isInducing.continuous_iff]
    exact (emb_toM.continuous.comp continuous_fst).mul (emb_toM.continuous.comp continuous_snd)
  continuous_inv := by
    rw [emb_toM.isInducing.continuous_iff]
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h1 : ContinuousAt (Inv.inv : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) (toM x) := by
      refine continuousAt_matrix_inv _ ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (det_unit x).ne_zero
    exact h1.comp emb_toM.continuous.continuousAt
instance : MeasurableSpace (GT hG hcl) := borel _
instance : BorelSpace (GT hG hcl) := ⟨rfl⟩
section ClosedNeeded
def gl1 : Set (Matrix (Fin 1) (Fin 1) ℂ) := {g | g 0 0 ≠ 0}
def phase (g : Matrix (Fin 1) (Fin 1) ℂ) : ℂ →L[ℂ] ℂ := (g 0 0 / (‖g 0 0‖ : ℂ)) • (1 : ℂ →L[ℂ] ℂ)
end ClosedNeeded
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Gard
end


