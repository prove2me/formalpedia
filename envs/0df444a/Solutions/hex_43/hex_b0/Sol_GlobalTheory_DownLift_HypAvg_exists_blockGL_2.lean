-- Prove2me | solution 2 for GlobalTheory.DownLift.HypAvg.exists_blockGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:47:55.579561+00:00
-- url     : https://prove2.me/submissions/ab85ad24-a680-4798-9215-d229ec213224

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_d8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExistStatement
import Definitions.hex_a4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersRamificationLevelPlaces
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_d8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentPrimeProjectionCorrespondence
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_d7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceAdjointMatrixIsCoordinateEquivariant
import Definitions.hex_12.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrameStatement
import Definitions.hex_3c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftBlockDiagReductionToFlagGroupStatement
import Definitions.hex_07.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MirabolicHyperplaneAverageSupportResidueGLStatement
import Definitions.hex_ba.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchrodingerHyperplaneAveragesVanish
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.HypAvg
namespace GlobalTheory.DownLift.HypAvg
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsLocalRing O] (r t n : ℕ) (hn : r + t = n) (M : Matrix (Fin r) (Fin r) O) (g₀ : GL (Fin r) (IsLocalRing.ResidueField O)), M.map (IsLocalRing.residue O) = (g₀ : Matrix (Fin r) (Fin r) (IsLocalRing.ResidueField O)) → ∃ h : GL (Fin n) O, (h : Matrix (Fin n) (Fin n) O) = (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin t) (Fin t) O)).submatrix (rowIx hn).symm (rowIx hn).symm := by
  intro O _ _ r t n hn M g₀ hM
  have hd : IsLocalRing.residue O M.det = (g₀ : Matrix (Fin r) (Fin r) (IsLocalRing.ResidueField O)).det := by
    rw [← hM, RingHom.map_det]; rfl
  have hdet : IsUnit ((Matrix.fromBlocks M 0 0 (1 : Matrix (Fin t) (Fin t) O)).submatrix (rowIx hn).symm
      (rowIx hn).symm).det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
      ← IsLocalRing.residue_ne_zero_iff_isUnit, hd, ← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.ne_zero _
  exact ⟨Matrix.nonsingInvUnit _ hdet, rfl⟩
end GlobalTheory.DownLift.HypAvg
