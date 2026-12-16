-- Prove2me | solution 1 for GlobalTheory.FinPl.SuppShift.inK_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:44:22.783637+00:00
-- url     : https://prove2.me/submissions/76361f2d-a647-49ff-9b6f-175ee52d00a5

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFlatMapVacuumAtGoodPlace
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_70.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeIndicatorOnSplitHalfEqHalfIndicator
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_a2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionSelfDualWittSplitAtPlaceStatement
import Definitions.hex_d3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeStabilizersFixWeilVacuumOnPlaceSeStatement
import Definitions.hex_e6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatMapSupportProof
import Theorems.hex_84.hex_17.Thm_GlobalTheory_FinPl_SuppShift_inv_diag
import Theorems.hex_9c.hex_37.Thm_GlobalTheory_FinPl_SuppShift_levi_mulVec_mem
import Theorems.hex_bb.hex_89.Thm_Formalism_FourierDecayAlt_P_BigCellDiagonalMap_inv_diag
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_a9.hex_0a.Thm_GlobalTheory_MixModel_mt_inv_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.SuppShift
variable {D : D7}
namespace GlobalTheory.FinPl.SuppShift
theorem _root_.solution {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {L : Lat S} {L₀ : Lat S₀} {v : Pl D}
    (hm : MonoAt d L L₀ v) {t : GL (Fin ρ) (AE D)} (ht : ∀ i j, i ≠ j → t.1 i j = 0) (hg : d.levi t ∈ grpAt S (· = v))
    (h1 : ∀ i, finPart D (t.1 i i) ∈ intAE D) (h2 : ∀ i, finPart D ((t⁻¹).1 i i) ∈ intAE D) :
    InK S L (· = v) (d.levi t) := by
  refine ⟨hg, fun y _ => ⟨levi_mulVec_mem d hm ht h1 h2, fun hy => ?_⟩⟩
  have h := levi_mulVec_mem d hm (inv_diag ht) h2 (by rwa [inv_inv]) hy
  rwa [Matrix.mulVec_mulVec, map_inv, mt_inv_mul, Matrix.one_mulVec] at h
end GlobalTheory.FinPl.SuppShift
