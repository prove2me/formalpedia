-- Prove2me | solution 1 for GlobalTheory.StdUnn.Frame.adj_frm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:52:27.006275+00:00
-- url     : https://prove2.me/submissions/b86b4e03-a1de-4862-bc81-bd11c7b10112

import Mathlib
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_4c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockMatrixTwoByTwoFinStandardSkewMap
import Theorems.hex_f3.hex_65.Thm_GlobalTheory_StdUnn_Frame_block_matrix_map
import Theorems.hex_6d.hex_88.Thm_GlobalTheory_StdUnn_Frame_blockMatrixTwoByTwoFin_transpose
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_StdUnn_Frame_map_smul_hom
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.StdUnn GlobalTheory.StdUnn.Frame
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
variable {H K : Matrix (Fin n) (Fin n) R} {e e' t t' : R}
namespace GlobalTheory.StdUnn.Frame
theorem _root_.solution (c : R →+* R) (hK : (K.map c)ᵀ = K) (hct : c t = t') (hct' : c t' = t) :
    ((frm K e t t').map c)ᵀ = blk4 1 1 ((c e * t') • K) ((-(c e * t)) • K) := by
  unfold frm
  rw [block_matrix_map, blockMatrixTwoByTwoFin_transpose, map_smul_hom, map_smul_hom, Matrix.transpose_smul, Matrix.transpose_smul, hK,
    Matrix.map_one _ c.map_zero c.map_one, Matrix.transpose_one, map_neg, map_mul, map_mul, hct, hct']
end GlobalTheory.StdUnn.Frame
