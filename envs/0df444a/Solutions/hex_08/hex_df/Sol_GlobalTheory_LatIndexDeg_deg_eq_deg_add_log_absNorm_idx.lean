-- Prove2me | solution 1 for GlobalTheory.LatIndexDeg.deg_eq_deg_add_log_absNorm_idx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:06:13.666087+00:00
-- url     : https://prove2.me/submissions/894a573c-f34b-4d3f-bf67-a3768b126f9e

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_e4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetIdealSelfDualLatticeAndInterStandard
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGramOneZero
import Definitions.hex_00.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDegreeEqSublatticeDegreeAddLogIndex
import Theorems.hex_40.hex_f8.Thm_GlobalTheory_LatIndexDeg_span_eq_of_latRank_eq
import Theorems.hex_71.hex_cf.Thm_P2M_GlobalTheory_LatIndexDeg_fg_of_le_fg__cd24a4ecd562
import Theorems.hex_15.hex_3f.Thm_GlobalTheory_LatIndexDeg_relIndex_eq_absNorm_idx
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_95.hex_b9.Thm_ReciprocityTheory_GeometryOfNumbersTheory_deg_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatIndexDeg
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM
namespace GlobalTheory.LatIndexDeg
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : HermFam K V) (m : ℕ) (L N : Submodule (𝓞 K) V), N ≤ L → L.FG → latRank K L = m → latRank K N = m → idx K m L N ≠ ⊥ ∧ deg h L = deg h N + Real.log (Ideal.absNorm (idx K m L N)) / Module.finrank ℚ K := by
  intro K V _ _ _ _ _ _ _ h m L N hNL hL hrL hrN
  obtain ⟨hne, hidx⟩ := relIndex_eq_absNorm_idx hNL hL hrL hrN
  refine ⟨hne, ?_⟩
  have hN : N.FG := fg_of_le_fg' hNL hL
  have hspan : (L : Set V) ⊆ Submodule.span K (N : Set V) := by
    rw [span_eq_of_latRank_eq hNL (hrL.trans hrN.symm)]
    exact Submodule.subset_span
  rw [deg_of_le h hN hL hNL hspan, hidx]
  ring
end GlobalTheory.LatIndexDeg
