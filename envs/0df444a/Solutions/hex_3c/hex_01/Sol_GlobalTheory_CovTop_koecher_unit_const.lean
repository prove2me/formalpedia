-- Prove2me | solution 1 for GlobalTheory.CovTop.koecher_unit_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:32:12.32042+00:00
-- url     : https://prove2.me/submissions/3fbe0e9a-52c9-46fd-b0cd-7e06cca1cbdf

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_9c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfNormConst
import Definitions.hex_63.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSmulIdemOfBdd
import Theorems.hex_be.hex_55.Thm_GlobalTheory_FlatLine_exists_eq_smul_idem_of_bdd
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_e2.hex_12.Thm_Formalism_L2_PjFree_goodEmb_goodOf
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_Pj_goodEmb_goodOf
import Theorems.hex_02.hex_bd.Thm_GlobalTheory_AllWt_mul_mem_suppOn
import Theorems.hex_82.hex_39.Thm_GlobalTheory_FlatLine_idem_mem_suppOn
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi wtOf cuspOn latOn normOn petOn GoodOn GoodW bergOn framesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CovTop
namespace GlobalTheory.CovTop
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → ∀ (D : D7) (T : Core D) (j : ℕ) (Y : Deep T j) (e : ℕ) (o : ℝ), Y.Good e o → 2 < Module.finrank ℚ D.host.E / 2 → ∀ (Z : Comp Y.d.Xo₂ Y.d.c₂) (g h : Rul Y.d.Xo₂ Y.d.c₂), g ∈ GlobalTheory.AllWt.secZ Y.d.Xo₂ Y.d.c₂ 0 → h ∈ GlobalTheory.AllWt.secZ Y.d.Xo₂ Y.d.c₂ 0 → GlobalTheory.FlatLine.idem Z * g = g → GlobalTheory.FlatLine.idem Z * h = h → g * h = GlobalTheory.FlatLine.idem Z → (∀ σ, GoodEmb Y.d.c₂ σ → ∃ C : ℝ, ∀ z ∈ framesOn (Y.U σ) Z, GlobalTheory.AllWt.homN (Y.U σ) (xiR D) 0 g z ≤ C ∧ GlobalTheory.AllWt.homN (Y.U σ) (xiR D) 0 h z ≤ C) → ∃ a : Y.d.c₂.F, g = a • GlobalTheory.FlatLine.idem Z := by
  intro _ D T j Y e o hY _ Z g h hg _ hgi _ _ hB
  have hσ := goodEmb_goodOf Y.d.c₂ Y.d.c₂.F.val.toRingHom
  obtain ⟨C, hC⟩ := hB _ hσ
  have hs : g ∈ GlobalTheory.AllWt.suppOn Z := by
    rw [← hgi, mul_comm]
    exact GlobalTheory.AllWt.mul_mem_suppOn _ (GlobalTheory.FlatLine.idem_mem_suppOn Z)
  exact GlobalTheory.FlatLine.exists_eq_smul_idem_of_bdd (Y.U _) hσ (hY.unf _ hσ) hY.geo hg hs (C := C) fun z hz => by
    have h1 := (hC z hz).1
    rwa [GlobalTheory.FlatLine.homN_zero] at h1
end GlobalTheory.CovTop
