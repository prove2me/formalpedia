-- Prove2me | solution 1 for GlobalTheory.EigWhole.Assemble.induced_adlD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T07:05:50.453921+00:00
-- url     : https://prove2.me/submissions/92c5070c-da2e-4de8-8fd8-0c734712f009

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedNeg
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
import Definitions.hex_55.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedMetricArithmeticFunctionShiftStatement
import Definitions.hex_2e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeFlagWholeSymbolMultiple
import Definitions.hex_e0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamModelOfHypotheses
import Theorems.hex_a9.hex_11.Thm_GlobalTheory_EigWhole_Assemble_fam_par
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_e8.hex_d3.Thm_GlobalTheory_CombInd_DualComb_induced_neg
import Theorems.hex_d8.hex_84.Thm_GlobalTheory_CoverNorm_Norms_dual
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_fa.hex_fa.Thm_GlobalTheory_Mean4O_Setup_CoreWith_hm_eq
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual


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
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ConstLat GlobalTheory.ArInt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Published
open GlobalTheory.ShFam.Pad.LieGen
open scoped Classical
open GlobalTheory GlobalTheory.EigWhole GlobalTheory.EigWhole.Assemble
variable {D : D7} (O : Setup D)
namespace GlobalTheory.EigWhole.Assemble
theorem _root_.solution (hO : O.Core) (T : Finset ℕ) (R : ℝ) (c : O.s.Comp) (M : GlobalTheory.TrueGeo.Model (O.var c))
    (L : Var O → HermLB M.p) (m : ℕ+) (hI : ∀ i, (adlOf (O.Φ.C c) (O.met.hm c) (fam O T R i)).Induced M (L i) m 0) (i) :
    (adlD O T R c i).Induced M (Sum.elim L (fun i => (L i).dual) i) m 0 := by
  obtain ⟨x, P, hW⟩ := hO
  rcases i with i | i
  · exact hI i
  · have h := hI i
    unfold adlD
    rw [hW.hm_eq] at h ⊢
    exact GlobalTheory.CombInd.DualComb.induced_neg D O.A O.N O.j O.S O.κ O.s x O.Φ c M m R _ _ (fam_par O T R i) h
end GlobalTheory.EigWhole.Assemble
