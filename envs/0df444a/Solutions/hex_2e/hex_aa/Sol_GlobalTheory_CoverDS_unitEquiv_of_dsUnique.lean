-- Prove2me | solution 1 for GlobalTheory.CoverDS.unitEquiv_of_dsUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:28:38.546214+00:00
-- url     : https://prove2.me/submissions/61601685-12c8-4817-b462-473f81d44703

import Mathlib
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_eb.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoverDiscreteSeriesUnitarilyEquivOfSameParam
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_RealPar_BlockOrd_cov_mem
import Theorems.hex_65.hex_98.Thm_GlobalTheory_RealPar_hasParam_half_iff
import Theorems.hex_a0.hex_4f.Thm_GlobalTheory_RealPar_hasParam_iff_factors
import Theorems.hex_e0.hex_49.Thm_GlobalTheory_RealPar_isParam_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta Matrix GlobalTheory.RealPar GlobalTheory.CoverDS
open GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters (SignedPar IsDSPar)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsWtOn IsKTypeOf IsDS IsSqIntOn UJset)
noncomputable section
open GlobalTheory GlobalTheory.CoverDS
namespace GlobalTheory.CoverDS
theorem _root_.solution : GlobalTheory.Dec.DSUnique → ∀ (p q : ℕ), 1 ≤ p + q → ∀ (T : GrpData p q) (R R' : DSRep T) (lam : Ix p q → ℚ), IsParam lam → HasParam R lam → HasParam R' lam → UnitEquiv R R' := by
  intro hU p q hn T R R' lam hl hR hR'
  have h0 : 0 < p + q := hn
  obtain ⟨P, e, -, h, rfl | rfl⟩ := GlobalTheory.RealPar.isParam_cases hl
  · obtain ⟨σ, hσ, hP⟩ := (GlobalTheory.RealPar.hasParam_iff_factors R h0 P h).1 hR
    obtain ⟨σ', hσ', hP'⟩ := (GlobalTheory.RealPar.hasParam_iff_factors R' h0 P h).1 hR'
    obtain ⟨V, hV⟩ := hU (p + q) P.sgn P.lam R.U.H σ R'.U.H σ' P.hc hP hP'
    refine ⟨V, fun x v => ?_⟩
    rw [hσ x, hσ' x]
    exact hV _ (h.cov_mem T x) v
  · obtain ⟨σ, hσ, hP⟩ := (GlobalTheory.RealPar.hasParam_half_iff R h0 P h).1 hR
    obtain ⟨σ', hσ', hP'⟩ := (GlobalTheory.RealPar.hasParam_half_iff R' h0 P h).1 hR'
    obtain ⟨V, hV⟩ := hU (p + q) P.sgn P.lam R.U.H σ R'.U.H σ' P.hc hP hP'
    refine ⟨V, fun x v => ?_⟩
    rw [hσ x, hσ' x, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul]
    rw [hV _ (h.cov_mem T x) v]
end GlobalTheory.CoverDS
