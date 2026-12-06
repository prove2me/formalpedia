-- Prove2me | solution 1 for GlobalTheory.CoverDS.hasTypes_of_hasParam_of_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:02:20.640614+00:00
-- url     : https://prove2.me/submissions/cf705511-2c37-4681-b033-366856d6a04f

import Mathlib
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_88.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDiscreteSeriesKTypesCoverOfFactorsThroughCoveStatement
import Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDiscreteSeriesKTypesOfSqrtDetTwistStatement
import Definitions.hex_a6.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDiscreteSeriesKTypesOfHasParamCover
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_18.hex_c3.Thm_GlobalTheory_RealPar_factors_twist_iff
import Theorems.hex_65.hex_98.Thm_GlobalTheory_RealPar_hasParam_half_iff
import Theorems.hex_a0.hex_4f.Thm_GlobalTheory_RealPar_hasParam_iff_factors
import Theorems.hex_e0.hex_49.Thm_GlobalTheory_RealPar_isParam_cases
import Theorems.hex_40.hex_f7.Thm_GlobalTheory_T_hasDiscreteSeriesKTypes_cover_of_factorsThroughCovering
import Theorems.hex_3d.hex_cb.Thm_GlobalTheory_T_hasDiscreteSeriesKTypes_of_sqrtDetTwist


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
open GlobalTheory GlobalTheory.CoverDS
namespace GlobalTheory.CoverDS
theorem _root_.solution : GlobalTheory.Dec.LowKMultOne → GlobalTheory.Dec.KTypesAbove → GlobalTheory.Dec.DSInfChar →
    ∀ (p q : ℕ), 1 ≤ p + q → ∀ (T : GrpData p q) (R : DSRep T) (lam : Ix p q → ℚ),
      IsParam lam → HasParam R lam → HasTypes R lam := by
  intro hL hK hD p q hpq T R lam hlam hR
  have hn : 0 < p + q := hpq
  obtain ⟨P, e, -, hB, hcase⟩ := isParam_cases hlam
  rcases hcase with rfl | rfl
  · obtain ⟨σ, hf, hds⟩ := (hasParam_iff_factors R hn P hB).1 hR
    exact GlobalTheory.T.hasDiscreteSeriesKTypes_cover_of_factorsThroughCovering hL hK hD p q (p + q) e P T R σ hB hf hds
  · obtain ⟨σ, hπ, hds⟩ := (hasParam_half_iff R hn P hB).1 hR
    have hf : Factors (Cover.twist R).U e σ := (factors_twist_iff R σ).2 hπ
    exact GlobalTheory.T.hasDiscreteSeriesKTypes_of_sqrtDetTwist p q T R (blockPar P e)
      (GlobalTheory.T.hasDiscreteSeriesKTypes_cover_of_factorsThroughCovering hL hK hD p q (p + q) e P T (Cover.twist R) σ hB hf hds)
end GlobalTheory.CoverDS
