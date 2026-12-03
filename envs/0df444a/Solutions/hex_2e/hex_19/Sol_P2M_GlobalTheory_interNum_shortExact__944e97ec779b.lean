-- Prove2me | solution 1 for P2M_GlobalTheory_interNum_shortExact__944e97ec779b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:05:11.773736+00:00
-- url     : https://prove2.me/submissions/87f7adc6-a1bf-4438-9805-953062c5a4cd

import Mathlib
import Definitions.hex_47.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SumNegOnePowFinrankEqZero
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SubsingletonOfSheafPullback
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Theorems.hex_ba.hex_3e.Thm_GlobalTheory_chi_twist_shortExact
import Theorems.hex_db.hex_7a.Thm_GlobalTheory_interNum_def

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
open GlobalTheory
open CechPic
variable {X Y Z : Scheme.{0}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
  {ι κ : Type} [Fintype ι] [Fintype κ]
variable {F G : X.Modules} {L L' : ι → LB X} {M N A B : LB X}
variable {k}
variable {S : ShortComplex X.Modules}
namespace GlobalTheory
theorem _root_.solution (hS : S.ShortExact) (hL : ∀ i, (L i).IsLB)
    (h₁ : ∀ T, FiniteCoh k (twist S.X₁ (lbInvProd L T)))
    (h₃ : ∀ T, FiniteCoh k (twist S.X₃ (lbInvProd L T))) :
    interNum k S.X₂ L = interNum k S.X₁ L + interNum k S.X₃ L := by
  rw [interNum_def, interNum_def, interNum_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun T _ ↦ by
    rw [chi_twist_shortExact hS (isLB_lbInvProd hL T) (h₁ T) (h₃ T), mul_add]
end GlobalTheory
