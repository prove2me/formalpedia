-- Prove2me | solution 1 for GlobalTheory.T.abelian_cech_h1_trivial_bundle_rank_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:41:46.672277+00:00
-- url     : https://prove2.me/submissions/f1f3ae78-9114-4a0e-a657-01e5d177e217

import Mathlib
import Definitions.hex_78.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianCechH1TrivialBundleRankBound
import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_54.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateUnique
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_33.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianCechH1TrivialBundleRankBoundStatement
import Theorems.hex_b5.hex_1f.Thm_GlobalTheory_AbCoh_FDimField_cechLB_triv_finite_finrank_one_le
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LogKS Formalism.L2.Pj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (A : Over (Sp K)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ (κ : Type) [LinearOrder κ] [Fintype κ] (D : κ → A.left.Opens), (∀ i, IsAffineOpen (D i)) → ⨆ i, D i = ⊤ → Module.Finite K ((GlobalTheory.AbLaw.cechLB A.hom (LB.triv A.left) D).homology 1) ∧ Module.finrank K ((GlobalTheory.AbLaw.cechLB A.hom (LB.triv A.left) D).homology 1) ≤ g := by
  first | exact @GlobalTheory.AbCoh.FDimField.cechLB_triv_finite_finrank_one_le | exact GlobalTheory.AbCoh.FDimField.cechLB_triv_finite_finrank_one_le | (intros; apply GlobalTheory.AbCoh.FDimField.cechLB_triv_finite_finrank_one_le <;> assumption)
end _root_.GlobalTheory.T
