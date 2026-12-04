-- Prove2me | solution 1 for GlobalTheory.LieHt.SemiFibConj.conjInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:44.316798+00:00
-- url     : https://prove2.me/submissions/934d2d69-0b84-45e9-8ec2-d45629fc9c87

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_a8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraMetricConjEmbeddingEqConj
import Definitions.hex_89.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFamilyConjInvariant
import Theorems.hex_6e.hex_ad.Thm_GlobalTheory_LieHt_SemiFibConj_single_conj
import Theorems.hex_15.hex_19.Thm_GlobalTheory_CM_LieMetricConj_form_conj_of_single
import Theorems.hex_a3.hex_98.Thm_GlobalTheory_CM_LieMetricConj_single_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.ArchMetricCompare GlobalTheory.LieHt
open scoped ComplexOrder
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LieHt GlobalTheory.LieHt.SemiFibConj
open GlobalTheory.ConjUnif GlobalTheory.CM.LieMetricConj
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.LieHt.SemiFibConj
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (F : SemiFib K) (h : HermFam K (Fin F.P₀.g → K)),
    F.IsHerm h → GlobalTheory.Published.ConjInv h :=
  fun _ _ _ F h H σ a b => form_conj_of_single h σ (single_conj F h H σ) a b
end GlobalTheory.LieHt.SemiFibConj
