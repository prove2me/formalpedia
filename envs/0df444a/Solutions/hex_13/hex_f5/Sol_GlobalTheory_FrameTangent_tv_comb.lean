-- Prove2me | solution 1 for GlobalTheory.FrameTangent.tv_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:16:31.378572+00:00
-- url     : https://prove2.me/submissions/7cd1ff7b-8542-44fa-a9c2-71013d378bf4

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_92.hex_8e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanAlg
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Theorems.hex_f2.hex_51.Thm_GlobalTheory_FrameTangent_tv_sum
import Theorems.hex_96.hex_86.Thm_GlobalTheory_FrameTangent_tv_smul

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
open GlobalTheory GlobalTheory.FrameTangent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) (G : Over X0) [GrpObj G] [IsCommMonObj G]
variable {x0 G}
namespace GlobalTheory.FrameTangent
theorem _root_.solution {κ : Type} [Fintype κ] (v : κ → TanM x0 G) (a : κ → S) :
    tv (∑ k, a k • v k) = ∏ k, smT x0 (a k) (tv (v k)) := by
  rw [tv_sum]
  exact Finset.prod_congr rfl fun k _ => tv_smul _ _
end GlobalTheory.FrameTangent
