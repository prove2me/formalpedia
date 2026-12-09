-- Prove2me | solution 1 for GlobalTheory.IntFam.TermLift.trF_prB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:41:49.332386+00:00
-- url     : https://prove2.me/submissions/912ae2db-ef82-4093-b114-3780e77d6ec5

import Mathlib
import Definitions.hex_d1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralCharts
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratorCorrespondencePullback
import Theorems.hex_e4.hex_ab.Thm_GlobalTheory_IntFam_TermLift_comp_padd
import Theorems.hex_66.hex_9a.Thm_GlobalTheory_IntFam_TermLift_comp_toUnit
import Theorems.hex_eb.hex_55.Thm_GlobalTheory_BXOf_comp_padd
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_67.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_H1_comp_padd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.UU Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IntFam
noncomputable section
open GlobalTheory GlobalTheory.IntFam GlobalTheory.IntFam.TermLift
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)
variable {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.IntFam.TermLift
theorem _root_.solution (mu : D.X) : DegPre.trF D F mu ≫ DegPre.prB D F = DegPre.prB D F ≫ trB D mu := by
  rw [DegPre.trF, lift_snd, comp_padd, Category.comp_id, comp_toUnit]
end GlobalTheory.IntFam.TermLift
