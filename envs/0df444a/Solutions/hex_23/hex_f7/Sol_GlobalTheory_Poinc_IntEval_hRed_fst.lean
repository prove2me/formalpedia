-- Prove2me | solution 1 for GlobalTheory.Poinc.IntEval.hRed_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:43:00.973562+00:00
-- url     : https://prove2.me/submissions/fa033829-222e-4463-8b34-24f9e9d2c0e2

import Mathlib
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTheta
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_04.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HRedFst
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.IntEval
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {G : Over (Sp R)}
namespace GlobalTheory.Poinc.IntEval
theorem _root_.solution (h : 𝟙_ (Over (Sp R)) ⟶ G) (e : ℕ) : hRed I h e ≫ fGl I G e = thick R I e ≫ h.left :=
  pullback.lift_fst _ _ _
end GlobalTheory.Poinc.IntEval
