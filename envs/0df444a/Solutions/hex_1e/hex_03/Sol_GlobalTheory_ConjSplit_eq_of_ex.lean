-- Prove2me | solution 1 for GlobalTheory.ConjSplit.eq_of_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:25:00.436926+00:00
-- url     : https://prove2.me/submissions/236ef161-38cf-429d-8cae-8d828171e0b6

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_e2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmEndomorphismCommConjugationStatement
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmCurveHomOfPureTypeVectorStatement
import Definitions.hex_5a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmEllipticCurveHomExistsPureTypeVectorStatement
import Definitions.hex_32.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsConjSplitPointLatticeLinearMap
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_3d.hex_9b.Thm_GlobalTheory_PureType_eq_zero_of_line
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ConjSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
  (F : FamilyUnif Xo σ ty) {i : Fin F.n} {P : (F.Di i).La →+ (Fin g → ℂ)} (hP : IsPeriod (F.Di i) ty P)
include hP
namespace GlobalTheory.ConjSplit
theorem _root_.solution {a b : (F.Di i).La} (h : ∀ z : ℂ, F.ex i P (z • P a) = F.ex i P (z • P b)) : a = b := by
  refine sub_eq_zero.1 (eq_zero_of_line hP fun z => (F.ex_ker i P hP _).1 ?_)
  have e' := F.ex_add i P hP (z • P (a - b)) (z • P b)
  rw [← smul_add, ← map_add, sub_add_cancel, h] at e'
  exact mul_eq_right.1 e'.symm
end GlobalTheory.ConjSplit
