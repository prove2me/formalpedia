-- Prove2me | solution 1 for GlobalTheory.RatioPh1.ac_op_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:25:13.323071+00:00
-- url     : https://prove2.me/submissions/cc226d64-4ee4-4058-b350-9c2f9b37b371

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_3f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioFirstPartialLaw
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_86.hex_75.Thm_GlobalTheory_FrameBiextId_ac_val
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_a0.hex_e2.Thm_GlobalTheory_FrameBiextId_gen_val
import Theorems.hex_c0.hex_b1.Thm_GlobalTheory_FrameBiextId_op_val
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_fe.hex_70.Thm_GlobalTheory_FrameBiextId_sq_op
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatioPh1
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1 Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdPh
open GlobalTheory.FrameBiextId
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {V : Type} [CommRing V] {t : SAB H (Sp V)}
  {d n m : ℕ} {x x' : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G}
  {y : (jOG (𝟙 (Sp V)) d m n).left} {J : ((jOG (𝟙 (Sp V)) d m n).left ⟶ t.G.left) → t.PP.L.ι}
namespace GlobalTheory.RatioPh1
theorem _root_.solution {G G' : FGLaw V d} (φ φi : Q V d 1) (hi : comp1 φ.1 φi.1 = pt V (n := 1) d 0)
    (hl : ∀ i, G'.F i = transF G.F φ.1 φi.1 i) (u v : Q V d n) :
    ac φ (op (FQ G') u v) = op (FQ G) (ac φ u) (ac φ v) := by
  have h1 : FQ G' = ac φi (op (FQ G) (ac φ (gen 0)) (ac φ (gen 1))) := Subtype.ext (by
    simp only [ac_val, op_val, gen_val]; exact funext hl)
  have h2 : ac φ φi = gen 0 := Subtype.ext ((ac_val _ _).trans hi)
  have h3 : ∀ w : Q V d n, ac φ (ac φi w) = w := fun w => by
    have := congrArg (sq ![w]) h2
    rwa [sq_ac, sq_gen] at this
  have h4 : op (FQ G') u v = ac φi (op (FQ G) (ac φ u) (ac φ v)) := by
    have := congrArg (sq ![u, v]) h1
    rw [sq_ac, sq_op, sq_ac, sq_ac, sq_gen, sq_gen] at this
    exact this
  rw [h4, h3]
end GlobalTheory.RatioPh1
