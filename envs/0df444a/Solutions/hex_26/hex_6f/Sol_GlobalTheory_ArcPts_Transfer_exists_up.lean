-- Prove2me | solution 1 for GlobalTheory.ArcPts.Transfer.exists_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:38:31.999242+00:00
-- url     : https://prove2.me/submissions/7e8140bd-0279-43ae-af5a-6e24558d9c50

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Theorems.hex_c2.hex_39.Thm_GlobalTheory_ArcPts_Transfer_exists_secThrough_up
import Theorems.hex_59.hex_50.Thm_GlobalTheory_ArcPts_Transfer_zero_up
import Theorems.hex_86.hex_d6.Thm_GlobalTheory_ArcPts_Transfer_exists_frm_up
import Theorems.hex_d1.hex_b7.Thm_GlobalTheory_ArcPts_Transfer_fibIso_fst
import Theorems.hex_7c.hex_ad.Thm_GlobalTheory_ArcPts_Transfer_left_zero
import Theorems.hex_f4.hex_11.Thm_GlobalTheory_ArcPts_Transfer_hasVal_fib_iff
import Theorems.hex_a8.hex_e7.Thm_GlobalTheory_ArcPts_Transfer_rig_fib_iff
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPts GlobalTheory.ArcPts.Transfer
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts GlobalTheory.ConstFam GlobalTheory.FormalValue
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open MonObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {S S' : Scheme.{0}}
  {A : AnArc (𝓞 E)} {t : SAB H S} {t' : SAB H S'} {f : S' ⟶ S} {m : SABMap t' t f}
  {w : LB.Iso t'.PP.L (t.PP.L.pull m.φ)} {y' : Sp ℂ⸨X⸩ ⟶ S'}
namespace GlobalTheory.ArcPts.Transfer
theorem _root_.solution (hw : IsRigIso m.cm t'.PP t.PP w) (Φ' : GenPts A t' y') :
    ∃ Φ : GenPts A t (y' ≫ f), GenPts.Rel m w Φ' Φ := by
  have hψ : ∀ _ : Fin 1, pullback.fst t'.G.hom y' ≫ m.φ = (fibIso m y').hom ≫ pullback.fst t.G.hom (y' ≫ f) :=
    fun _ => fibIso_fst m y'
  let x : A.V → (Over.mk (y' ≫ f) ⟶ t.G) := fun v => pushPt m.cart.1.w (Φ'.x v)
  have hx : ∀ v, (Φ'.x v).left ≫ m.φ = (x v).left := fun v => rfl
  choose τ hτ hr using fun v => exists_frm_up hw.1 t.PP.isLB t'.PP.isLB (Φ'.frm v)
  choose sig hsig using fun j α th => exists_secThrough_up hw.1 t.PP.isLB t'.PP.isLB hψ (Φ'.sig j α th)
  refine ⟨⟨x, fun v v' => ?_, fun e v => ?_, τ, hτ, ?_, sig, fun j _ α th hth v => ?_, fun j _ s => ?_,
    fun j _ s hs i => ?_⟩, rfl, fun v => ⟨rfl, hr v⟩⟩
  · exact (congrArg (pushPt m.cart.1.w) (Φ'.add v v')).trans (map_mul (pushHom m.cart (Over.mk y')) _ _)
  · refine Over.OverMorphism.ext ?_
    rw [← hx, Φ'.lin, Over.comp_left, Over.comp_left, ← hx, Category.assoc, Category.assoc, m.act]
  · exact (rig_fib_iff m y' hw (hx 0) (left_zero Φ'.x Φ'.add) (hr 0)).1 Φ'.rig
  · exact (hasVal_fib_iff m y' (hsig j α th) (hx v) (hr v) _).1 (Φ'.val j α th hth v)
  · obtain ⟨a, ha⟩ := exists_secThrough hw.1 t.PP.isLB t'.PP.isLB hψ s
    obtain ⟨g, hg, hv⟩ := Φ'.span j a
    exact ⟨g, hg, fun v => (hasVal_fib_iff m y' ha (hx v) (hr v) _).1 (hv v)⟩
  · obtain ⟨a, ha⟩ := exists_secThrough hw.1 t.PP.isLB t'.PP.isLB hψ s
    exact zero_up t'.PP.isLB hψ ha
      (Φ'.sep j a fun v => (hasVal_fib_iff m y' ha (hx v) (hr v) _).2 (hs v)) i
end GlobalTheory.ArcPts.Transfer
