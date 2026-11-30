-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.isLineFn_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:02:39.042184+00:00
-- url     : https://prove2.me/submissions/351fc23e-5161-4637-901e-1f47c9758d38

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_f8.hex_dc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsLineFnZero
import Theorems.hex_af.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Fl_FlatModel_baseOf_eq
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
variable {U : Set (Xo.XF c)} {τ : E →+* ℂ} {φ : FrameFn Xo c} {a : c.F}
namespace GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
theorem _root_.solution (ha : a ≠ 0) (h : IsLineFn U τ φ) : IsLineFn U τ (scale a φ) where
  ne F _ β y v w hf := mul_ne_zero ((map_ne_zero _).2 ha) (h.ne F β y v w hf)
  chg F _ β y v w v' w' A B h1 h2 h3 h4 := by
    simp only [scale, _root_.mul_assoc, h.chg F β y v w v' w' A B h1 h2 h3 h4]
  nat F F' _ _ f β y v w y' v' w' h1 h2 h3 h4 := by
    have hb : baseOf y' = f.comp β := baseOf_eq (by
      rw [h2, Category.assoc, h1.1, ← Spec.map_comp]; rfl)
    simp only [scale, h.nat F F' f β y v w y' v' w' h1 h2 h3 h4, hb, baseOf_eq h1.1, map_mul, RingHom.comp_apply]
end GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
