-- Prove2me | solution 1 for GlobalTheory.ThetaFrameCompare.genMatch_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:40:55.005488+00:00
-- url     : https://prove2.me/submissions/29d62e01-bf0a-43b8-bbd9-4a288d3dab1a

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaFramePullback
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
import Theorems.hex_63.hex_59.Thm_GlobalTheory_ThetaFrameCompare_appLE_resG_top
import Theorems.hex_46.hex_71.Thm_GlobalTheory_ThetaFrameCompare_appTop_appTop
import Theorems.hex_3c.hex_85.Thm_P2M_GlobalTheory_ThetaFrameCompare_spMap_appTop_to__4b85194f618a
import Theorems.hex_c1.hex_dc.Thm_GlobalTheory_ThetaFrameCompare_isoMaps_mulSec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ThetaFrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.ThetaFramePullback
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {T : CDVR} {x : Sp T.Fr ⟶ Xo.X} {G : SAB H (Sp T.V)}
namespace GlobalTheory.ThetaFrameCompare
theorem _root_.solution {t' : SAB H (Sp T.Fr)} {m₁ : SABMap t' Xo.univ.t x}
    {m₂ : SABMap t' G (spMap (algebraMap T.V T.Fr))} {θ θ' : LB.Sec G.PP.L} {s : LB.Sec (PPx x)}
    (h : GenMatch m₁ m₂ θ s) (a : T.V)
    (ha : ∀ i, θ'.f i = resG G.G.left le_top (G.G.hom.appTop.hom (toΓ T.V a)) * θ.f i) :
    GenMatch m₁ m₂ θ' (scalSec x (algebraMap T.V T.Fr a) s) := by
  obtain ⟨w₁, w₂, σ, s₁, θ₂, r₁, r₂, i₁, i₂, hp, hg⟩ := h
  let b : Γ(t'.G.left, ⊤) := t'.G.hom.appTop.hom (toΓ T.Fr (algebraMap T.V T.Fr a))
  refine ⟨w₁, w₂, mulSec b σ, mulSec b s₁, mulSec b θ₂, r₁, r₂, isoMaps_mulSec i₁ b, isoMaps_mulSec i₂ b,
    fun j hj => ?_, fun g e₁ e₂ j hj => ?_⟩
  · have e : m₂.φ.appTop.hom (G.G.hom.appTop.hom (toΓ T.V a)) = b := by
      rw [appTop_appTop, m₂.cart.1.w, ← appTop_appTop, spMap_appTop_toΓ]
    rw [ha, map_mul, appLE_resG_top, e, ← hp j hj]
    rfl
  · have e : g.appTop.hom ((fst (Over.mk x) Xo.univ.t.G).left.appTop.hom
        (toΓ T.Fr (algebraMap T.V T.Fr a))) = b := by
      rw [appTop_appTop, e₂]
    show resG _ le_top b * s₁.f j = (g.appLE _ _ hj).hom (resG _ le_top _ * s.f _)
    rw [map_mul, appLE_resG_top, e, ← hg g e₁ e₂ j hj]
end GlobalTheory.ThetaFrameCompare
