-- Prove2me | solution 1 for GlobalTheory.ThetaFrameCheck.matching_not_vacuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:32:13.384071+00:00
-- url     : https://prove2.me/submissions/0c00b699-e70f-4474-b97f-b069149a0913

import Mathlib
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_73.hex_62.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_MatchingNotVacuous
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFrameCheck
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo}
namespace GlobalTheory.ThetaFrameCheck
theorem _root_.solution {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X) (t' : SAB H (Sp S))
    (m1 : SABMap t' Xo.univ.t x) :
    (∃! g : t'.G.left ⟶ Gx x, g ≫ (snd (Over.mk x) Xo.univ.t.G).left = m1.φ ∧
      g ≫ (fst (Over.mk x) Xo.univ.t.G).left = t'.G.hom) ∧
    ∀ g : t'.G.left ⟶ Gx x, g ≫ (snd (Over.mk x) Xo.univ.t.G).left = m1.φ →
      ∀ j, (Xo.univ.t.PP.L.pull m1.φ).U j ≤ g ⁻¹ᵁ (PPx x).U (fun _ => j PUnit.unit) := by
  refine ⟨?_, fun g hg j y hy => ?_⟩
  · let a0 : Over.mk (t'.G.hom ≫ x) ⟶ Over.mk x := Over.homMk t'.G.hom rfl
    let b0 : Over.mk (t'.G.hom ≫ x) ⟶ Xo.univ.t.G := Over.homMk m1.φ m1.cart.1.w
    have f0 : (lift a0 b0).left ≫ (fst (Over.mk x) Xo.univ.t.G).left = t'.G.hom :=
      congrArg (fun q => q.left) (lift_fst a0 b0)
    have s0 : (lift a0 b0).left ≫ (snd (Over.mk x) Xo.univ.t.G).left = m1.φ :=
      congrArg (fun q => q.left) (lift_snd a0 b0)
    refine ⟨(lift a0 b0).left, ⟨s0, f0⟩, fun g hg => ?_⟩
    apply pullback.hom_ext
    · exact hg.2.trans f0.symm
    · exact hg.1.trans s0.symm
  · have h1 : m1.φ y ∈ Xo.univ.t.PP.L.U (j PUnit.unit) := mem_pull.1 hy
    rw [← hg] at h1
    exact Set.mem_iInter.2 fun _ => h1
end GlobalTheory.ThetaFrameCheck
