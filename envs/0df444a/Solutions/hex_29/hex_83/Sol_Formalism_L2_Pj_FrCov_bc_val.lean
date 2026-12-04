-- Prove2me | solution 1 for Formalism.L2.Pj.FrCov.bc_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:50:33.273064+00:00
-- url     : https://prove2.me/submissions/3a0335d7-9b6c-404a-a8f3-dbf0ec44620b

import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_bf.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBCFrameR
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_9e.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrCovA
import Theorems.hex_0c.hex_66.Thm_Formalism_L2_Pj_FrCov_pm_ext
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_51.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcPm_fst
import Theorems.hex_d6.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcPm_snd
import Theorems.hex_47.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gs_secCP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.FrCov
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l}
variable (hS' : Out.SecBaseChangeAnySt) (hT : Out.SecTwistSt) {R T T' : Type} [CommRing R] [Algebra c.F R] [CommRing T]
  [Algebra c.F T] [CommRing T'] [Algebra c.F T']
variable {y : FrPt Xo c R} {a : R →ₐ[c.F] T} {M M' N : Mx Dw T} {t t' r : T} {z z' : FrPt Xo c T} {w : FrPt Xo c T'}
include hS' hT
namespace Formalism.L2.Pj.FrCov
theorem _root_.solution (pm : Gx z.x ⟶ Gx y.x) (hx : z.x = spMap a.toRingHom ≫ y.x)
    (s₁ : pm ≫ (snd (Over.mk y.x) Xo.univ.t.G).left = (snd (Over.mk z.x) Xo.univ.t.G).left)
    (f₁ : pm ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = (fst (Over.mk z.x) Xo.univ.t.G).left ≫ spMap a.toRingHom) :
    ∃ s : LB.Sec (PPx z.x), (∀ i, ∀ p ∈ (PPx z.x).U i, gs (𝟙 _) p _ (s.f i) = gs pm p _ (y.s.f i)) ∧
      ∀ s' : LB.Sec (PPx z.x), ∃! b : T, ∀ i, s'.f i = scal z.x b i * s.f i := by
  obtain ⟨x, _, _, _, _, _, _, _⟩ := z
  subst hx
  obtain rfl : pm = bcPm a.toRingHom y.x := pm_ext (f₁.trans (bcPm_fst _ _).symm) (s₁.trans (bcPm_snd _ _).symm)
  exact ⟨(bc hS' hT a y).s, fun i p hp => (gs_secCP _ _ (𝟙 _) p i hp).trans (by rw [Category.id_comp]; rfl), (bc hS' hT a y).gen⟩
end Formalism.L2.Pj.FrCov
