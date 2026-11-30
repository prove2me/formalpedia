-- Prove2me | Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T08:19:29.735427+00:00
-- url     : https://prove2.me/theorems/b06ff96a-2a5a-42dc-bb3a-d6d41c6d9d25
-- title:
--   Exists PChart Of Framed Point
-- statement:
--   Definitions and structural lemmas for Exists PChart Of Framed Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsPChartOfFramedPoint.lean

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_32.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Reg.ChartInhab
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
section Lie
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} (m : SABMap G Xo.univ.t x)
def push : (epsOver V V ⟶ G.G) →* (tEps x ⟶ Xo.univ.t.G) := pushHom m.cart (epsOver V V)
end Lie
section Theta
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} (m : SABMap G Xo.univ.t x)
def toGx : G.G.left ⟶ Gx x :=
  (lift (Over.homMk G.G.hom rfl : Over.mk (G.G.hom ≫ x) ⟶ Over.mk x)
    (Over.homMk m.φ m.cart.1.w : Over.mk (G.G.hom ≫ x) ⟶ Xo.univ.t.G)).left
def SecRel (w : LB.Iso G.PP.L (Xo.univ.t.PP.L.pull m.φ)) (s : LB.Sec (PPx x)) (τ : LB.Sec G.PP.L) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ G.G.left) (z : Z) j k, m.φ (r z) ∈ Xo.univ.t.PP.L.U j → r z ∈ G.PP.L.U k →
    gs (r ≫ toGx m) z _ (s.f (fun _ => j)) = (gw w r z j k).val * gs r z _ (τ.f k)
variable {w : LB.Iso G.PP.L (Xo.univ.t.PP.L.pull m.φ)}
end Theta
end GlobalTheory.Reg.ChartInhab
namespace GlobalTheory.Reg
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
end GlobalTheory.Reg


