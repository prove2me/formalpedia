-- Prove2me | solution 1 for GlobalTheory.GeomPointSections.PullRel.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:13:43.346791+00:00
-- url     : https://prove2.me/submissions/f39132ec-61f1-4ef6-8d78-5a2cccd95aeb

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
variable {w : LB.Iso L' (L.pull F)} {φ' : K → (Y' ⟶ X')} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {h : Y' ⟶ Y}
namespace GlobalTheory.GeomPointSections
namespace PullRel
theorem _root_.solution {f f'} (H : PullRel w φ' φ ε h f f') (c : Γ(Y, ⊤)) (c' : Γ(Y', ⊤))
    (hc : h.appTop.hom c = c') :
    PullRel w φ' φ ε h (fun p => (Y.presheaf.map (homOfLE le_top).op).hom c * f p)
      (fun q => (Y'.presheaf.map (homOfLE le_top).op).hom c' * f' q) := fun Z r z p q a b => by
  have e : gs (r ≫ h) z ⊤ c = gs r z ⊤ c' := hc ▸ (gs_pull r h z ⊤ trivial c).symm
  rw [gs_mul (r ≫ h) z _ a, gs_mul r z _ b, H Z r z p q a b, gs_res (r ≫ h) z _ a, gs_res r z _ b, e, mul_left_comm]
end PullRel
end GlobalTheory.GeomPointSections
