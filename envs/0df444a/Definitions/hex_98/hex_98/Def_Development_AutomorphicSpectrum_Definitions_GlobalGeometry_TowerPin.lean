-- Prove2me | Definitions.hex_98.hex_98.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerPin
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerPin
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:41:47.046516+00:00
-- url     : https://prove2.me/theorems/98984e80-3f1c-553c-9e1c-d45490ff6bf7
-- title:
--   Tower Pin
-- statement:
--   Definitions and structural lemmas for Tower Pin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/TowerPin.lean

import Mathlib
import Definitions.hex_42.hex_d9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CInfGood
import Definitions.hex_81.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlCTendsto
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace GlobalTheory.CompanionTheory.Ar.Rec
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH
def TowerPin {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
    {l : Level H} (Xo : Moduli Dw l) (c : Coeff l) (a : WZ E) (B : ℕ) (top dg : Comp Xo c → ℚ → ℝ) : Prop :=
  ∃ (_ : DecidableEq (CMType H)) (II : IntersectionSystem) (Xf : ∀ l : Level H, Moduli Dw l) (hX : Xo = Xf l)
    (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (T : Top.RootTower (CMType H) (Dw.p + Dw.q)) (o : Top.GoodOrigin Y T)
    (κ : Comp Xo c ≃ T.Comp), IsFullIntersectionSystem II ∧ Top.IsGlobal Xf l c (hX ▸ Y) ∧ o.Extra ∧
      CompOf o.toTowerOrigin κ ∧ ∀ (Z : Comp Xo c) (s : ℚ),
        top Z s = T.mbarTop II B (κ Z) (towerWt Dw a) s ∧ dg Z s = T.mDeg B (κ Z) (towerWt Dw a) s
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def MbarPin {D : D7} {Q : Par D} {M : ℕ} (S : SharpGeo Q M) (i : Fin D.R.m) (up : RW D) (g : ℝ) (Bm : MbarIn S i up) :
    Prop :=
  TowerPin (S.Xo i) S.c (wtZ' D i up) ⌊Top.bigB0 (towerWt (Q.Dw ((i : ℕ) + 1)) (wtZ' D i up)) g⌋₊ Bm.top Bm.dg
end GlobalTheory.CompanionTheory.Ar.Rec


