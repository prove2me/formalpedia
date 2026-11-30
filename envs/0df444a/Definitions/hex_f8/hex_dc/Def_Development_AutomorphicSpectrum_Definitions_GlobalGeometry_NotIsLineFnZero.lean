-- Prove2me | Definitions.hex_f8.hex_dc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsLineFnZero
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsLineFnZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:08:11.417269+00:00
-- url     : https://prove2.me/theorems/f8dc04cb-3a39-4d7b-ae5f-1c030e10d868
-- title:
--   Not Is Line Fn Zero
-- statement:
--   Definitions and structural lemmas for Not Is Line Fn Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsLineFnZero.lean

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
def baseOf {F : Type} [Field F] (y : Sp F ⟶ Xo.XF c) : c.F →+* F :=
  (Spec.preimage (y ≫ pullback.snd _ _)).hom
def scale (a : c.F) (φ : FrameFn Xo c) : FrameFn Xo c := fun F _ y v w => baseOf y a * φ F y v w
variable {U : Set (Xo.XF c)} {τ : E →+* ℂ} {φ : FrameFn Xo c} {a : c.F}
open Classical in

def scaleOn (Z : Set (Xo.XF c)) (a : c.F) (φ : FrameFn Xo c) : FrameFn Xo c :=
  fun F _ y v w => (if Set.range y ⊆ Z then baseOf y a else 1) * φ F y v w
end GlobalTheory.CompanionTheory.Ar.Fl.FlatModel


