-- Prove2me | Definitions.hex_39.hex_f0.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_ExistsBase
-- name    : Development_WeilBound_CoreStatements_MultihomogeneousSquares_ExistsBase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:25:46.991572+00:00
-- url     : https://prove2.me/theorems/39f04414-fde1-5bee-9a43-fff49cf77c6d
-- title:
--   Exists Base
-- statement:
--   Definitions and structural lemmas for Exists Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/ExistsBase.lean

import Definitions.hex_5f.hex_4c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryFibreSquares
import Definitions.hex_61.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalSncChartSystem
import Definitions.hex_75.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFiniteExtensionPrimes
import Definitions.hex_c8.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BirationalOfTranscendenceDegreeStatement
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_d1.hex_a0.Thm_GlobalTheory_SS_Dil_tors
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SquareStatements
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
def overCpt {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
    {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
    {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} (A : HodgeCpt Y S y)
    {Ω₀ : Type} [Field Ω₀] (ξ₀ : Spec (CommRingCat.of Ω₀) ⟶ Y.X) (h₀ : IsCptGen ξ₀) (i : Ω₀ →+* Ω)
    (hi : GlobalTheory.CompanionTheory.Ar.Dominates A.ξ ξ₀ A.f i) : HodgeCpt Y S y where
  X := A.X
  ξ := A.ξ
  all := A.all
  tie := A.tie
  normal := A.normal
  f := A.f
  Ω₀ := Ω₀
  ξ₀ := ξ₀
  gen₀ := h₀
  cst := A.cst
  cst_over := A.cst_over
  fn := i
  fn_over := hi
  t := A.t
  m := A.m
  Li := A.Li
  M := A.M
  ρ := A.ρ
  act := A.act
  S_prime := A.S_prime
  R := A.R
  R_ge := A.R_ge
  tors := A.tors
  vb := A.vb
end SquareStatements


