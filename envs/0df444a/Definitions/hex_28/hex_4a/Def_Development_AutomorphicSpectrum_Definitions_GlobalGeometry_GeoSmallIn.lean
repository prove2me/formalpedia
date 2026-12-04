-- Prove2me | Definitions.hex_28.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GeoSmallIn
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GeoSmallIn
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T07:19:34.955483+00:00
-- url     : https://prove2.me/theorems/284a880e-3087-5104-969a-19c4052b812a
-- title:
--   Geo Small In
-- statement:
--   Definitions and structural lemmas for Geo Small In, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GeoSmallIn.lean

import Mathlib
import Definitions.hex_98.hex_98.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerPin
import Definitions.hex_58.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ShortIn
import Definitions.hex_23.hex_51.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_LiftDataTimeEqWeightTime
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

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
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Indef.Tree Formalism.IndefR.Obj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Q : Par D}
def ofGeo {M : ℕ} (S : SlopeGeometry.SharpGeo Q M) : SharpGeo Q M :=
  { S with }
variable (P : SlopeBoundParameters) (S : SlopeGeometry.SharpGeo Q (SlopeGeometry.Msh D P)) (i : Fin D.R.m)
variable (D) in

def gapG : ℝ := P.η / P.m / (4 * (SlopeGeometry.Tn D P : ℝ))
variable (D) in

def boundG : ℝ := (SlopeGeometry.pack0 D P i 0 (fun _ : Unit => 0)).B0
def GeoPin (B : SlopeGeometry.MbarIn P S i) : Prop :=
  TowerPin (S.Xo i) S.c (SlopeGeometry.wtZ' D i (SlopeGeometry.upR D P i)) ⌊boundG D P i⌋₊ B.top B.dg
structure GeoRows : Prop where
  h0 : D.R.m ^ 4 ≤ D.R.f
  indef : (i : ℕ) + 1 < D.R.m
  primes : (2 * discr D.host.E * S.l.M').natAbs.primeFactors.card ≤ 4 * D.R.f * D.R.r ^ 2
  rd : P.rd = D.host.rdE
  lval : P.Lc = dlogL D 1
  gaps : Top.WeightHyp (SlopeGeometry.pp D i) (SlopeGeometry.upR D P i) (gapG D P)
  reg : ∀ τ, StrictAnti (SlopeGeometry.u1R D P i τ)
def GeoSmallIn (Λ cc : ℝ) : Prop :=
  ∀ Z : SlopeGeometry.Cmp P S i, SlopeGeometry.delC P S i Z ≠ 0 ∧
    ShortIn (SlopeGeometry.latW P S i (SlopeGeometry.u1R D P i) Z) (SlopeGeometry.ipW P S i (SlopeGeometry.u1R D P i) Z) Λ ∧
    MultIn (S.U i) (S.gen i) (S.e i) Z (SlopeGeometry.wtZ' D i (SlopeGeometry.u1R D P i)) (SlopeGeometry.wtZ' D i (SlopeGeometry.upR D P i))
      ⌊boundG D P i⌋₊ cc
def mbarOfGeo (B : SlopeGeometry.MbarIn P S i) : MbarIn (ofGeo S) i (SlopeGeometry.upR D P i) := ⟨B.top, B.dg, B.dg_lim, B.conv⟩
end GlobalTheory.CompanionTheory.Ar.Rec


