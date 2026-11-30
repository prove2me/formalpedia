-- Prove2me | Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:47:19.691529+00:00
-- url     : https://prove2.me/theorems/f530fd35-e788-5f20-870f-10e508ba33fb
-- title:
--   To First
-- statement:
--   Definitions and structural lemmas for To First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ToFirst.lean

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_0f.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LocalComponentsSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Conj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}}
structure GermAt [StarRing (𝓞 E)] (t : SAB H X0) {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) (d : ℕ) where

  B : Germ.FB S d (𝓞 E)

  x : ∀ m, jOG x0 d m 1 ⟶ t.G

  e : ∀ m, FrTyG t x0 d x m

  tg : Fin d → (Sp (DualNumber S) ⟶ t.G.left)
  chart : IsChartG t x0 d B.G.F B.A.act tg (fun l j => if l = j then 1 else 0) x
  tan : ∀ l, IsTanAtG t x0 (tg l)
  basis : ∀ w, IsTanAtG t x0 w → ∃! a : Fin d → S, IsCombAtG t x0 tg a w
  frame : IsFrameG t x0 d x B.G.F B.A.act B.ph1 B.ph2 B.sy B.ad e
  trunc : FrTrunc t x0 d x e
  axes : FrAxes t x0 d x e
def PowFns (t : SAB H X0) : Prop := ∀ n, Function.Bijective (Out.powObj t.G n).hom.appTop.hom
def GeomPF (t : SAB H X0) {k : Type} [Field k] (x : Sp k ⟶ X0) : Prop :=
  ∃ (T : TorusExtension ((Over.pullback x).obj t.G)) (M : LB T.B.left),
    letI := T.grpB
    M.IsLB ∧ Out.KTriv T.B M ∧ LBIso (t.PP.L.pull (pullback.fst t.G.hom x)) (M.pull T.q.left)
def FibPF (t : SAB H X0) (z : X0) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (x : Sp k ⟶ X0), x (IsLocalRing.closedPoint k) = z ∧ GeomPF t x
def toFirst (k : Type) [CommRing k] (m : ℕ) (hm : 1 ≤ m) : Jet k Unit m →ₐ[k] Jet k Unit 1 :=
  Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (by omega))
def TanPF (t : SAB H X0) {k : Type} [Field k] (x : Sp k ⟶ X0) (p : ℕ) : Prop :=
  ∀ (hp : 1 ≤ p) (y : overAt x (Jet k Unit p) ⟶ t.G), homAt x (jetAug : Jet k Unit p →ₐ[k] k) ≫ y = 1 → y ^ p = 1 →
    (∃ c : LB.Gen (Out.translDiff t.G t.PP.L (homAt x (toFirst k p hp) ≫ y)), c.IsGen) →
      homAt x (toFirst k p hp) ≫ y = 1
end GlobalTheory.CompanionTheory.Ar.Conj


