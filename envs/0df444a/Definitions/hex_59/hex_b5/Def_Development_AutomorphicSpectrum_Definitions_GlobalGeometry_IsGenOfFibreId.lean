-- Prove2me | Definitions.hex_59.hex_b5.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenOfFibreId
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenOfFibreId
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:08:01.720178+00:00
-- url     : https://prove2.me/theorems/59b5257d-8711-5d58-8345-22f1eb843e52
-- title:
--   Is Gen Of Fibre Id
-- statement:
--   Definitions and structural lemmas for Is Gen Of Fibre Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsGenOfFibreId.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.M0
open AlgebraicGeometry CategoryTheory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
def IsGenOfFibre {O : Type} [CommRing O] {X : Scheme.{0}} (s : X ⟶ Sp O) (a : O) (w : X) : Prop :=
  a ∈ (s w).asIdeal ∧ ∀ w' : X, a ∈ (s w').asIdeal → w' ⤳ w → w' = w
def NoBdryComp {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β) (p : ℕ) : Prop :=
  ∀ w : Y.X, IsGenOfFibre Y.s (p : O) w → w ∈ abLocus Y.t.G
def TorsRat {W : Type} [CommRing W] [IsDomain W] (G : Over (Sp W)) [GrpObj G] (k : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [Algebra (FractionRing W) F] (x : Out.TF (R := W) F ⟶ G), x ^ k = 1 →
    ∃ x₀ : Out.TK W ⟶ G, x.left = Out.jFK (R := W) F ≫ x₀.left
def QkRat {W : Type} [CommRing W] [IsDomain W] (D : Out.DegPre W) (k : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing W) F] (q : Out.QkPt D F k),
    ∃ q₀ : Out.QkPt D (FractionRing W) k, QkExt (algebraMap (FractionRing W) F) q₀ q
end GlobalTheory.CompanionTheory.Ar.M0


