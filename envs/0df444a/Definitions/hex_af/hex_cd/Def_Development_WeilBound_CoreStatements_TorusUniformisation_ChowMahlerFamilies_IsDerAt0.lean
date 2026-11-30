-- Prove2me | Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:50:17.805659+00:00
-- url     : https://prove2.me/theorems/afcd8799-3748-5ec2-8a18-a2fb609039f2
-- title:
--   Is Der At0
-- statement:
--   Definitions and structural lemmas for Is Der At0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/IsDerAt0.lean

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open scoped Matrix
noncomputable section
namespace PositivityTheory.Xgn.TestGroupPoint
abbrev Ix (E : Type) [Field E] [NumberField E] (n : ℕ) : Type := Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 E)
def dl {E : Type} [Field E] [NumberField E] {n : ℕ} (m : Ix E n) : Fin n → 𝓞 E :=
  Pi.single m.1 (RingOfIntegers.basis E m.2)
def mkN {E : Type} [Field E] [NumberField E] {n : ℕ} (p : ℕ) (x : Fin n → 𝓞 E) : TestPt.NAdd E n p :=
  fun i => Ideal.Quotient.mk _ (x i)
def toRC {O Ω C : Type} [CommRing O] [Field Ω] [Field C] [Algebra O Ω] [Algebra O C] [Algebra Ω C]
    (R : Subalgebra O Ω) (RC : Subalgebra O C) (h : ∀ a ∈ R, algebraMap Ω C a ∈ RC) : R →+* RC :=
  ((algebraMap Ω C).comp (R.val : R →+* Ω)).codRestrict RC fun a => h a a.2
def IsDerAt0 {C R W N : Type} [Field C] [CommRing R] [Algebra R C] [AddCommGroup W] [Module R W] [AddCommGroup N]
    (M : Submodule R (N → C)) (Dv : M →ₗ[R] W) : Prop :=
  ∀ (f g h : M) (a b : R), (h : N → C) = (f : N → C) * (g : N → C) → algebraMap R C a = (f : N → C) 0 →
    algebraMap R C b = (g : N → C) 0 → Dv h = a • Dv g + b • Dv f
end PositivityTheory.Xgn.TestGroupPoint


