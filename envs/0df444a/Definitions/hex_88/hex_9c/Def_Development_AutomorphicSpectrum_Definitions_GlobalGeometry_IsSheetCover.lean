-- Prove2me | Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:29:41.873663+00:00
-- url     : https://prove2.me/theorems/889cf5e4-738b-5277-b332-ab0b00257b82
-- title:
--   Is Sheet Cover
-- statement:
--   Definitions and structural lemmas for Is Sheet Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsSheetCover.lean

import Mathlib
import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Heights₂.Heights.LowerBoundFree
section Free
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {n : ℕ}
def torusSat (T : Set ((Σ k, J k) → ℂ)) : Set ((Σ k, J k) → ℂ) :=
  {w | ∃ w' ∈ T, ∃ a : K → ℂ, (∀ k, a k ≠ 0) ∧ w = torusSmul a w'}
structure IsSheetCover {P : Ideal (MRing J)} {Bd : Set ((Σ k, J k) → ℂ)} {nc : ℕ} (χ : Fin nc → SncChart P n Bd)
    (V B : ℕ → Set (Fin n → ℂ)) (γ : ℕ → (Fin n → ℂ) → (Σ k, J k) → ℂ) : Prop where
  isOpen : ∀ m, IsOpen (V m)
  hol : ∀ m, DifferentiableOn ℂ (γ m) (V m)
  mem : ∀ m, ∀ t ∈ V m, γ m t ∈ mcPts P \ Bd
  inj : ∀ m, ∀ t ∈ V m, ∀ t' ∈ V m, γ m t ∈ torusSat {γ m t'} → t = t'
  meas : ∀ m, MeasurableSet (B m) ∧ B m ⊆ V m
  disj : ∀ m m', m ≠ m' → ∀ t ∈ B m, γ m t ∉ torusSat (γ m' '' B m')
  cover : ∀ a, volume {t ∈ Metric.ball (0 : Fin n → ℂ) 1 | (χ a).γ t ∉ torusSat (⋃ m, γ m '' B m)} = 0
end Free
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {II : IntersectionSystem} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
  [Algebra ℚ Ω] {W : CMType H → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {S₀ : Finset ℕ} {Dc : ComponentData II (CMType H) K J Ω W} {Hd : HodgeData Dc}
structure Pieces (Or : CptOrigin Y S₀ Dc Hd) where

  np : ℕ

  g : ℕ

  Λ : Fin np → Type
  [acg : ∀ k, AddCommGroup (Λ k)]
  [mod : ∀ k, Module (𝓞 E) (Λ k)]

  F : ∀ k, UnivFam E (CMType H) Dc.j Dc.j' Dc.n g (Λ k)

  Γ : ∀ k, Subgroup (Λ k ≃ₗ[𝓞 E] Λ k)
  arith : ∀ k, (F k).IsArith (Γ k)

  FF : Fin np → Set (Fin Dc.n → ℂ)
  fund : ∀ k, (F k).IsFundSet (Γ k) (FF k)

  d : Fin np → ℕ
  d_pos : ∃ k, 0 < d k

  pc : ℕ → Fin np

  V : ℕ → Set (Fin Dc.n → ℂ)

  B : ℕ → Set (Fin Dc.n → ℂ)

  γ : ℕ → (Fin Dc.n → ℂ) → (Σ k, J k) → ℂ
  cover : IsSheetCover Dc.chart V B γ
  V_sub : ∀ m, V m ⊆ ballDom (F (pc m)).q
  B_sub : ∀ m, B m ⊆ FF (pc m)
  count : ∀ k, ∀ᵐ t, t ∈ FF k → {m | pc m = k ∧ t ∈ B m}.encard = d k
  fibre : ∀ m, ∀ t ∈ V m, ∃ z : Sp ℂ ⟶ Or.𝔐.X, CoordsAt Or.𝔐.ξ Dc.y z (γ m t) ∧ Or.𝔐.Interior z ∧
    FibreLat Or.𝔐.t z ((F (pc m)).R t) ∧ Or.𝔐.LabVal z Or.sm (F (pc m)).σ
  pot : ∀ m, ∀ t ∈ V m, ∃ G : (Fin Dc.n → ℂ) → ℂ, AnalyticAt ℂ G t ∧
    ∀ᶠ t' in 𝓝 t, phMu Hd (γ m t') = ballPot (F (pc m)).q t' / 2 + (G t').re
attribute [instance] Pieces.acg Pieces.mod
end GlobalTheory.CompanionTheory.Ar.Cusp


