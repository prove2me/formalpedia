-- Prove2me | Definitions.hex_f9.hex_6b.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_CuspMeanBound
-- name    : Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_CuspMeanBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:58:30.360171+00:00
-- url     : https://prove2.me/theorems/f96b592d-13f0-5002-ab55-05a2ee4c3c03
-- title:
--   Cusp Mean Bound
-- statement:
--   Definitions and structural lemmas for Cusp Mean Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/ParallelGeometry/CuspMeanBound.lean

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.CuspMeanBound
open NumberField Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar
section Clauses
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {Dc : ComponentData II Ψ K J Ω W} (Hd : HodgeData Dc)
def corrWeight (U : ((Σ k, J k) → ℂ) → ℝ) (z : (Σ k, J k) → ℂ) : ℝ := phMu Hd z + U z / 2
def meanOf (U : ((Σ k, J k) → ℂ) → ℝ) : ℝ :=
  ptsIntegral (e := Dc.n) (mCoordIdeal Dc.y) (fun _ => phMu Hd) U / degMu Hd
variable {w : ((Σ k, J k) → ℂ) → ℝ} {M : XModel Dc} (S : BoundedRegularisationSetting M Dc.Xo Hd.aMu w)
def BundlePos : Prop :=
  ∀ B p q : ℕ, 4 * Dc.f + 2 ≤ B → 0 < p → p ≤ q → ∀ᶠ t' in 𝓝[>] (0 : ℝ),
    IsSemipositiveRel (mCoordIdeal Dc.y) (mCoordIdeal Dc.y) (MUc Hd S B p q t') ∧
      NefOnFibres (mCoordIdeal Dc.y) (MUc Hd S B p q t').a ∧ Ht.AmpleQ Dc.y (MUc Hd S B p q t').a
def HtLower (Ch rd Lval : ℝ) (pt : Ideal (MRing J) → Prop) : Prop :=
  ∀ B p q : ℕ, 4 * Dc.f * Dc.N ^ 2 ≤ B → 0 < p → p ≤ q → ∀ᶠ t' in 𝓝[>] (0 : ℝ),
    ∀ Q : Ideal (MRing J), IsArithVar Q 1 → mCoordIdeal Dc.y ≤ Q → pt Q →
      -(Ch * Dc.f * Dc.j' * abelian₂ B rd Lval) - (p : ℝ) / q * Dc.KA ≤ htMUc Hd S B p q t' Q
def HtInterior (Ch rd Lval : ℝ) : Prop := HtLower Hd S Ch rd Lval fun Q => ∀ z ∈ mcPts Q, z ∉ Dc.Bd
def HtBoundary (Ch rd Lval : ℝ) : Prop := HtLower Hd S Ch rd Lval fun Q => ∃ z ∈ mcPts Q, z ∈ Dc.Bd
def MeanUpper (Cu rd Lval : ℝ) (U : ((Σ k, J k) → ℂ) → ℝ) : Prop :=
  1 ≤ Dc.j' → 3 * Dc.j' + 1 ≤ Dc.N → ∀ B : ℕ, 4 * Dc.f * Dc.N ^ 2 ≤ B →
    meanOf Hd U ≤ Cu * Dc.f * Dc.j' * abelian₂ B rd Lval
end Clauses
def Admissible {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {II : IntersectionSystem} {K : Type}
    [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : CMType H → Type}
    [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] {S₀ : Finset ℕ} {Dc : ComponentData II (CMType H) K J Ω W}
    {Hd : HodgeData Dc} (Or : CptOrigin Y S₀ Dc Hd) : Prop :=
  (∀ r : ℕ, r ∈ S₀ ↔ r.Prime ∧ (r : ℤ) ∣ 2 * discr E * l.M') ∧ S₀.card ≤ 4 * Dc.f * Dc.N ^ 2 ∧
    (∃ B₁ : ℕ, 4 * Dc.f + 2 ≤ B₁ ∧ ∀ r : ℕ, r ∈ Dc.S ↔ r.Prime ∧ r ≤ B₁ ∧ r ∉ S₀) ∧ Or.Good ∧ Dc.j' ≤ Dc.j
def CuspClauses (Ch Cu : ℝ) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], IsAbelianGalois ℚ E →
  ∀ (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (l : Level H) (c : Coeff l)
    (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)), Top.IsGlobal Xo l c Y →
  ∀ (II : IntersectionSystem), IsIntersectionSystem II →
  ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω]
    (W : CMType H → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
    (Dc : ComponentData II (CMType H) K J Ω W) (Hd : HodgeData Dc) (S₀ : Finset ℕ) (Or : CptOrigin Y S₀ Dc Hd),
    Admissible Or →
  ∀ U : ((Σ k, J k) → ℂ) → ℝ, Or.𝔐.IsCuspWeight Or.sm U →
    (∀ (M : XModel Dc) (S : BoundedRegularisationSetting M Dc.Xo Hd.aMu (corrWeight Hd U)), S.IsTied →
      BundlePos Hd S ∧ HtInterior Hd S Ch (hostRd E) (hostLval H) ∧ HtBoundary Hd S Ch (hostRd E) (hostLval H)) ∧
    MeanUpper Hd Cu (hostRd E) (hostLval H) U
end GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.CuspMeanBound


