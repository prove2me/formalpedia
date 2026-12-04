-- Prove2me | Definitions.hex_c3.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemWeightLeft
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemWeightLeft
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:26:05.558436+00:00
-- url     : https://prove2.me/theorems/c3e6ffde-0dea-5b0a-8c9a-1e12c02caa71
-- title:
--   Intersection System Weight Left
-- statement:
--   Definitions and structural lemmas for Intersection System Weight Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionSystemWeightLeft.lean

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_7e.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeMiddle
import Definitions.hex_3f.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointLatticeData
import Definitions.hex_ce.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreLatticeLinearEquiv
import Definitions.hex_15.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreLatticeBaseChangeConj
import Definitions.hex_0e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConjugatePointSameCentre
import Definitions.hex_7c.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalSchemeCoordsInjective
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_2a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspCorrespondenceBoundStatement
import Definitions.hex_2a.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightInvariantUnderIsometryStatement
import Definitions.hex_6f.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightInvariantUnderConjugationStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.WeightEx
open GlobalTheory.CompanionTheory.Ar.Cusp.WeightSheet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {Xo : ∀ l : Tor.Level H, Moduli D l}
  {l : Tor.Level H} {c : Coeff l} {Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)} {II : IntersectionSystem} {K : Type}
  [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : CMType H → Type}
  [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] {Dc : ComponentData II (CMType H) K J Ω W} {Hd : HodgeData Dc}
  {S₀ : Finset ℕ}
def IsWeightAt (Or : CptOrigin Y S₀ Dc Hd) (z : Sp ℂ ⟶ Or.𝔐.X) (x : ℝ) : Prop :=
  ∃ (g : ℕ) (Λ : Type) (_ : AddCommGroup Λ) (_ : Module (𝓞 E) Λ) (R : RiemLat E g Λ) (σ : CMType H → (𝓞 E →+* ℂ)),
    FibreLat Or.𝔐.t z R ∧ Or.𝔐.LabVal z Or.sm σ ∧ x = R.cuspW σ
def HasWeight (Or : CptOrigin Y S₀ Dc Hd) (w : (Σ k, J k) → ℂ) (x : ℝ) : Prop :=
  ∃ z : Sp ℂ ⟶ Or.𝔐.X, CoordsAt Or.𝔐.ξ Dc.y z w ∧ Or.𝔐.Interior z ∧ IsWeightAt Or z x
end GlobalTheory.CompanionTheory.Ar.Cusp.WeightEx
end


