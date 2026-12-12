-- Prove2me | Definitions.hex_62.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspClausesOfNineGeoU
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspClausesOfNineGeoU
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:10:16.956124+00:00
-- url     : https://prove2.me/theorems/62ea15a2-00c7-5475-95c6-ca3d21614ce4
-- title:
--   Cusp Clauses Of Nine Geo U
-- statement:
--   Definitions and structural lemmas for Cusp Clauses Of Nine Geo U, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspClausesOfNineGeoU.lean

import Mathlib
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_f9.hex_6b.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_CuspMeanBound
import Definitions.hex_ea.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspWeightRegularisationsTiedStatement
import Definitions.hex_f1.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemWeightLeftStatement
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeOfIsIntersectionSystem
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_f5.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpread
import Definitions.hex_70.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegGeomDeg
import Definitions.hex_0b.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedProductNonneg
import Definitions.hex_d9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedEffectiveSection
import Definitions.hex_ac.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefPlusAmpleDegree
import Definitions.hex_8f.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegAmple
import Definitions.hex_7b.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenericFibreVar
import Definitions.hex_2c.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMultiDegreePositive
import Definitions.hex_1c.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSegrePrime
import Definitions.hex_a3.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSegreHilb
import Definitions.hex_d2.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSegreDimGe
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_0c.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ArithSystem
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
namespace GlobalTheory.CompanionTheory.Ar.Cusp.NineEq
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GlobalTheory.CompanionTheory.Ar.Small
open GroundTheory.Heights₂.Heights.LowerBoundFree (AmpleOnGenericFibre)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
section Field
variable {F : Type} [Field F]
def EffOn (V : Ideal (MRingOver F ι)) (β : K → ℤ) : Prop :=
  ∀ W : Ideal (MRingOver F ι), IsMultiProjPrime W → V ≤ W →
    ∃ f g, IsRatSection W β f g ∧ ∀ W', 0 ≤ ratDiv W f g W'
end Field
variable {Ω : Type} [Field Ω]
open Classical in

abbrev numQ : IFamily ℚ ι := fun V _ L => NumbersDVR.intNum ℚ V L
section Values
variable {y : (Σ k, ι k) → Ω} {L : Type} [Field L] {z : (Σ k, ι k) → L} {c : ∀ k, ι k}
def ChartVal (y : (Σ k, ι k) → Ω) (z : (Σ k, ι k) → L) (c : ∀ k, ι k) (s : Ω) (v : L) : Prop :=
  ∃ (e : K → ℕ) (G : MRing ι), IsMultiHomog G e ∧ aeval y G = s * aeval y (GenOnFibres.cmon c e) ∧
    aeval z G = v * aeval z (GenOnFibres.cmon c e)
end Values
end GlobalTheory.CompanionTheory.Ar.Cusp.NineEq
end
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.NineEq
open NumberField Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.CuspMeanBound
section Systems
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
end Systems
section Clauses
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {Dc : ComponentData II Ψ K J Ω W} (Hd : HodgeData Dc)
variable {w : ((Σ k, J k) → ℂ) → ℝ} {M : XModel Dc} (S : BoundedRegularisationSetting M Dc.Xo Hd.aMu w)
end Clauses
def FrameFamilyExists : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H)
    (Xo : ∀ l : Level H, Moduli D l) (l : Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F))
    (II : IntersectionSystem) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω]
    [Algebra ℚ Ω] (W : CMType H → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
    (Dc : ComponentData II (CMType H) K J Ω W) (Hd : HodgeData Dc) (S₀ : Finset ℕ) (Or : CptOrigin Y S₀ Dc Hd) (B₁ : ℕ)
    (U : ((Σ k, J k) → ℂ) → ℝ),
    IsFullIntersectionSystem II → admitted Xo l c Y Or B₁ → Or.𝔐.IsCuspWeight Or.sm U → 1 ≤ Dc.j' → 3 * Dc.j' + 1 ≤ Dc.N →
      ∃ (M : XModel Dc) (S' : BoundedRegularisationSetting M Dc.Xo Hd.aMu (corrW Hd U)), S'.IsTied
end GlobalTheory.CompanionTheory.Ar.Cusp.NineEq


