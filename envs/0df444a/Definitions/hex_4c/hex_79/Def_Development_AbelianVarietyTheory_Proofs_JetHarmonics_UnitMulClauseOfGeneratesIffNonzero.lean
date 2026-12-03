-- Prove2me | Definitions.hex_4c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitMulClauseOfGeneratesIffNonzero
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitMulClauseOfGeneratesIffNonzero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:46:14.758981+00:00
-- url     : https://prove2.me/theorems/4c794fde-ef0b-5a9e-80f7-00f09ab23a79
-- title:
--   Unit Mul Clause Of Generates Iff Nonzero
-- statement:
--   Definitions and structural lemmas for Unit Mul Clause Of Generates Iff Nonzero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UnitMulClauseOfGeneratesIffNonzero.lean

import Mathlib
import Definitions.hex_51.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGen
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_be.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSectionsClosedFibre
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_38.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsPrincipalIdealRingOfIsLocalization
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfUniformisationOverDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaCompare
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.IndefiniteRowSideFullHecke.ThetaSectionsClosedFibre
section Module
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
end Module
section General
variable {R : Type} [CommRing R] {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of R)) {N : LB Y}
end General
section Points
end Points
section Generators
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)
abbrev Corr (th : H0 D.P.L 1) (g : D.SecB 1 0) : Prop :=
  GeneratorPullback.SecScal D.P.L (fun _ : Fin 1 => 𝟙 D.P.A.left) (fun _ => ((1 : ℕ) : ℤ)) th
    (D.famφB 0) (DegPre.famε 1) g (𝟙 D.P.A.left) 1
variable {D}
end Generators
section Notions
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
def UnitMulClause (U : Unif I D A G) : Prop :=
  ∀ ϑ : H0 U.LG.L 1, IsTheta U ϑ → ∀ σ : H0 U.LG.L 1,
    (∃ u : Rˣ, SecIsMul G.hom (u : R) σ ϑ) ↔ NonzeroOnSpecial U σ
def ThetaClause (U : Unif I D A G) : Prop := ∀ s : H0 U.LG.L 1, NonzeroOnSpecial U s → IsTheta U s
def SpanClause (U : Unif I D A G) : Prop :=
  (∃ ϑ : H0 U.LG.L 1, IsTheta U ϑ) ∧
    ∀ ϑ : H0 U.LG.L 1, IsTheta U ϑ → ∀ s : H0 U.LG.L 1, ∃ a : R, SecIsMul G.hom a s ϑ
variable (hS : SecBaseChangeSt) [IsNoetherianRing R] (hI : I ≤ maximalIdeal R) (U : Unif I D A G)
include hS hI
end Notions
section Closed
abbrev Clause : Type 1 :=
  ∀ {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    [IsCommMonObj G], Unif I D A G → Prop
def ClauseValidOverLocalDomain (P : Clause) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (I : Ideal R) : Prop :=
  ∀ (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R))))
    (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G →
    ∀ U : Unif I D A G, P U
def ClauseValidDvr (P : Clause) : Prop :=
  Laws → Laws4 → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V], ClauseValidOverLocalDomain P V (maximalIdeal V)
def ClauseValidArc (P : Clause) : Prop :=
  Laws → Laws4 → ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'],
    ClauseValidOverLocalDomain P (PowerSeries O') (Ideal.span {(PowerSeries.X : PowerSeries O')})
end Closed
end GlobalTheory.ThetaCompare


