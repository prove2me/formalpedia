-- Prove2me | Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T13:31:23.689268+00:00
-- url     : https://prove2.me/theorems/77bb634d-ec0c-5590-b1bd-36d4f223f9a6
-- title:
--   Large Level Lemmas
-- statement:
--   Definitions and structural lemmas for Large Level Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LargeLevelLemmas.lean

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
namespace Formalism.MainNotions.LargeLevelLemmas
open Formalism.BasicNotions Formalism.BasicNotions.Loc
section Lit
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    (LL O : Type) [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    [CommRing O] [Algebra O LL]
def bkAAt : Prop :=
  ∀ (A A' : GRep G Qp LL O) (P : A.V →ₗ[LL] A'.V →ₗ[LL] LL), IsDR PD A.ρ → IsDual1 PD A.ρ A'.ρ P →
    (∀ a ∈ continuousCocycles A.ρ, (a ∈ finiteCocycles PD A.ρ ↔ ∀ b ∈ finiteCocycles PD A'.ρ, CobL PD (cupL A'.ρ P a b))) ∧
    (∀ b ∈ continuousCocycles A'.ρ, (b ∈ finiteCocycles PD A'.ρ ↔ ∀ a ∈ finiteCocycles PD A.ρ, CobL PD (cupL A'.ρ P a b)))
def TateH1FinitenessAt (_PD : PeriodData G Qp K₀ K B BdR) : Prop :=
  ∀ (A : GRep G Qp LL O) (LA : Lattice (O := O) A.ρ), Module.Finite O (LatticeCohomology LA)
end Lit
variable {D : D7}
section Pt
variable (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : Formalism.MainNotions.TruncatedSeriesCountingIdentities.Decl D i)
def GlobalIndexTheoremPlaces (lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ) (e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ)
    (cB : ℕ) : Prop :=
  Formalism.MainNotions.TruncatedSeriesCountingIdentities.LengthBoundAtPlaces i r ρ π dc lenRow → Formalism.MainNotions.TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i r dc e' →
    Formalism.MainNotions.TruncatedSeriesCountingIdentities.admTB i r π cB → Formalism.MainNotions.TruncatedSeriesCountingIdentities.GlobalLatticeIndexTheorem i ρ π dc lenRow e' cB
def Conclusion1 (lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ) (e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ)
    (cB : ℕ) : Prop :=
  0 < dc.col.card → GlobalIndexTheoremPlaces i r ρ π dc lenRow e' cB
def adm51 : Prop := π ∈ D.nd.Z i → ∃ S : IdempotentChoiceData D.nd i, GoodCongruenceObjects D.nd r ρ π S
def CharpolyCoeffsLemmaFamily : Prop := CharpolyCoeffsInSubalgebra D.nd i (D.nd.T i) (rO D.nd i r)
def SpanQuotientLemma : Prop := π ∈ D.nd.Z i → ∀ S : IdempotentChoiceData D.nd i, GoodCongruenceObjects D.nd r ρ π S → VanishingLemma D.nd π S
def HomRelationsLemmaAllChoices : Prop := π ∈ D.nd.Z i → ∀ S : IdempotentChoiceData D.nd i, GoodCongruenceObjects D.nd r ρ π S → QuotientHomNonvanishingBound D.nd r π S
def admG5 : Prop := π ∈ D.nd.Z i → ∀ S : IdempotentChoiceData D.nd i, GoodCongruenceObjects D.nd r ρ π S → TameInertiaCondition D.nd r ρ π S
def BlochKatoAnnihilators : Prop :=
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (C : Formalism.MainNotions.TruncatedSeriesCountingIdentities.CoefExt D i w hw), C.IsGood →
    bkAAt (Br.PD D.loc D.nbr i w hw) ↥C.LL.1 ↥(OL C.LL)
def tateH1FinitenessAtPlacesOver : Prop :=
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (C : Formalism.MainNotions.TruncatedSeriesCountingIdentities.CoefExt D i w hw),
    TateH1FinitenessAt ↥C.LL.1 ↥(OL C.LL) (Br.PD D.loc D.nbr i w hw)
def CyclotomicInertiaHypothesis : Prop := Formalism.MainNotions.TruncatedSeriesCountingIdentities.CyclotomicInertiaImage i
def admitted : Prop :=
  adm51 i r ρ π ∧ CharpolyCoeffsLemmaFamily i r ∧ SpanQuotientLemma i r ρ π ∧ HomRelationsLemmaAllChoices i r ρ π ∧
    Formalism.MainNotions.TruncatedSeriesCountingIdentities.admG1 i r ∧ Formalism.MainNotions.TruncatedSeriesCountingIdentities.admG2 i r ρ π ∧ Formalism.MainNotions.TruncatedSeriesCountingIdentities.admG3 i r ρ π ∧
    Formalism.MainNotions.TruncatedSeriesCountingIdentities.admG4 i r ∧ admG5 i r ρ π ∧ Formalism.MainNotions.TruncatedSeriesCountingIdentities.admG5 i r ∧ Formalism.MainNotions.TruncatedSeriesCountingIdentities.TameGeneratorConditions i ∧
    Formalism.MainNotions.TruncatedSeriesCountingIdentities.admG6 i r ∧ Formalism.MainNotions.TruncatedSeriesCountingIdentities.admBK i ∧ BlochKatoAnnihilators i ∧
    Formalism.MainNotions.TruncatedSeriesCountingIdentities.FamilyContinuous i r ∧ Formalism.MainNotions.TruncatedSeriesCountingIdentities.admSS i r ∧ Formalism.MainNotions.TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π ∧ CyclotomicInertiaHypothesis i ∧
    Formalism.MainNotions.TruncatedSeriesCountingIdentities.LocalCoefficientCompatibility i ∧ Formalism.MainNotions.TruncatedSeriesCountingIdentities.CyclotomicCompletionAdmissible i ∧ Formalism.MainNotions.TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL i ∧ Formalism.MainNotions.TruncatedSeriesCountingIdentities.admH2 i ∧
    tateH1FinitenessAtPlacesOver i ∧ Formalism.MainNotions.TruncatedSeriesCountingIdentities.UnramifiedClassFieldBound i
end Pt
def Conclusion2 (i : D.nd.Loc) : Prop :=
  ∀ (α : Module.End (D.nd.O i) (D.nd.Mt i)) (A : ℤ), A ≠ 0 →
    (∀ f : D.nd.T i, α * D.nd.act i f = D.nd.act i f * α) →
    (∀ x ∈ D.nd.Zgood i, ∀ u ∈ heckeEig (D.nd.T i) (D.nd.act i) x,
      α.baseChange (KK D.nd i) u = (A : KK D.nd i) • u) →
    (∀ x ∈ D.nd.Z i, x ∉ D.nd.Zgood i → ∀ u ∈ heckeEig (D.nd.T i) (D.nd.act i) x,
      α.baseChange (KK D.nd i) u = 0) →
    lenUnit (O := D.nd.O i) (D.nd.l i)
        (↥(MtUp D.nd i (D.nd.Zgood i)) ⧸
          (MtLow D.nd i (D.nd.Zgood i)).comap (MtUp D.nd i (D.nd.Zgood i)).subtype) ≤
      ∑ π ∈ D.nd.Zgood i, (D.nd.mult i π : ℚ) * (D.nd.vcc i π + padicValInt (D.nd.l i) A)
def IntegralityFromMetric (D : D7) : Prop :=
  ∀ (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
    (dc : Formalism.MainNotions.TruncatedSeriesCountingIdentities.Decl D i)
    (lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ) (e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ),
    GoodR D.nd i r → admitted i r ρ π → Conclusion1 i r ρ π dc lenRow e' cB
def HodgeTateFromSandwich (D : D7) : Prop := ∀ i : D.nd.Loc, Conclusion2 i
def Stmt (D : D7) : Prop := IntegralityFromMetric D ∧ HodgeTateFromSandwich D
end Formalism.MainNotions.LargeLevelLemmas


