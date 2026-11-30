-- Prove2me | Definitions.hex_c0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarizedGaloisRep
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarizedGaloisRep
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:45:10.607633+00:00
-- url     : https://prove2.me/theorems/c0b6351a-34f3-43b2-a1d4-bdd3ac1e5259
-- title:
--   Polarized Galois Rep
-- statement:
--   Definitions and structural lemmas for Polarized Galois Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PolarizedGaloisRep.lean

import Mathlib
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsComplDescCompl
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
namespace GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.DeterminantInTorus
open scoped Pointwise Matrix
section Topology
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (φ : O →+* Qbar l)
  (hφ : ∀ z : ℤ_[l], φ (algebraMap ℤ_[l] O z) = algebraMap ℚ_[l] (Qbar l) (z : ℚ_[l]))
include hφ
end Topology
def frobSet (D : D7) (i : D.nd.Loc) : Set (GE D.nd) :=
  {σ | ∃ w, SplitOut D.nd i w ∧ ∃ B : ValuationSubring D.nd.Om,
    IsPlaceOver (F := D.host.E) B w ∧ IsFrob (F := D.host.E) B (normV w) σ}
section Construction
variable (D : D7)
def GaloisRepOfPolarized_at : Prop :=
  ∀ (i : D.nd.Loc) (a : ℕ), 1 ≤ a → ∀ π : D.naut.CG a, D.naut.csd π → ∀ s : ℝ,
    (∀ τ, (D.naut.infG π τ).Nodup ∧
      ∀ z ∈ D.naut.infG π τ, ∃ m : ℤ, z + (s : ℂ) = (m : ℂ) + ((a : ℂ) - 1) / 2) →
    ∃ r : GE D.nd →* GL (Fin a) (Qbar (D.nd.l i)),
      Continuous (fun g => (r g : Matrix (Fin a) (Fin a) (Qbar (D.nd.l i)))) ∧ IsSSRep r ∧
      ∀ w, w ∉ placesOver D.host.E (D.nd.l i) →
        D.naut.wdOf i r w = D.naut.lpTw (D.naut.locG π w) (s + (1 - (a : ℝ)) / 2)
variable (i : D.nd.Loc)
def Realised (m : ℕ) (L : ∀ w, D.naut.LP w) : Prop :=
  ∃ r : GE D.nd →* GL (Fin m) (Qbar (D.nd.l i)),
    Continuous (fun g => (r g : Matrix (Fin m) (Fin m) (Qbar (D.nd.l i)))) ∧ IsSSRep r ∧
    ∀ w, w ∉ placesOver D.host.E (D.nd.l i) → D.naut.unr (L w) →
      ∀ (B : ValuationSubring D.nd.Om) (σ : GE D.nd), IsPlaceOver (F := D.host.E) B w →
        IsFrob (F := D.host.E) B (normV w) σ →
        (r σ : Matrix (Fin m) (Fin m) (Qbar (D.nd.l i))).charpoly.map (D.naut.iotaQC i).toRingHom =
          galPol D.naut (D.naut.lpTw (L w) ((1 - (D.R.nV : ℝ)) / 2))
variable {D i}
end Construction
def GaloisRepOfPolarizedF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∀ x : ℝ, Fm.x1 < x → ∀ p : Fm.Ix x, GaloisRepOfPolarized_at (Fm.D x p)
def GaloisRepOfPolarized (C : FamClass) : Prop :=
  Closed C (fun Fm _ => GaloisRepOfPolarizedF Fm)
end GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate
end


