-- Prove2me | Definitions.hex_a6.hex_a7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_StrictlyAntitoneWeights_AntitoneWeightsLemma_LiteratureFamilyBoundOfMembers
-- name    : Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_StrictlyAntitoneWeights_AntitoneWeightsLemma_LiteratureFamilyBoundOfMembers
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T16:53:15.796867+00:00
-- url     : https://prove2.me/theorems/a6a7e7cb-8994-5a18-a108-64c3aa01a5af
-- title:
--   Literature Family Bound Of Members
-- statement:
--   Definitions and structural lemmas for Literature Family Bound Of Members, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/StrictlyAntitoneWeights/AntitoneWeightsLemma/LiteratureFamilyBoundOfMembers.lean

import Mathlib
import Definitions.hex_63.hex_f7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeHeightBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TV NumberField IsDedekindDomain
namespace Formalism.MainNotions.V.Pf.V3.LG
open Formalism.MainNotions.UnitaryThreeHeightBounds
variable {D : D7} (V : VData D)
def LocGlob3Pt : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (e : ℕ) (χ : Chi D) (K : IntermediateField ℚ QbarQ) [FiniteDimensional ℚ K],
    UnitaryThreeData V l e χ K → ∀ g1 : GQ, IsNormElt V l e χ K g1 → UnitaryThreeFiniteness V l e χ K g1 →
    ∀ ξ : V.S3 l e χ K g1 →+* QbarL l, V.IsPt3 ξ → Formalism.ConjugateSelfDual.Irred (VData.toRecRep (V.rho3 ξ)) →
    Continuous (V.rho3 ξ) → IsCSDOne (VData.toRecRep (V.rho3 ξ)) →
    ∀ M : ℕ, 0 < M → condV D ∣ M → OrdFixAbove (VData.toRecRep (V.rho3 ξ)) ![(e : ℤ), 0, -(e : ℤ)] M →
    Ram3 V l K (V.rho3 ξ) M →
    ∀ π : (V.spec K 3).Rep, V.IsRACSDC K 3 π → ∀ (ι : QbarL l ≃+* ℂ) (j : ℤ),
    (∀ (τ : K →+* ℂ) (i : Fin 3), (V.spec K 3).wt π τ i = -(![(e : ℤ), 0, -(e : ℤ)] : Fin 3 → ℤ) i.rev - j) →
    IsRiAt V ι π (VData.toRecRep (twistRep (V.rho3 ξ) (((epsL l).comp K.fixingSubgroup.subtype) ^ j))) →
    (V.spec K 3).level π M
def LocGlob3PtS : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (e : ℕ) (χ : Chi D) (K : IntermediateField ℚ QbarQ) [FiniteDimensional ℚ K],
    UnitaryThreeData V l e χ K → ∀ g1 : GQ, IsNormElt V l e χ K g1 → UnitaryThreeFiniteness V l e χ K g1 →
    ∀ ξ : V.S3 l e χ K g1 →+* QbarL l, V.IsPt3 ξ → Formalism.ConjugateSelfDual.Irred (VData.toRecRep (V.rho3 ξ)) →
    ∀ M : ℕ, 0 < M → condV D ∣ M →
    ∀ (π : (V.spec K 3).Rep) (ι : QbarL l ≃+* ℂ) (j : ℤ),
    (∀ (τ : K →+* ℂ) (i : Fin 3), (V.spec K 3).wt π τ i = -(![(e : ℤ), 0, -(e : ℤ)] : Fin 3 → ℤ) i.rev - j) →
    IsRiAt V ι π (VData.toRecRep (twistRep (V.rho3 ξ) (((epsL l).comp K.fixingSubgroup.subtype) ^ j))) →
    (V.spec K 3).level π M
variable {V}
variable (D V)
def lit6Pt : Prop := Purity V ∧ LocGlob3Pt V ∧ LocGlobWt3 V ∧ LocGlob2G V
def LitGeoPt : Prop :=
  lit0 D V ∧ lit1 D V ∧ lit2 D V ∧ lit3 D V ∧ lit4 D V ∧ lit5 D V ∧ lit6Pt D V ∧ lit9 D V ∧ LitB D V ∧ DeJongGenericFibrePoints D V
def LitXPt (C₃ : ℝ) (B₃ : ℕ) (C₂ : ℝ) (B₂ : ℕ) : Prop :=
  LitGeoPt D V ∧ ClozelAutR V ∧ Sig3CountE V C₃ B₃ ∧ Sig2CountE V C₂ B₂
def LiteratureBoundAtPoints (C₃ : ℝ) (B₃ : ℕ) (C₂ : ℝ) (B₂ : ℕ) (C₁ C₂' : ℝ) : Prop :=
  LitXPt D V C₃ B₃ C₂ B₂ → admitted D V → HeightBoundsFreeExponents D V C₁ C₂' (max B₃ B₂ + 1) (max B₃ B₂) (max B₃ B₂ + 1)
variable {D V}
def LiteratureBoundAbsoluteOnClass (𝒞 : ∀ D : D7, VData D → Prop) : Prop :=
  ∀ (C₃ : ℝ) (B₃ : ℕ) (C₂ : ℝ) (B₂ : ℕ), ∃ C₁ C₂' : ℝ, ∀ (D : D7) (V : VData D), 𝒞 D V →
    LiteratureBoundAtPoints D V C₃ B₃ C₂ B₂ C₁ C₂'
def LiteratureBoundAbsoluteAtPoints : Prop :=
  ∀ (C₃ : ℝ) (B₃ : ℕ) (C₂ : ℝ) (B₂ : ℕ), ∃ C₁ C₂' : ℝ, ∀ (D : D7) (V : VData D), LiteratureBoundAtPoints D V C₃ B₃ C₂ B₂ C₁ C₂'
section Fam
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (VF : ∀ x (i : Fm.Ix x), VData (Fm.D x i))
def LitFXPt (C₃ : ℝ) (B₃ : ℕ) (C₂ : ℝ) (B₂ : ℕ) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, LitXPt (Fm.D x i) (VF x i) C₃ B₃ C₂ B₂
def LiteratureFamilyBoundAtPoints (C₃ : ℝ) (B₃ : ℕ) (C₂ : ℝ) (B₂ : ℕ) (C₁ C₂' : ℝ) : Prop :=
  LitFXPt Fm VF C₃ B₃ C₂ B₂ → AdmF Fm VF → FamilyFreeExponentBound Fm VF C₁ C₂' (max B₃ B₂ + 1) (max B₃ B₂) (max B₃ B₂ + 1)
end Fam
end Formalism.MainNotions.V.Pf.V3.LG


