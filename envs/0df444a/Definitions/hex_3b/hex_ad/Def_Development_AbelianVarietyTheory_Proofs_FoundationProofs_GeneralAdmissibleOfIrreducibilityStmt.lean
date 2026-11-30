-- Prove2me | Definitions.hex_3b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:56:44.468149+00:00
-- url     : https://prove2.me/theorems/3bad3730-ad81-508e-907b-6e3ddb45f669
-- title:
--   General Admissible Of Irreducibility Stmt
-- statement:
--   Definitions and structural lemmas for General Admissible Of Irreducibility Stmt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeneralAdmissibleOfIrreducibilityStmt.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_c4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTypePrimesOfAdmissible
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntSubMem
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_b9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCompatibleConjugationRepresentation
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapPrimeToPartFbar
import Definitions.hex_f5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanEqTopOfTraceEq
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
namespace GlobalTheory.TripleResidual
open NumberField IsDedekindDomain Polynomial Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.TameLabels GlobalTheory.AntiRamConj GlobalTheory.TwistDet
open GlobalTheory.TypeLeaf (WildOne FrobDense)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (OnW IsBaseChange IsGaloisRepOf IsReduction Zbar GaloisReps GalE toFb)
open scoped Pointwise
section Wild
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
def WildAt (A : ValuationSubring Ω) (u : G E Ω) : Prop := ∀ y : Ω, y ≠ 0 → A.valuation (u y / y - 1) < 1
def TameOff {K : Type} [Field K] {n : ℕ} (ρ : G E Ω →* GL (Fin n) K) (χ : G E Ω →* Kˣ) (A : ValuationSubring Ω) :
    Prop :=
  (∀ u, WildAt A u → ρ u = 1) ∧ ∃ s ∈ Ine (F := E) A,
    ¬ ((ρ s : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).charpoly.IsRoot ((χ s : Kˣ) : K)
end Wild
section Row
variable {D : D7} (Y : NTw D.R D.host D.what₂ D.LL0 D.nd)
end Row
section Triples
variable {D : D7} (Y : NTw D.R D.host D.what₂ D.LL0 D.nd)
abbrev FbAt (D : D7) (w : D.what₂.places.Pl) : Type :=
  Fb (D.what₂.places.resChar w) (D.what₂.places.resChar_prime w)
def IsRowOfTriple (i : Y.Tw) (s : Y.Sig i) (σ : D.what₂.FT) (w : D.what₂.places.Pl)
    (κ : IsLocalRing.ResidueField (Y.O0 i) →+* FbAt D w) : Prop :=
  D.nd.goodRow σ ∧ D.what₂.isot (Y.jS i s) σ ≠ ⊥ ∧ D.what₂.places.resChar w = Y.l i ∧
  (∀ x : 𝓞 ↥D.LL0, (∃ y ∈ IsLocalRing.maximalIdeal (Y.O0 i), algebraMap (Y.O0 i) (FractionRing (Y.O0 i)) y =
      (if Y.side i s then Y.emb0 i else Y.emb0b i) (x : ↥D.LL0)) ↔
    0 < D.what₂.places.val w ((x : ↥D.LL0) : D.what₂.LL)) ∧
  (∃ η : GalE D →* (FbAt D w)ˣ,
    (∀ v, v ∉ placesOver D.host.E (Y.l i) → ∀ A : ValuationSubring D.nd.Om, IsPlaceOver A v →
      ∀ t ∈ Ine (F := D.host.E) A, η t = 1) ∧
    ∀ g, ((BlochKatoReduction.Gen.rbar Y i s g).map κ).charpoly =
      (((η g : (FbAt D w)ˣ) : FbAt D w) •
        ((D.ntypes.rbar σ w g : GL (Fin D.R.r) (FbAt D w)) : Matrix (Fin D.R.r) (Fin D.R.r) (FbAt D w))).charpoly) ∧
  ∀ k, D.host.g k ≠ Y.l i → ∀ v : D.nd.PlG k, ∃ u : (ZMod (D.host.g k))ˣ,
    (u = D.nd.chiT k v ⟨Y.jS i s - 1, by have := Y.jS_range i s; omega⟩ ∨
      u = (D.nd.chiT k v ⟨Y.jS i s - 1, by have := Y.jS_range i s; omega⟩)⁻¹) ∧
    κ (IsLocalRing.residue (Y.O0 i) ((BlochKatoReduction.Gen.chiS i s (D.ntypes.tg k v) : (Y.O0 i)ˣ) : Y.O0 i)) =
      D.ntypes.iota k v w (toFb D k u)
def TriplesAreRows : Prop :=
  ∀ i, Y.NonzeroIndexPlace i → ∀ s : Y.Sig i, ∃ σ w κ, IsRowOfTriple Y i s σ w κ
def BlockCharConj : Prop :=
  ∀ i, Y.NonzeroIndexPlace i → ∀ j b, 1 ≤ j → j ≤ D.R.m → ∀ k, D.host.g k ≠ Y.l i → ∀ v ∈ placesOver D.host.E (D.host.g k),
    ∀ A : ValuationSubring D.nd.Om, IsPlaceOver A v → ∀ t ∈ Ine (F := D.host.E) A, ∀ t' : GalE D,
      (∀ x, t' x = Y.cc (t (Y.cc.symm x))) → Y.chi1 i j b t' = (Y.chi1 i j b t)⁻¹
variable {Y}
end Triples
end GlobalTheory.TripleResidual
end


