-- Prove2me | Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ForallFieldIffForallSubgroup
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ForallFieldIffForallSubgroup
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T19:06:21.955409+00:00
-- url     : https://prove2.me/theorems/01f13301-98b9-4923-95fa-f4e86106ead8
-- title:
--   Forall Field Iff Forall Subgroup
-- statement:
--   Definitions and structural lemmas for Forall Field Iff Forall Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ForallFieldIffForallSubgroup.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_b7.hex_86.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ReductionClauses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PointIrredCompare
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory.IndefiniteRowSideFullHecke.ReductionClauses
open scoped Pointwise
section Galois
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
end Galois
section Hyps
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
def FullLabels (Sig : List (Part A.CG)) : Prop :=
  ∀ (k : Fin 2) (v : N.PlG k),
    (A.items₂ k (A.plGw k v) (isoLoc N A Sig (A.plGw k v))).natDegree = A.lpDim (isoLoc N A Sig (A.plGw k v))
def WildTrivial (Sig : List (Part A.CG)) : Prop :=
  ∀ k, ∀ w ∈ placesOver H.E (H.g k), DepthZero N A (isoLoc N A Sig w)
def TameChosen (i : N.Loc) (ρ : G H.E N.Om →* GL (Fin R.r) (N.O i)) : Prop :=
  ∀ k : Fin 2, N.l i ≠ H.g k → ∀ w ∈ placesOver H.E (H.g k),
    ¬ ((redRep N i ρ (N.gam0 i w) : GL (Fin R.r) (IsLocalRing.ResidueField (N.O i))) :
        Matrix (Fin R.r) (Fin R.r) (IsLocalRing.ResidueField (N.O i))).charpoly.IsRoot
      (IsLocalRing.residue (N.O i) ((N.chi i 1 (N.gam0 i w) : (N.O i)ˣ) : N.O i))
def CoreConcl (i : N.Loc) (Sig : List (Part A.CG)) : Prop :=
  IsCuspIso N A Sig ∧ ∀ ρ, IsRepOfSig N A i Sig ρ → ClauseB N A i ρ ∧ ClauseC N A i ρ ∧ TameChosen N i ρ
variable {A} in

def SurplusConcl (T : NTypes A) (i : N.Loc) (Sig : List (Part A.CG)) : Prop :=
  (∀ π : A.CG R.r, Sig = [⟨R.r, π, 1⟩] → A.csd π ∧ A.ralg π) ∧
  (∀ i', i' ≠ i → ∀ ρ, IsRepOfSig N A i' Sig ρ → ClauseB N A i' ρ ∧ ClauseC N A i' ρ) ∧
  ∀ i' ρ, IsRepOfSig N A i' Sig ρ → ClauseD N T i' ρ ∧ ClauseTame N i' ρ
end Hyps
def Core (D : D7) : Prop :=
  ∀ (i : D.nd.Loc) (x : D.nd.X i) (Sig : List (Part D.naut.CG)), HasParamX D.nd D.naut i x Sig →
    goodSig D.nd D.naut Sig → CoreConcl D.nd D.naut i Sig
def CoreTame (D : D7) : Prop :=
  ∀ (i : D.nd.Loc) (x : D.nd.X i) (Sig : List (Part D.naut.CG)), HasParamX D.nd D.naut i x Sig →
    WildTrivial D.nd D.naut Sig → goodSig D.nd D.naut Sig → CoreConcl D.nd D.naut i Sig
def Surplus (D : D7) : Prop :=
  ∀ (i : D.nd.Loc) (x : D.nd.X i) (Sig : List (Part D.naut.CG)), HasParamX D.nd D.naut i x Sig →
    WildTrivial D.nd D.naut Sig → goodSig D.nd D.naut Sig → SurplusConcl D.nd D.ntypes i Sig
def DepthLink (D : D7) : Prop :=
  ∀ (i : D.nd.Loc) (x : D.nd.X i) (Sig : List (Part D.naut.CG)), HasParamX D.nd D.naut i x Sig →
    FullLabels D.nd D.naut Sig → WildTrivial D.nd D.naut Sig
end GlobalTheory.PointIrredCompare
end


