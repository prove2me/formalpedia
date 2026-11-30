-- Prove2me | Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:06:55.749702+00:00
-- url     : https://prove2.me/theorems/8dd5da16-34b9-5d3d-841b-a114946431b8
-- title:
--   Residual Irreducible Rank R
-- statement:
--   Definitions and structural lemmas for Residual Irreducible Rank R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleRankR.lean

import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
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
namespace Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
open scoped Pointwise
section Defs
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
def IsRhoOf (a : N.Loc) (x : N.X a) (ρ : G H.E N.Om →* GL (Fin R.r) (N.O a)) : Prop :=
  Continuous (fun g => ((ρ g : GL (Fin R.r) (N.O a)) : Matrix (Fin R.r) (Fin R.r) (N.O a))) ∧
  IsSSRep (mapRep (algebraMap (N.O a) (Kf N a)) ρ) ∧
  ∀ w, SplitOut N a w → ∀ (B : ValuationSubring N.Om) (σ : G H.E N.Om),
    IsPlaceOver (F := H.E) B w → IsFrob (F := H.E) B (normV w) σ →
    ((ρ σ : GL _ _) : Matrix (Fin R.r) (Fin R.r) (N.O a)).charpoly *
      ∏ c ∈ Finset.Icc 1 R.t, (X - C ((N.chi a c σ : (N.O a)ˣ) : N.O a)) = heckePol N a x w
end Defs
def rhoAt (D : D7) (a : D.nd.Loc) {i : D.ntw.Tw} (h : D.ntw.twOf a = i) (s : D.ntw.Sig i) :
    G D.host.E D.nd.Om →* GL (Fin D.R.r) (D.nd.O a) := by
  subst h
  exact mapRep (D.ntw.twist₂ a) (D.ntw.rhoS _ s)
def SideLoc (D : D7) (i : D.ntw.Tw) (b : Bool) : Prop :=
  ∃ a : D.nd.Loc, D.ntw.twOf a = i ∧ D.ntw.twSide a = b
def SelfPair (D : D7) (i : D.ntw.Tw) : Prop :=
  ∀ x : NumberField.RingOfIntegers D.LL0,
    (∃ y ∈ IsLocalRing.maximalIdeal (D.ntw.O0 i),
      algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i)) y = D.ntw.emb0 i (x : D.LL0)) ↔
    (∃ y ∈ IsLocalRing.maximalIdeal (D.ntw.O0 i),
      algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i)) y = D.ntw.emb0b i (x : D.LL0))
def NoSelfPair (D : D7) : Prop := ∀ i, D.ntw.NonzeroIndexPlace i → ¬ SelfPair D i
def SigTie (D : D7) : Prop :=
  ∀ (i : D.ntw.Tw), D.ntw.NonzeroIndexPlace i → ∀ (s : D.ntw.Sig i), SideLoc D i (D.ntw.side i s) →
    ∃ (a : D.nd.Loc) (h : D.ntw.twOf a = i),
      D.nd.j a = D.ntw.jS i s ∧ D.ntw.twSide a = D.ntw.side i s ∧ HG D.nd D.naut a ∧
      ∃ x ∈ D.nd.Z a, IsRhoOf D.nd a x (rhoAt D a h s)
def ResidualIrreducibleRankR (D : D7) : Prop :=
  ∀ a, HG D.nd D.naut a → ∀ rb, IsRhoBar D.nd a rb →
    Formalism.CyclotomicNorms.IrredOn (mapRep (D.naut.kFbar a) rb) ⊤ ∧
    ∀ k, D.nd.l a ≠ D.host.g k → ∀ v ∈ placesOver D.host.E (D.host.g k),
      ¬ (((rb (D.nd.gam0 a v) : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) _).charpoly).IsRoot
        (IsLocalRing.residue (D.nd.O a) (chi1 D.nd a (D.nd.gam0 a v)))
def LitBurnside (Γ : Type) [Group Γ] : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (a : ℕ) (ρ : Γ →* GL (Fin a) (Formalism.CyclotomicNorms.Fbar ℓ)), Formalism.CyclotomicNorms.IrredOn ρ ⊤ →
    Submodule.span (Formalism.CyclotomicNorms.Fbar ℓ)
      (Set.range fun g => ((ρ g : GL _ _) : Matrix (Fin a) (Fin a) (Formalism.CyclotomicNorms.Fbar ℓ))) = ⊤
end Formalism.MainNotions.N


