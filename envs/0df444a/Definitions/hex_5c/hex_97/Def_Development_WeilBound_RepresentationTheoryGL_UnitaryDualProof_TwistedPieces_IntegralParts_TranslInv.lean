-- Prove2me | Definitions.hex_5c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:55:50.906516+00:00
-- url     : https://prove2.me/theorems/5c9798f0-2aba-5946-802d-c08f0a77397b
-- title:
--   Transl Inv
-- statement:
--   Definitions and structural lemmas for Transl Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/TranslInv.lean

import Definitions.hex_4d.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_TraceForm
import Definitions.hex_0d.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseP
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
namespace PositivityTheory.RgUd.TP.Nil
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
def hom (t : kˣ) (p : Sp k n) : Sp k n := ((t : k) • p.1, p.2)
def pullH (t : kˣ) : ((Sp k n → ℂ) →ₗ[ℂ] ℂ) →ₗ[ℂ] ((Sp k n → ℂ) →ₗ[ℂ] ℂ) where
  toFun ξ := ξ ∘ₗ LinearMap.funLeft ℂ ℂ (hom t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def polyH (t : kˣ) (a : List ℝ) : Module.End ℂ ((Sp k n → ℂ) →ₗ[ℂ] ℂ) :=
  (a.map fun x => pullH t - ((((nabs k t)⁻¹ : ℝ) ^ x : ℝ) : ℂ) • LinearMap.id).prod
def SuppU (ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ) (C : Set (Sp k n)) : Prop :=
  ∀ f ∈ supportedIn (UU : Set (Sp k n)), (∀ p ∈ C, f p = 0) → ξ f = 0
def InvU (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ g ∈ Gz Z, ∀ f ∈ supportedIn (UU : Set (Sp k n)), ξ (fun p => f (act g p)) = ξ f
def TranslInv (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ z ∈ Z, ∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), ξ (fun p => f (p.1 + z, p.2)) = ξ f
def dB (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : ℕ :=
  Module.finrank k (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k)))
variable (k)
def FourQ : Prop :=
  TraceForm k → ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z →
    ∃ 𝓕 : ((Sp k n → ℂ) →ₗ[ℂ] ℂ) →ₗ[ℂ] ((Sp k n → ℂ) →ₗ[ℂ] ℂ),
      (∀ ξ, Supp ξ (Bz Z ×ˢ Set.univ) → Supp (𝓕 ξ) (Bz Z ×ˢ Set.univ)) ∧
      (∀ ξ, Supp ξ (Bz Z ×ˢ Set.univ) → Inv Z ξ → Inv Z (𝓕 ξ)) ∧
      (∀ ξ, Supp ξ (Bz Z ×ˢ Set.univ) → (Kills ξ UU ↔ Kills (𝓕 ξ) UU)) ∧
      (∀ ξ, (∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), ξ f = 0) →
        ∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), 𝓕 ξ f = 0) ∧
      (∀ (t : kˣ) ξ, Supp ξ (Bz Z ×ˢ Set.univ) → ∀ f ∈ supportedIn (Set.univ : Set (Sp k n)),
        𝓕 (pullH t ξ) f = ((((nabs k t)⁻¹ ^ dB Z : ℝ)) : ℂ) * pullH t⁻¹ (𝓕 ξ) f) ∧
      ∀ ξ, Supp ξ (NB Z ×ˢ Set.univ) → TranslInv Z (𝓕 ξ)
def OrbQ : Prop :=
  TraceForm k → PositivityTheory.RgUd.T.Desc.SLF.Unimod (k := k) → ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z →
    0 < dB0 Z → ∀ t : kˣ, nabs k t < 1 → ∃ a : List ℝ, (∀ x ∈ a, 2 * x < dB0 Z) ∧
      ∀ ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ, SuppU ξ (NB Z ×ˢ Set.univ) → InvU Z ξ → Kills (polyH t a ξ) UU
def FibQ : Prop :=
  ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z → ∀ η : (Sp k n → ℂ) →ₗ[ℂ] ℂ,
    Supp η (Bz Z ×ˢ Set.univ) → Inv Z η → TranslInv Z η → SuppU η ((ZN Z ∩ Bz Z) ×ˢ Set.univ) →
    ∃ η' : (Sp k n → ℂ) →ₗ[ℂ] ℂ, SuppU η' (NB Z ×ˢ Set.univ) ∧ InvU Z η' ∧
      ∀ t : kˣ, nabs k t < 1 → ∀ a : List ℝ, Kills (polyH t a η') UU →
        Kills (polyH t (a.map (· + (Module.finrank k Z : ℝ))) η) UU
def BaseQ : Prop :=
  ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z → dB0 Z = 0 → FibVan Z (NB Z)
end PositivityTheory.RgUd.TP.Nil
end


