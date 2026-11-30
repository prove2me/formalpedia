-- Prove2me | solution 1 for GlobalTheory.Mass.Genus.card_stabAt_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:37:16.536067+00:00
-- url     : https://prove2.me/submissions/cb54662c-ab78-430e-800c-6c8add5af1b3

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Definitions.hex_ab.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EpsMemLatSIff
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryMassLatticeEqGenusMass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.UG.CS
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Genus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
local notation "𝓛" => latS (F := F) (FiniteAdeleRing (𝓞 F) F) 𝒮
variable {σ : E →ₐ[F] E} (hs : ∀ e, (σ : E →+* E) ((σ : E →+* E) e) = e) {J : Matrix (Fin n) (Fin n) E}
  {Λ : Submodule (𝓞 E) (Fin n → E)}
local notation "Γ" => Subgroup.subgroupOf (ratPts σ J 𝔸) (UPts σ J 𝔸)
local notation "𝒦" => Subgroup.subgroupOf (levelAfL σ J Λ) (UPts σ J 𝔸)
namespace GlobalTheory.Mass.Genus
theorem _root_.solution {A B : Type} [Group A] [Group B] (φ : A →* B) (hφ : Function.Injective φ)
    (U : Subgroup A) (V K : Subgroup B) (hU : ∀ a ∈ U, φ a ∈ V) (g : V) :
    Nat.card (stabAt ((U.map φ).subgroupOf V) ((V ⊓ K).subgroupOf V) g) =
      Nat.card {a : A // a ∈ U ∧ (g : B)⁻¹ * φ a * g ∈ K} := by
  refine (Nat.card_eq_of_bijective (fun a : {a : A // a ∈ U ∧ (g : B)⁻¹ * φ a * g ∈ K} =>
    (⟨⟨⟨_, hU a.1 a.2.1⟩, a.1, a.2.1, rfl⟩,
      Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (inv_mem g.2) (hU a.1 a.2.1)) g.2, a.2.2⟩⟩ :
      stabAt ((U.map φ).subgroupOf V) ((V ⊓ K).subgroupOf V) g)) ⟨fun x y e => ?_, ?_⟩).symm
  · exact Subtype.ext (hφ (congrArg (fun z => z.1.1.1) e))
  · rintro ⟨⟨⟨c, hc⟩, γ, hγ, e⟩, h⟩
    obtain rfl : φ γ = c := e
    exact ⟨⟨γ, hγ, h.2⟩, rfl⟩
end GlobalTheory.Mass.Genus
