-- Prove2me | Definitions.hex_03.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEmbeddings
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEmbeddings
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-11T05:07:37.724032+00:00
-- url     : https://prove2.me/theorems/034106ef-c301-5386-99dc-5b3251f552a5
-- title:
--   Eq Zero Of Embeddings
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Embeddings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfEmbeddings.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
namespace GlobalTheory.VandermondeEmbeddingVanishing
section Main
variable {O T F F₁ Ω : Type} [CommRing O] [IsLocalRing O] [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
  [Field F] [Field F₁] [Algebra O T] [IsLocalHom (algebraMap O T)] [Algebra T F₁] [Field Ω] [IsAlgClosed Ω]
  [Algebra (ResidueField O) Ω] [Algebra (ResidueField T) Ω] [Algebra T Ω] [IsScalarTower T (ResidueField T) Ω]
  [Module.Finite (ResidueField O) (ResidueField T)] [Algebra.IsSeparable (ResidueField O) (ResidueField T)]
def Van (Ω : Type) [Field Ω] [Algebra (ResidueField O) Ω] [Algebra T Ω] (θ : F →+* F₁) (π : O) (W : Subalgebra T F₁) : Prop :=
  ∀ (s : ResidueField T →ₐ[ResidueField O] Ω) (lam : ↥(Subalgebra.toSubmodule W) →ₗ[T] Ω) (n : ℕ) (r : Fin n → T)
    (w : Fin n → F) (hw : ∀ (i : Fin n), θ (w i) ∈ Subalgebra.toSubmodule W), ∀ y ∈ W,
    ∑ i : Fin n, algebraMap T F₁ (r i) * θ (w i) = algebraMap T F₁ (algebraMap O T π) * y →
      ∑ i : Fin n, s (residue T (r i)) * lam ⟨θ (w i), hw i⟩ = 0
end Main
end GlobalTheory.VandermondeEmbeddingVanishing


