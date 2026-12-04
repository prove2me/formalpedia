-- Prove2me | Definitions.hex_0b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceBasisHyperbolicPlaneComplement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceBasisHyperbolicPlaneComplement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:17:34.733441+00:00
-- url     : https://prove2.me/theorems/0b12822c-87d9-53a0-bd67-ea2c6f962b55
-- title:
--   Exists Split Place Basis Hyperbolic Plane Complement
-- statement:
--   Definitions and structural lemmas for Exists Split Place Basis Hyperbolic Plane Complement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlaceBasisHyperbolicPlaneComplement.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
namespace GlobalTheory.PlaneBasis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
end GlobalTheory.PlaneBasis
noncomputable section
namespace GlobalTheory.PlaneBasis
def unskip (i₀ i₁ i : ℕ) : ℕ := if i < i₀ then i else if i < i₁ then i - 1 else i - 2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)}
def colMat {n n₁ : ℕ} (τ : E →ₐ[F] v.adicCompletion F) (x y : Fin n → E) (ι : Matrix (Fin n) (Fin n₁) E)
    (β₁ : Matrix (Fin n₁) (Fin n₁) (v.adicCompletion F)) (i₀ i₁ : ℕ) : Matrix (Fin n) (Fin n) (v.adicCompletion F) :=
  fun r i => if i.1 = i₀ then τ (x r) else if i.1 = i₁ then τ (y r) else
    if h : unskip i₀ i₁ i.1 < n₁ then (ι.map τ * β₁) r ⟨_, h⟩ else 0
end GlobalTheory.PlaneBasis
namespace GlobalTheory.PlaneBasis
end GlobalTheory.PlaneBasis


