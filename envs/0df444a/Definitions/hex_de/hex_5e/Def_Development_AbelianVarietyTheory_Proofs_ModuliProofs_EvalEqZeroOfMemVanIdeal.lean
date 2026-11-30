-- Prove2me | Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:59:05.768048+00:00
-- url     : https://prove2.me/theorems/de5ecdcf-99d3-4611-a801-b148d520d7f2
-- title:
--   Eval Eq Zero Of Mem Van Ideal
-- statement:
--   Definitions and structural lemmas for Eval Eq Zero Of Mem Van Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]
abbrev formsIn (I : Ideal (MvPolynomial σ R)) (e : ℕ) : Submodule R (homogeneousSubmodule σ R e) :=
  (I.restrictScalars R).comap (homogeneousSubmodule σ R e).subtype
def cmp (B : Type) [CommRing B] [Algebra R B] (e : ℕ) :
    B ⊗[R] homogeneousSubmodule σ R e →ₗ[B] MvPolynomial σ B :=
  (algebraTensorAlgEquiv R B).toLinearEquiv.toLinearMap ∘ₗ (homogeneousSubmodule σ R e).subtype.baseChange B
def formsBasis (R σ : Type) [CommRing R] (e : ℕ) :
    Basis {m : σ →₀ ℕ | m.degree = e} R (homogeneousSubmodule σ R e) :=
  (basisRestrictSupport R {m : σ →₀ ℕ | m.degree = e}).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported σ R e).symm)
def ev (d : ℕ) (p : Hh → σ → R) : homogeneousSubmodule σ R d →ₗ[R] (Hh → R) :=
  LinearMap.pi fun h => (aeval (p h)).toLinearMap ∘ₗ (homogeneousSubmodule σ R d).subtype
end GlobalTheory.ZM.FormsFamily


