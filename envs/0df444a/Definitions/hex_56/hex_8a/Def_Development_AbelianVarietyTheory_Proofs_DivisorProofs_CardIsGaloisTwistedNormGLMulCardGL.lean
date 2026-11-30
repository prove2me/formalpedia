-- Prove2me | Definitions.hex_56.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIsGaloisTwistedNormGLMulCardGL
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIsGaloisTwistedNormGLMulCardGL
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:23:36.782083+00:00
-- url     : https://prove2.me/theorems/568a7fee-a342-5f45-8e40-b4cf1f8a51eb
-- title:
--   Card Is Galois Twisted Norm GLMul Card GL
-- statement:
--   Definitions and structural lemmas for Card Is Galois Twisted Norm GLMul Card GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardIsGaloisTwistedNormGLMulCardGL.lean

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_d0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLBasicPropertiesStatement
import Definitions.hex_0d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTwistedNormOneMulCardFixedUnitsStatement
import Definitions.hex_8d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMapSurjectiveFiniteField
import Theorems.hex_24.hex_27.Thm_GlobalTheory_T_galoisTwistedNormGL_basic_properties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
namespace GlobalTheory.Shin.NormFibre
section Fields
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']
end Fields
section Count
variable {F F' : Type} [Field F] [Field F'] [Algebra F F'] [Finite F']
def nrmFibreEquivOf (s : F' ≃ₐ[F] F') (hs : ∀ t : F' ≃ₐ[F] F', t ∈ Subgroup.zpowers s) {n : ℕ}
    {c g' : GL (Fin n) F'} (y : GL (Fin n) F') (hy : y * c * y⁻¹ = g') :
    {δ : GL (Fin n) F' // nrm s δ = g'} ≃ {δ : GL (Fin n) F' // nrm s δ = c} :=
  have htw := (GlobalTheory.T.galoisTwistedNormGL_basic_properties F F' s hs n).2.2.1
  { toFun := fun δ => ⟨y⁻¹ * δ.1 * galAct F F' n s y, by
        rw [htw, δ.2, ← hy]; group⟩
    invFun := fun ε => ⟨y * ε.1 * galAct F F' n s y⁻¹, by
        have := htw ε.1 y⁻¹
        rw [inv_inv] at this
        rw [this, ε.2, hy]⟩
    left_inv := fun δ => by
      apply Subtype.ext
      simp only [map_inv]
      group
    right_inv := fun ε => by
      apply Subtype.ext
      simp only [map_inv]
      group }
def nrmFibreEquiv (s : F' ≃ₐ[F] F') (hs : ∀ t : F' ≃ₐ[F] F', t ∈ Subgroup.zpowers s) {n : ℕ}
    {c g' : GL (Fin n) F'} (h : IsConj c g') :
    {δ : GL (Fin n) F' // nrm s δ = g'} ≃ {δ : GL (Fin n) F' // nrm s δ = c} :=
  nrmFibreEquivOf s hs _ (isConj_iff.1 h).choose_spec
end Count
section Centraliser
variable {F F' : Type} [Field F] [Field F'] [Algebra F F'] [Finite F']
end Centraliser
end GlobalTheory.Shin.NormFibre


