-- Prove2me | Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
-- name    : GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T22:35:51.288133+00:00
-- url     : https://prove2.me/theorems/f0f4a786-e872-5d19-b733-41e67f9862f9
-- title:
--   Partial Coeff Diagonal Block GLEq Vec Coeff
-- statement:
--   Definitions and structural lemmas for Partial Coeff Diagonal Block GLEq Vec Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {n : ℕ}
def lastVec (k : ℕ) : Fin k → K := fun i => if i.val + 1 = k then 1 else 0
def stepCoeff (k : ℕ) (F : AdelicGLn.AdelicGL K n → ℂ) (g : AdelicGLn.AdelicGL K n) : ℂ :=
  vecCoeff (fun x : Fin k → 𝔸[K] => F (colGL k x * g)) (lastVec k)
def partialWhittakerCoeff (ϕ : AdelicGLn.AdelicGL K n → ℂ) : ℕ → AdelicGLn.AdelicGL K n → ℂ
  | 0 => ϕ
  | m + 1 => stepCoeff (n - 1 - m) (partialWhittakerCoeff ϕ m)
def partialCoeff (ϕ : AdelicGLn.AdelicGL K n → ℂ) (k : ℕ) : AdelicGLn.AdelicGL K n → ℂ :=
  partialWhittakerCoeff ϕ (n - k)
instance firstCountableTopology_adelicGL : FirstCountableTopology (AdelicGLn.AdelicGL K n) := by
  have h1 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝔸[K]) := inferInstance
  have h2 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝔸[K])ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) 𝔸[K])).symm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (AdelicGLn.AdelicGL K n) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  infer_instance
def IsLastRowUnit {j : ℕ} (h : Matrix (Fin j) (Fin j) K) : Prop :=
  Matrix.vecMul (lastVec j) h = lastVec j
end FourierWhittaker
end
end GroundTheory.Automorphic


