-- Prove2me | Definitions.hex_37.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateUnitaryKTypeSameWeight
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateUnitaryKTypeSameWeight
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T03:34:58.881271+00:00
-- url     : https://prove2.me/theorems/37b4e0b4-bd25-46ed-b6e7-112c2b30dffa
-- title:
--   Exists Conjugate Unitary KType Same Weight
-- statement:
--   Definitions and structural lemmas for Exists Conjugate Unitary KType Same Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjugateUnitaryKTypeSameWeight.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.ConjugateType
def ConjSp (E : Type) : Type := E
namespace ConjSp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
instance : NormedAddCommGroup (ConjSp E) := inferInstanceAs (NormedAddCommGroup E)
def out (x : ConjSp E) : E := x
def mk (x : E) : ConjSp E := x
instance : Module ℂ (ConjSp E) := Module.compHom E (starRingEnd ℂ)
instance : NormedSpace ℂ (ConjSp E) where
  norm_smul_le z x := by
    show ‖starRingEnd ℂ z • out x‖ ≤ ‖z‖ * ‖out x‖
    rw [norm_smul, RCLike.norm_conj]
instance : InnerProductSpace ℂ (ConjSp E) where
  inner x y := inner ℂ (out y) (out x)
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (out x)
  conj_inner_symm x y := inner_conj_symm (𝕜 := ℂ) (out y) (out x)
  add_left x y z := inner_add_right (𝕜 := ℂ) (out z) (out x) (out y)
  smul_left x y r := inner_smul_right (𝕜 := ℂ) (out y) (out x) (starRingEnd ℂ r)
def mkL (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : E →ₛₗ[starRingEnd ℂ] ConjSp E where
  toFun := mk
  map_add' _ _ := rfl
  map_smul' z x := by
    show z • x = starRingEnd ℂ (starRingEnd ℂ z) • x
    rw [Complex.conj_conj]
instance [FiniteDimensional ℂ E] : FiniteDimensional ℂ (ConjSp E) :=
  Module.Finite.of_surjective (mkL E) fun x => ⟨out x, rfl⟩
def map (f : E →L[ℂ] E) : ConjSp E →L[ℂ] ConjSp E where
  toFun x := mk (f (out x))
  map_add' x y := f.map_add (out x) (out y)
  map_smul' z x := f.map_smul (starRingEnd ℂ z) (out x)
  cont := f.cont
def unsub (V : Submodule ℂ (ConjSp E)) : Submodule ℂ E where
  carrier := {x | mk x ∈ V}
  add_mem' hx hy := V.add_mem hx hy
  zero_mem' := V.zero_mem
  smul_mem' z x hx := by
    have h := V.smul_mem (starRingEnd ℂ z) hx
    have e : mk (z • x) = starRingEnd ℂ z • mk x := (mkL E).map_smul' z x
    show mk (z • x) ∈ V
    rw [e]; exact h
end ConjSp
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def conjRep (σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)) :
    Matrix (Fin k) (Fin k) ℂ → (ConjSp H →L[ℂ] ConjSp H) :=
  fun g => ConjSp.map (σ (g.map star))
end GlobalTheory.ConjugateType


