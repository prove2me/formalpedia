-- Prove2me | Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
-- name    : GroundTheory_PAdicHodge_SenTateCharStep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:15:04.893232+00:00
-- url     : https://prove2.me/theorems/6cf8f643-ff42-506e-9c2e-81413554cba3
-- title:
--   Sen Tate Char Step
-- statement:
--   Definitions and structural lemmas for Sen Tate Char Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharStep.lean

import Mathlib
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel Polynomial Module
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K]
def galOver (M : IntermediateField K (PadicAlgCl p)) (σ : Gal(PadicAlgCl p/K))
    (hσ : σ ∈ M.fixingSubgroup) : PadicAlgCl p ≃ₐ[M] PadicAlgCl p :=
  { σ.toRingEquiv with
    commutes' := fun m => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ m m.2 }
variable (M M' : IntermediateField K (PadicAlgCl p)) (hMM' : M ≤ M') [FiniteDimensional K M']
  {τ : Gal(PadicAlgCl p/K)} (hτM : τ ∈ M.fixingSubgroup)
  (hτp : τ ^ p ∈ M'.fixingSubgroup) (hτ1 : τ ∉ M'.fixingSubgroup)
  (hgen : ∀ σ ∈ M.fixingSubgroup, ∃ j : ℕ, ∀ y ∈ M', σ y = (τ ^ j) y)
section Embeddings
variable {M M'} {hMM'}
variable (hMM') in

def stepEmb (hτM : τ ∈ M.fixingSubgroup) (j : ℕ) :
    IntermediateField.extendScalars hMM' →ₐ[M] PadicAlgCl p :=
  (galOver M (τ ^ j) (pow_mem hτM j)).toAlgHom.comp (IntermediateField.extendScalars hMM').val
instance isAlgClosure_padicAlgCl_over (E : IntermediateField K (PadicAlgCl p)) :
    IsAlgClosure E (PadicAlgCl p) :=
  haveI : Algebra.IsAlgebraic K (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) E⟩
end Embeddings
variable {M M'} {hMM'}
end SenTateChar
end GroundTheory.PAdicHodge


