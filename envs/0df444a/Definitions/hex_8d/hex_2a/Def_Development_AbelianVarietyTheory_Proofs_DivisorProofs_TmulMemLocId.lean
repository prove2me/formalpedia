-- Prove2me | Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:15:14.197275+00:00
-- url     : https://prove2.me/theorems/8d2a3d0c-5f94-5007-9193-356505a1991d
-- title:
--   Tmul Mem Loc Id
-- statement:
--   Definitions and structural lemmas for Tmul Mem Loc Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TmulMemLocId.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LocIdeal
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def locId (v : Pl F) (𝔞 : FractionalIdeal (𝓞 E)⁰ E) : AddSubgroup (Fv F v ⊗[F] E) :=
  AddSubgroup.closure {z | ∃ a ∈ v.adicCompletionIntegers F, ∃ x ∈ 𝔞, z = a ⊗ₜ[F] x}
theorem tmul_mem_locId {v : Pl F} {𝔞 : FractionalIdeal (𝓞 E)⁰ E} {a : Fv F v} (ha : a ∈ v.adicCompletionIntegers F)
    {x : E} (hx : x ∈ 𝔞) : a ⊗ₜ[F] x ∈ locId v 𝔞 :=
  AddSubgroup.subset_closure ⟨a, ha, x, hx, rfl⟩
example (v : Pl F) : locId v (0 : FractionalIdeal (𝓞 E)⁰ E) = ⊥ := by
  rw [locId, AddSubgroup.closure_eq_bot_iff]
  rintro _ ⟨a, -, x, hx, rfl⟩
  rw [(FractionalIdeal.mem_zero_iff _).1 hx, TensorProduct.tmul_zero]
  rfl
example (v : Pl F) : (1 : Fv F v ⊗[F] E) ∈ locId v (1 : FractionalIdeal (𝓞 E)⁰ E) :=
  tmul_mem_locId (one_mem _) (FractionalIdeal.one_mem_one _)
end GlobalTheory.LocIdeal
end


