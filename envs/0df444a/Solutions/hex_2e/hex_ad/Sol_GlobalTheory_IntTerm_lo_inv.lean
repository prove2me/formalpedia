-- Prove2me | solution 1 for GlobalTheory.IntTerm.lo_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:55:25.797533+00:00
-- url     : https://prove2.me/submissions/f92aed64-62b0-4026-a2d0-79e3df0b2193

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_fc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtMatInjective
import Theorems.hex_ff.hex_7d.Thm_GlobalTheory_IntTerm_up_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob Formalism.MainNotions.S
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
theorem solution {m : ℕ} {l : Matrix (Fin m) (Fin m) E} (hl : IsLo l) : IsLo l⁻¹ := by
  have := up_inv (u := lᵀ) fun i j => ⟨(hl j i).1, fun e => (hl j i).2 e.symm⟩
  rw [← Matrix.transpose_nonsing_inv] at this
  exact fun i j => ⟨(this j i).1, fun e => (this j i).2 e.symm⟩
