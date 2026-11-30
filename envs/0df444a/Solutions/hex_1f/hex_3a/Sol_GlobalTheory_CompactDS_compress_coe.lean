-- Prove2me | solution 1 for GlobalTheory.CompactDS.compress_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:19:17.489174+00:00
-- url     : https://prove2.me/submissions/60adc30f-1257-4b8a-be95-43f0e2f9a5a7

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct InnerProductSpace Kronecker
open GlobalTheory GlobalTheory.CompactDS
variable {N : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
namespace GlobalTheory.CompactDS
theorem _root_.solution {T : Matrix (Fin N) (Fin N) ℂ → (E →L[ℂ] E)} {S : Submodule ℂ E}
    (hS : IsKStableOn (allPos N) T S) {g : Matrix (Fin N) (Fin N) ℂ} (hg : g ∈ Formalism.REAL.Kset (allPos N)) (x : S) :
    (compress T S g x : E) = T g x := by
  have : compress T S g x = S.orthogonalProjectionOnto ((⟨T g x, hS g hg x x.2⟩ : S) : E) := rfl
  rw [this, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
end GlobalTheory.CompactDS
