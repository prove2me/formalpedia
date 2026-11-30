-- Prove2me | solution 1 for GlobalTheory.FourCopiesIso.linearIndependent_of_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:06:00.400129+00:00
-- url     : https://prove2.me/submissions/b7cb9dc7-9a14-4341-b466-babd0e0ccb2e

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImaginaryQuadraticFieldStructure
import Definitions.hex_ff.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyIsoKG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Ker Matrix
open scoped BigOperators
open GlobalTheory GlobalTheory.FourCopiesIso
namespace GlobalTheory.FourCopiesIso
theorem _root_.solution {K V J : Type} [Field K] [AddCommGroup V] [Module K V]
    (h : V → V →ₗ[K] K) (v : J → V) (h0 : ∀ i, h (v i) (v i) ≠ 0) (ho : ∀ i j, i ≠ j → h (v j) (v i) = 0) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s g hs j hj
  have := congrArg (h (v j)) hs
  rw [map_sum, map_zero, Finset.sum_eq_single j] at this
  · rw [map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (h0 j)
  · intro i _ hij
    rw [map_smul, ho i j hij, smul_zero]
  · intro e; exact absurd hj e
end GlobalTheory.FourCopiesIso
