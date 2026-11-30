-- Prove2me | solution 1 for GlobalTheory.ClassFin.det_mem_subring_of_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:27:45.235566+00:00
-- url     : https://prove2.me/submissions/cfcb44e2-38af-462c-afcd-fd0fc5e92c24

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_95.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsFiniteAdeleLikePairElementary
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SpecialLinearClassNumberOneAdelic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
namespace GlobalTheory.ClassFin
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R] (R₀ : Subring R)
    (k : Matrix ι ι R) (hk : ∀ i j, k i j ∈ R₀) : k.det ∈ R₀ := by
  rw [Matrix.det_apply']
  exact R₀.sum_mem fun σ _ => R₀.mul_mem (intCast_mem R₀ _) (R₀.prod_mem fun i _ => hk _ _)
end GlobalTheory.ClassFin
