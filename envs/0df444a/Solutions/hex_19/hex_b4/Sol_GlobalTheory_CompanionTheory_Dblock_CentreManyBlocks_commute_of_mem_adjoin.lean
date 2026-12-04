-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks.commute_of_mem_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:06:55.243928+00:00
-- url     : https://prove2.me/submissions/797fec57-7128-4911-affd-907aaf2cbed2

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_f9.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliPolynomialCoefficientsIdeal
import Definitions.hex_4b.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDeterminantPolynomialCoefficients
import Definitions.hex_fb.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliOperatorsCommute
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
import Definitions.hex_66.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GlRelationsDerivativePreserved
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Dblock GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks
open GlobalTheory.CompanionTheory.Dblock.CentreBlocks
namespace GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] {T : Set A} {x w : A}
    (h : ∀ t ∈ T, Commute t x) (hw : w ∈ Algebra.adjoin ℂ T) : Commute w x := by
  have hle : Algebra.adjoin ℂ T ≤ Subalgebra.centralizer ℂ ({x} : Set A) := by
    refine Algebra.adjoin_le fun t ht => ?_
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact (h t ht).symm.eq
  have : Commute x w := (Subalgebra.mem_centralizer_iff ℂ).1 (hle hw) x rfl
  exact this.symm
end GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks
