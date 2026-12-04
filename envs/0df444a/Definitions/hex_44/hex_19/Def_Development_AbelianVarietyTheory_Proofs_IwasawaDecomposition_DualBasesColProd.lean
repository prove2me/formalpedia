-- Prove2me | Definitions.hex_44.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualBasesColProd
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualBasesColProd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:59:45.503879+00:00
-- url     : https://prove2.me/theorems/441913c8-9e5d-5db2-a8c3-735813531d24
-- title:
--   Dual Bases Col Prod
-- statement:
--   Definitions and structural lemmas for Dual Bases Col Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DualBasesColProd.lean

import Mathlib
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncreasingRowChoicePerColumn
import Theorems.hex_df.hex_a7.Thm_Formalism_GradedWeylDivisibility_fockQBilin
import Theorems.hex_87.hex_bf.Thm_Formalism_GradedWeylDivisibility_fockQPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace GlobalTheory.WeylLatDualProof
def fockQRight {σ : Type} (f : MvPolynomial σ ℚ) : MvPolynomial σ ℚ →ₗ[ℚ] ℚ where
  toFun g := Formalism.GradedWeylDivisibility.fockQ f g
  map_add' g g' := by
    show Formalism.GradedWeylDivisibility.fockQ f (g + g') = Formalism.GradedWeylDivisibility.fockQ f g + Formalism.GradedWeylDivisibility.fockQ f g'
    rw [(Formalism.GradedWeylDivisibility.fockQPos σ f _).1, (Formalism.GradedWeylDivisibility.fockQBilin σ g g' f 1).1, (Formalism.GradedWeylDivisibility.fockQPos σ g f).1,
      (Formalism.GradedWeylDivisibility.fockQPos σ g' f).1]
  map_smul' c g := by
    show Formalism.GradedWeylDivisibility.fockQ f (c • g) = c • Formalism.GradedWeylDivisibility.fockQ f g
    rw [smul_eq_mul, (Formalism.GradedWeylDivisibility.fockQPos σ f _).1, (Formalism.GradedWeylDivisibility.fockQBilin σ g 0 f c).2, (Formalism.GradedWeylDivisibility.fockQPos σ g f).1]
end GlobalTheory.WeylLatDualProof


