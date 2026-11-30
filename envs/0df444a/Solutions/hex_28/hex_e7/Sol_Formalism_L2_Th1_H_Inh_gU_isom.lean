-- Prove2me | solution 1 for Formalism.L2.Th1.H.Inh.gU_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:45:28.993339+00:00
-- url     : https://prove2.me/submissions/db6fd556-8b6f-4d62-9733-12e6509310c2

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Theorems.hex_08.hex_aa.Thm_Formalism_L2_Th1_H_Inh_block_diag_smul_one
import Theorems.hex_a5.hex_11.Thm_Formalism_L2_Th1_H_Inh_smulU_isom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)
variable (n : Type) [Fintype n] [DecidableEq n]
namespace Formalism.L2.Th1.H.Inh
theorem _root_.solution : IsIsom (matH (blk4 (((Formalism.L2.Th1.F.area L7 : ℝ) : ℂ)⁻¹ • (1 : Matrix n n ℂ))))
    (stdH L7 (Fin 4 × n)) (gU n : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) := by
  intro x y
  rw [block_diag_smul_one]
  exact smulU_isom (Fin 4 × n) x y
end Formalism.L2.Th1.H.Inh
