-- Prove2me | solution 1 for GlobalTheory.EquivariantEuclideanComplex.ext_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:16:49.400513+00:00
-- url     : https://prove2.me/submissions/a1381f56-d422-4640-9c96-fa17c12c49bd

import Mathlib
import Definitions.hex_75.hex_dd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxToPkgFamIn
import Definitions.hex_d4.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_RationalTransitionKernel
import Definitions.hex_b4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantEuclideanComplex
import Theorems.hex_1b.hex_56.Thm_GlobalTheory_EquivariantEuclideanComplex_cpt_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Matrix InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.EquivariantEuclideanComplex
open Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Cx GlobalTheory.IndefiniteRowSideFullHecke.RationalTransitionKernel
variable {K : Type} [Field K] [NumberField K] [StarRing K] (v : InfinitePlace K)
variable {E : Type} [AddCommGroup E] [Module ℂ E]
namespace GlobalTheory.EquivariantEuclideanComplex
theorem _root_.solution {n : ℕ} {f g : (Fin n → ℂ) →ₗ[ℂ] E}
    (h : ∀ x : Fin n → K, f (cpt v.embedding x) = g (cpt v.embedding x)) : f = g := by
  rw [← lin_basis f, ← lin_basis g]
  congr 1
  funext i
  rw [← cpt_single v i, h]
end GlobalTheory.EquivariantEuclideanComplex
