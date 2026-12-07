-- Prove2me | solution 2 for Formalism.L2.AlgTh.SC.mem_cLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:40:05.323599+00:00
-- url     : https://prove2.me/submissions/0c269d5c-866f-44e5-80a0-2329d8573d67

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_0d.hex_bd.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ScalarConst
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
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H
open Formalism.L2.AlgTh.SC
variable {n : Type} [Fintype n]
theorem solution {c : ℂ} {Λ : AddSubgroup (n → ℂ)} {y : n → ℂ} :
    y ∈ cLat c Λ ↔ ∃ x ∈ Λ, c • x = y := by 
  exact Iff.rfl
