-- Prove2me | solution 1 for Formalism.L2.AlgTh.SC.mem_cLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:39:07.999382+00:00
-- url     : https://prove2.me/submissions/e0964901-f84e-4f4a-90d5-d4f4104dece6

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_0d.hex_bd.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ScalarConst
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H
open Formalism.L2.AlgTh.SC
variable {n : Type} [Fintype n]
namespace Formalism.L2.AlgTh.SC
theorem _root_.solution {c : ℂ} {Λ : AddSubgroup (n → ℂ)} {y : n → ℂ} :
    y ∈ cLat c Λ ↔ ∃ x ∈ Λ, c • x = y := by
  simp [cLat, imgLat, AddSubgroup.mem_map]
end Formalism.L2.AlgTh.SC
