-- Prove2me | Definitions.hex_22.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvalAtJetMap
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvalAtJetMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T01:26:48.172491+00:00
-- url     : https://prove2.me/theorems/22ddab22-f291-5a52-bc34-1c7bbe8cdea2
-- title:
--   Eval At Jet Map
-- statement:
--   Definitions and structural lemmas for Eval At Jet Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EvalAtJetMap.lean

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_e5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameValuesPolynomialDetStableHomogeneous
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KJInf Formalism.L2.Forms Formalism.BasicNotions MvPolynomial
noncomputable section
namespace GlobalTheory.KJInf.ClsVal
variable {ι : Type} [Fintype ι] {a b : ℕ}
end GlobalTheory.KJInf.ClsVal


