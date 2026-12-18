-- Prove2me | solution 1 for GlobalTheory.RingChain.RingDesc.mv_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:09:17.041211+00:00
-- url     : https://prove2.me/submissions/c62b6d90-0d4a-4ecd-8a45-42a8e82fced4

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExt
import Definitions.hex_e1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeComapFiniteProjectiveSpan
import Definitions.hex_1b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPresentationDescends
import Definitions.hex_f0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPresentationBaseChange
import Definitions.hex_86.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulAdd
import Definitions.hex_0e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeIff
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenerators
import Definitions.hex_b6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFp
import Theorems.hex_b0.hex_a9.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_one
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.RingDesc
namespace GlobalTheory.RingChain.RingDesc
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {h : ℕ} (x : Fin h → A) : mv g 1 x = piMap g _ x := by
  rw [mv, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec]; rfl
end GlobalTheory.RingChain.RingDesc
