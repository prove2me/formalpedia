-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex.factorT_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:48:08.232209+00:00
-- url     : https://prove2.me/submissions/f5219bb2-c715-44fe-aa98-df036838ff29

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeIndex
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex
theorem _root_.solution (D : D7) (u : D.what₂.Word) :
    0 < (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f := by
  have hT : (1 : ℝ) < (D.mem u).A.T := by exact_mod_cast (D.mem u).A.T_prime.one_lt
  have hk : D.R.k ≠ 0 := by
    have := D.R.m_add_three_le_k
    omega
  have hTk : (1 : ℝ) < ((D.mem u).A.T : ℝ) ^ D.R.k := one_lt_pow₀ hT hk
  exact pow_pos (by linarith) _
end GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex
