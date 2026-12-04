-- Prove2me | solution 1 for Formalism.L2.Col.clPf_S_mulL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:57:24.684062+00:00
-- url     : https://prove2.me/submissions/7800da84-dc5b-4310-a8e7-68b0239c0720

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Theorems.hex_23.hex_7c.Thm_Formalism_L2_Col_clPf_consec_mulL
import Theorems.hex_58.hex_32.Thm_Formalism_L2_Col_clPf_cons_eps
import Theorems.hex_ff.hex_9d.Thm_Formalism_L2_Col_clPf_cons_k
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hr : k₀ + rS < r) {N A : ℕ} (hrA : r ≤ A) (hAN : A ≤ N) {G X : ℕ → ℕ → k}
    (hG : clPfPat k₀ rS r t N N G) (hX : clPfPat k₀ rS r t N A X) :
    clPfS k₀ r (clPfMul N G X) = clPfS k₀ r G + clPfS k₀ r X := by
  unfold clPfS
  have e1 : ∑ i ∈ Finset.range (k₀ - 1), clPfMul N G X i (i + 1) =
      ∑ i ∈ Finset.range (k₀ - 1), (G i (i + 1) + X i (i + 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    exact clPf_consec_mulL hr hrA hAN hG hX (by omega) (clPf_cons_eps (by omega))
  have e2 : ∑ i ∈ Finset.range (r - k₀ - 1), clPfMul N G X (k₀ + i) (k₀ + i + 1) =
      ∑ i ∈ Finset.range (r - k₀ - 1), (G (k₀ + i) (k₀ + i + 1) + X (k₀ + i) (k₀ + i + 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    exact clPf_consec_mulL hr hrA hAN hG hX (by omega) clPf_cons_k
  rw [e1, e2, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring
end Formalism.L2.Col
