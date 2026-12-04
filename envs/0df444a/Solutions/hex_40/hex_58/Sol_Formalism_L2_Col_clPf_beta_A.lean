-- Prove2me | solution 1 for Formalism.L2.Col.clPf_beta_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:40:10.231599+00:00
-- url     : https://prove2.me/submissions/ede5f242-c598-490a-9266-0b2f061888bf

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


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
variable {k₀ rS r t : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hr : k₀ + rS < r) (ht : 0 < t) {A J : ℕ} (hA : A = r + J * t) {p p' : ℕ} (hp' : p' < A)
    (h : betaExponentOfRanks k₀ rS r t p ≤ betaExponentOfRanks k₀ rS r t p') : p < A := by
  subst hA
  by_cases hp : p < r
  · omega
  have hpr : ¬ p' < r → (p' - r) / t < J := fun h' => (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
  have h0 := Nat.zero_le ((p - r) / t)
  have h0' := Nat.zero_le ((p' - r) / t)
  have hp2 : (p - r) / t < J := by
    by_cases h' : p' < r
    · unfold betaExponentOfRanks symIdx at h
      split_ifs at h <;> omega
    · have h'' := hpr h'
      unfold betaExponentOfRanks symIdx at h
      split_ifs at h <;> omega
  have h3 := (Nat.div_lt_iff_lt_mul ht).mp hp2
  omega
end Formalism.L2.Col
