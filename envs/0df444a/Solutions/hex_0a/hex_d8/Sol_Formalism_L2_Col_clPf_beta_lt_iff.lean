-- Prove2me | solution 1 for Formalism.L2.Col.clPf_beta_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:54:28.270059+00:00
-- url     : https://prove2.me/submissions/07e17ab6-df29-4866-8707-6046a3c2ddf6

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA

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
theorem _root_.solution (hr : k₀ + rS < r) (p : ℕ) : betaExponentOfRanks k₀ rS r t p < r ↔ p < r := by
  unfold betaExponentOfRanks symIdx
  have h0 := Nat.zero_le ((p - r) / t)
  split_ifs <;> constructor <;> intro _ <;> omega
end Formalism.L2.Col
