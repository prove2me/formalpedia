-- Prove2me | solution 1 for Formalism.L2.Col.clPf_sum_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:33:20.132592+00:00
-- url     : https://prove2.me/submissions/c2e48018-0d10-4335-a707-7d96801b06db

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
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {M : Type} [AddCommMonoid M] (b t : ℕ) (f : ℕ → M) :
    ∑ v : Fin t, f (b + v.1) = ∑ u ∈ Finset.Ico b (b + t), f u := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact Fin.sum_univ_eq_sum_range (fun v => f (b + v)) t
end Formalism.L2.Col
