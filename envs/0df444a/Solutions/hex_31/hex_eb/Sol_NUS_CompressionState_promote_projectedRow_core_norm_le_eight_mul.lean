-- Prove2me | solution 1 for NUS.CompressionState.promote_projectedRow_core_norm_le_eight_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:18:51.290891+00:00
-- url     : https://prove2.me/submissions/928673ae-e0c3-48d9-8ad3-89ad49976dc4

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_a6.hex_0b.Thm_NUS_CompressionState_promote_projectedRow_core_norm_le

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace CompressionState
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (T : Finset V) {M : ℤ}
    (hM : st.CoreBound M) (hM1 : 1 ≤ M) (t : Sym2 (Fin n)) :
    ∑ c : Sum C {v : V // v ∈ T},
        |(st.promote T).basis.repr (Submodule.Quotient.mk (S.rho P t))
          (Sum.inl c)| ≤ 8 * M := by
  refine le_trans (st.promote_projectedRow_core_norm_le T hM t) ?_
  linarith
end CompressionState
end NUS
