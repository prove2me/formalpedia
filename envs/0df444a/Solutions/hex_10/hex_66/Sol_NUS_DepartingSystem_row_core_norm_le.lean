-- Prove2me | solution 1 for NUS.DepartingSystem.row_core_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:05:09.924192+00:00
-- url     : https://prove2.me/submissions/96cb815f-8de4-4648-b57a-ad9f87c1463a

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_73.hex_4f.Thm_NUS_CompressionState_projectedRow_core_norm_le

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.DepartingSystem
theorem _root_.solution (st : CompressionState S P C V) {M : ℤ}
    (hM : st.CoreBound M) (D : DepartingSystem P st.blocks) (e : OrderedDistinct V) :
    ∑ c : C, |st.basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inl c)| ≤
      4 * M :=
  st.projectedRow_core_norm_le hM (D.t e)
end NUS.DepartingSystem
