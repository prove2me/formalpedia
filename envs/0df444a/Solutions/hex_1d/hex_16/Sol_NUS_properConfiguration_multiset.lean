-- Prove2me | solution 1 for NUS.properConfiguration_multiset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:25:04.423686+00:00
-- url     : https://prove2.me/submissions/08073da0-acb6-41fe-aec5-2600f1929c47

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {V : Type*} [DecidableEq V]
    (j : V) (ν : Multiset V) (hj : j ∉ ν) (hν : ν.card = 2) :
    (Sym2.equivMultiset V) (properConfiguration j ν hj hν).τ = ⟨ν, hν⟩ := by
  exact (Sym2.equivMultiset V).apply_symm_apply _
end NUS
