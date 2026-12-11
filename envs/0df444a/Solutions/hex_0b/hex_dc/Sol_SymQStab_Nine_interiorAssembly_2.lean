-- Prove2me | solution 2 for SymQStab.Nine.interiorAssembly
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:23:10.328278+00:00
-- url     : https://prove2.me/submissions/d5d884da-2e19-49a8-bdbb-699543bebe7c

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    SlabCover → SlabTransitivity → InteriorStrict := by
  intro hcov htrans
  have h : ∀ p ∈ Q9Slabs, MonotoneSlabStrict p.1 p.2 := hcov
  simp only [Q9Slabs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36⟩
  exact htrans _ _ _ h0 (htrans _ _ _ h1 (htrans _ _ _ h2 (htrans _ _ _ h3
    (htrans _ _ _ h4 (htrans _ _ _ h5 (htrans _ _ _ h6 (htrans _ _ _ h7
    (htrans _ _ _ h8 (htrans _ _ _ h9 (htrans _ _ _ h10 (htrans _ _ _ h11
    (htrans _ _ _ h12 (htrans _ _ _ h13 (htrans _ _ _ h14 (htrans _ _ _ h15
    (htrans _ _ _ h16 (htrans _ _ _ h17 (htrans _ _ _ h18 (htrans _ _ _ h19
    (htrans _ _ _ h20 (htrans _ _ _ h21 (htrans _ _ _ h22 (htrans _ _ _ h23
    (htrans _ _ _ h24 (htrans _ _ _ h25 (htrans _ _ _ h26 (htrans _ _ _ h27
    (htrans _ _ _ h28 (htrans _ _ _ h29 (htrans _ _ _ h30 (htrans _ _ _ h31
    (htrans _ _ _ h32 (htrans _ _ _ h33 (htrans _ _ _ h34 (htrans _ _ _ h35 h36)))))))))))))))))))))))))))))))))))
