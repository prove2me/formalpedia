-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.card_indexColorGeneratorFinset_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T18:34:06.435141+00:00
-- url     : https://prove2.me/submissions/6a26638d-ddf7-4919-9589-1d2b49b59b94

import Definitions.hex_f9.hex_52.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_PrasadSpecialization
import Definitions.hex_0e.hex_1d.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Order_Reduction
import Definitions.hex_98.hex_c1.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_ApartmentCompletion
import Definitions.hex_30.hex_11.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_BuildingQuotient
import Definitions.hex_97.hex_e2.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_CayleyClique
import Definitions.hex_a4.hex_bb.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_SimplicialChain
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Definitions.hex_f6.hex_5c.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_QuotientComplex
import Theorems.hex_c1.hex_82.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_card_buildingRelationTupleFinset_le

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open Finset
namespace QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem _root_.solution
    (P : BasePrime) (r : Rank) (level k : Nat) :
    (indexColorGeneratorFinset P r level k).card ≤
      indexGeneratorBound P r ^ r.matrixRank := by
  exact (Finset.card_image_le.trans
    (card_buildingRelationTupleFinset_le P r))
end QEC.Coding.HighDimensionalExpander.CartwrightSteger
