-- Prove2me | solution 1 for Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys88
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T01:31:24.173979+00:00
-- url     : https://prove2.me/submissions/d14e2913-c2ce-4b22-a765-f327bdf61ec5

import Definitions.hex_d0.hex_7c.Def_Sensitivity213981Formal_Endpoint22PackedTree088
import Definitions.hex_ea.hex_b9.Def_Sensitivity213981Formal_Endpoint22RecordTreeData088
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_50.hex_ba.Def_Sensitivity213981Formal_RelaxedPackedTreeMatch
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith


namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ThreeBoundEndpoint22Packed
open ThreeBoundRelaxedPacked
theorem keys88_0 : subtree88_0.checkKeys=true := by decide +kernel
theorem keys88_1 : subtree88_1.checkKeys=true := by decide +kernel
theorem keys88_2 : subtree88_2.checkKeys=true := by decide +kernel
theorem keys88_3 : subtree88_3.checkKeys=true := by decide +kernel
theorem keys88_4 : subtree88_4.checkKeys=true := by decide +kernel
theorem keys88_5 : subtree88_5.checkKeys=true := by decide +kernel
theorem keys88_6 : subtree88_6.checkKeys=true := by decide +kernel
theorem keys88_7 : subtree88_7.checkKeys=true := by decide +kernel
theorem keys88 : subtree88.checkKeys=true := by
  simp only [subtree88,Tree.checkKeys,keys88_0,keys88_1,keys88_2,keys88_3,keys88_4,keys88_5,keys88_6,keys88_7,Bool.and_self]


end ThreeBoundEndpoint22Packed

end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution :
@Eq.{1} Bool
  (Sensitivity213981Formal.ThreeBoundRelaxedPacked.Tree.checkKeys
    Sensitivity213981Formal.ThreeBoundEndpoint22Packed.subtree88)
  Bool.true := @Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys88
