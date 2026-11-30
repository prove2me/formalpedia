-- Prove2me | solution 1 for Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys29
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T00:37:40.619843+00:00
-- url     : https://prove2.me/submissions/71b677b4-b27f-47b0-8199-44c7eeefbe1b

import Definitions.hex_bc.hex_7f.Def_Sensitivity213981Formal_Endpoint22PackedTree029
import Definitions.hex_a0.hex_8c.Def_Sensitivity213981Formal_Endpoint22RecordTreeData029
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
theorem keys29_0 : subtree29_0.checkKeys=true := by decide +kernel
theorem keys29_1 : subtree29_1.checkKeys=true := by decide +kernel
theorem keys29_2 : subtree29_2.checkKeys=true := by decide +kernel
theorem keys29_3 : subtree29_3.checkKeys=true := by decide +kernel
theorem keys29_4 : subtree29_4.checkKeys=true := by decide +kernel
theorem keys29_5 : subtree29_5.checkKeys=true := by decide +kernel
theorem keys29_6 : subtree29_6.checkKeys=true := by decide +kernel
theorem keys29_7 : subtree29_7.checkKeys=true := by decide +kernel
theorem keys29 : subtree29.checkKeys=true := by
  simp only [subtree29,Tree.checkKeys,keys29_0,keys29_1,keys29_2,keys29_3,keys29_4,keys29_5,keys29_6,keys29_7,Bool.and_self]


end ThreeBoundEndpoint22Packed

end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution :
@Eq.{1} Bool
  (Sensitivity213981Formal.ThreeBoundRelaxedPacked.Tree.checkKeys
    Sensitivity213981Formal.ThreeBoundEndpoint22Packed.subtree29)
  Bool.true := @Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys29
