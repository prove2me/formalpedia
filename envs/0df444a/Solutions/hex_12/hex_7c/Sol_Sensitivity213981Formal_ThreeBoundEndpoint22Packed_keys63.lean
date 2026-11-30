-- Prove2me | solution 1 for Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys63
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T00:44:56.398471+00:00
-- url     : https://prove2.me/submissions/fb8c3a6c-ae7f-41c6-a2dd-e0265bfc2936

import Definitions.hex_3e.hex_e0.Def_Sensitivity213981Formal_Endpoint22PackedTree063
import Definitions.hex_02.hex_2d.Def_Sensitivity213981Formal_Endpoint22RecordTreeData063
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
theorem keys63_0 : subtree63_0.checkKeys=true := by decide +kernel
theorem keys63_1 : subtree63_1.checkKeys=true := by decide +kernel
theorem keys63_2 : subtree63_2.checkKeys=true := by decide +kernel
theorem keys63_3 : subtree63_3.checkKeys=true := by decide +kernel
theorem keys63_4 : subtree63_4.checkKeys=true := by decide +kernel
theorem keys63_5 : subtree63_5.checkKeys=true := by decide +kernel
theorem keys63_6 : subtree63_6.checkKeys=true := by decide +kernel
theorem keys63_7 : subtree63_7.checkKeys=true := by decide +kernel
theorem keys63 : subtree63.checkKeys=true := by
  simp only [subtree63,Tree.checkKeys,keys63_0,keys63_1,keys63_2,keys63_3,keys63_4,keys63_5,keys63_6,keys63_7,Bool.and_self]


end ThreeBoundEndpoint22Packed

end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution :
@Eq.{1} Bool
  (Sensitivity213981Formal.ThreeBoundRelaxedPacked.Tree.checkKeys
    Sensitivity213981Formal.ThreeBoundEndpoint22Packed.subtree63)
  Bool.true := @Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys63
