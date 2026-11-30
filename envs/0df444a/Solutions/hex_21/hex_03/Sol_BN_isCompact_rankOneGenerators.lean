-- Prove2me | solution 1 for BN.isCompact_rankOneGenerators
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:06:58.664786+00:00
-- url     : https://prove2.me/submissions/551f5d14-8517-401b-8312-bae6118b9cd9

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Theorems.hex_7f.hex_8b.Thm_BN_continuous_vecMulVec_self
import Theorems.hex_10.hex_e5.Thm_BN_isCompact_nonnegativeUnitSphere

set_option autoImplicit true
open Matrix Set Filter
open scoped Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution : IsCompact (rankOneGenerators (n := n)) :=
  isCompact_nonnegativeUnitSphere.image continuous_vecMulVec_self
end BN
