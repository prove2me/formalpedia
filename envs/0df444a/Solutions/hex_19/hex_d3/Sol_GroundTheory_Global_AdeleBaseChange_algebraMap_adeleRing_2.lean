-- Prove2me | solution 2 for GroundTheory.Global.AdeleBaseChange.algebraMap_adeleRing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:33.7786+00:00
-- url     : https://prove2.me/submissions/99c46c26-c8d1-4a13-a220-18d1e3a1dba4

import Mathlib
import Definitions.hex_22.hex_46.Def_GroundTheory_GlobalFields_Adele_BaseChange_AdeleEquiv
import Definitions.hex_0b.hex_b2.Def_GroundTheory_GlobalFields_Adele_BaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField TensorProduct Module Topology
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section
open GroundTheory.Global.AdeleBaseChange
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
attribute [local instance] Algebra.TensorProduct.rightAlgebra
theorem solution : algebraMap 𝔸[K] 𝔸[L] = adeleMap K L := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
