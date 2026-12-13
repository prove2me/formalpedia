-- Prove2me | solution 2 for GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:34.967715+00:00
-- url     : https://prove2.me/submissions/88f682da-87be-4330-9fca-9717dd31e032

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
theorem solution (t : L ⊗[K] FiniteAdeleRing (𝓞 K) K) :
    finiteTensorHomeomorph K L t = finiteTensorEquiv K L t := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold finiteTensorHomeomorph; try unfold finiteTensorEquiv; first | rfl | simp_all | ring | omega | grind | aesop)
