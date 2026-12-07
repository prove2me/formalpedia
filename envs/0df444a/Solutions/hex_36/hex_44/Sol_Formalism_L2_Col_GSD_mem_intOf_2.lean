-- Prove2me | solution 2 for Formalism.L2.Col.GSD.mem_intOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:22.298948+00:00
-- url     : https://prove2.me/submissions/dc001ad9-68af-4c58-a4b3-e72a9ccac0be

import Mathlib
import Definitions.hex_dc.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_ClassSumBridge
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.DivisionValues Formalism.L2.DIV
attribute [instance] GSD.grpG GSD.actD GSD.addV GSD.modV GSD.modOV GSD.towV GSD.finιV GSD.decιV
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
theorem solution (N : S.D → Submodule (𝓞 K) S.V) (φ : S.EqFun) :
    φ ∈ S.intOf N ↔ ∀ d, (φ : S.D → S.V) d ∈ N d := by 
  exact Iff.rfl
