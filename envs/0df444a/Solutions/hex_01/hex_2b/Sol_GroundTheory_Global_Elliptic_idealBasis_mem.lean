-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.idealBasis_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:37:32.852148+00:00
-- url     : https://prove2.me/submissions/8b4eb0fe-f99d-41d2-ac8b-3c1cf9501be6

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Theorems.hex_dd.hex_a2.Thm_GroundTheory_Global_Elliptic_mem_span_idealBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
omit [IsTotallyComplex K]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (i : Fin 2) :
    idealBasis hK I i ∈ (I : FractionalIdeal (𝓞 K)⁰ K) :=
  (mem_span_idealBasis hK).1 (Submodule.subset_span ⟨i, rfl⟩)
end GroundTheory.Global.Elliptic
