-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.mem_of_map_mem_idealLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:32:36.382099+00:00
-- url     : https://prove2.me/submissions/7941b2b9-f376-4f19-a390-3eca810679e3

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Theorems.hex_37.hex_f4.Thm_GroundTheory_Global_Elliptic_mem_idealLattice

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
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {I : FractionalIdeal (𝓞 K)⁰ K} {x : K}
    (hx : σ x ∈ idealLattice σ I) : x ∈ I := by
  obtain ⟨y, hy, e⟩ := (mem_idealLattice σ).1 hx
  rwa [← σ.injective e]
end GroundTheory.Global.Elliptic
