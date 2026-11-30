-- Prove2me | solution 1 for GroundTheory.Automorphic.Adele2.finiteFourier2_finiteTensor2_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:18:34.836311+00:00
-- url     : https://prove2.me/submissions/e48c2b0c-40ae-4b62-b6c7-c5f4bbe387a5

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
import Theorems.hex_5f.hex_09.Thm_GroundTheory_Automorphic_Adele2_finiteTensor2_mem
import Theorems.hex_6f.hex_85.Thm_GroundTheory_Automorphic_Adele2_finiteFourier2_finiteTensor2
import Theorems.hex_f0.hex_e9.Thm_GroundTheory_Global_finiteFourier_mem_finiteSchwartzBruhat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing Matrix nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace GroundTheory.Automorphic.Adele2
theorem _root_.solution {g : Fin 2 → 𝔸ᶠ[K] → ℂ}
    (hg : ∀ i, g i ∈ finiteSchwartzBruhat K) :
    finiteFourier2 K (finiteTensor2 g) ∈ finiteSchwartzBruhat2 K := by
  rw [finiteFourier2_finiteTensor2]
  exact finiteTensor2_mem fun i ↦ finiteFourier_mem_finiteSchwartzBruhat (hg i)
end GroundTheory.Automorphic.Adele2
