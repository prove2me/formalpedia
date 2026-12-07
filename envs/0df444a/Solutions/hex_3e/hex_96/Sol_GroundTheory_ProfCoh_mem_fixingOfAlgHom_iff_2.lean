-- Prove2me | solution 2 for GroundTheory.ProfCoh.mem_fixingOfAlgHom_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:04.93193+00:00
-- url     : https://prove2.me/submissions/f5c54c8e-fceb-44da-a8ea-39c80f31bbe6

import Mathlib
import Definitions.hex_53.hex_a7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeDefs
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
import Definitions.hex_09.hex_97.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_CompactSupport
import Definitions.hex_36.hex_c3.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeMackey
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.SemiLocal
universe u
noncomputable section
variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {v : HeightOneSpectrum (𝓞 F)} (j : L →ₐ[F] AlgebraicClosure (v.adicCompletion F))
omit [NumberField L]
theorem solution (σ : Gal(AlgebraicClosure (v.adicCompletion F) / v.adicCompletion F)) :
    σ ∈ fixingOfAlgHom j ↔ ∀ l, σ (j l) = j l := by 
  exact Iff.rfl
