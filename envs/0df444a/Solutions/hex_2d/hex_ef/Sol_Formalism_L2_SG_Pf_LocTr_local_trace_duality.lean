-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocTr.local_trace_duality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:23:34.156348+00:00
-- url     : https://prove2.me/submissions/213e49dd-d3c7-48bb-9263-f3e4914822ab

import Mathlib
import Definitions.hex_2b.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondStd
import Definitions.hex_6d.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiffGenLoc
import Definitions.hex_bb.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocTrDual
import Theorems.hex_7e.hex_86.Thm_Formalism_L2_SG_Pf_LocTr_bwd
import Theorems.hex_85.hex_14.Thm_Formalism_L2_SG_Pf_LocTr_fwd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors WithZero
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocTr
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.LocTr
theorem _root_.solution : Formalism.L2.SG.Pf.CondStd.LocTrDual := by
  intro F _ _ v x
  exact ⟨fwd v x, fun h y hy q hq => bwd v x h y hy q hq⟩
end Formalism.L2.SG.Pf.LocTr
