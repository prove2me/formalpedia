-- Prove2me | solution 1 for Formalism.IndefR.Fin.idemAt_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:46:28.317128+00:00
-- url     : https://prove2.me/submissions/29131211-1651-409d-9c84-18d52417636c

import Definitions.hex_05.hex_22.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemOrth
import Definitions.hex_f3.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PsiTrCoreApprox
import Definitions.hex_f6.hex_ab.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DecompositionAlmostEverywhere
import Definitions.hex_1e.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin
theorem _root_.solution {P : HeightOneSpectrum (𝓞 D.host.E)} {e : AE D} (he : Formalism.L2.NTheta.IsIdemAt e P) : e ≠ 0 := by
  intro h0
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
  apply (he.2 x hx0).1 hxP
  rw [h0, zero_mul, map_zero]; exact zero_mem _
end Formalism.IndefR.Fin
