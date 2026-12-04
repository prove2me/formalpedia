-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.extUH_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:27:33.640888+00:00
-- url     : https://prove2.me/submissions/38167332-4806-43c6-b3ac-1c382078e1e5

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2
theorem _root_.solution : Function.Injective (extUH (E := E) hN) := by
  subst hN
  intro a b h
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  have h1 : extE a.1 (incl E n x) = extE b.1 (incl E n x) := congrArg (fun g : UF E (n + 1) => g.1 (incl E n x)) h
  have h2 := congrArg (initL E n) h1
  rwa [initL_extE, initL_extE, initL_incl] at h2
end GlobalTheory.Mem.Col2
