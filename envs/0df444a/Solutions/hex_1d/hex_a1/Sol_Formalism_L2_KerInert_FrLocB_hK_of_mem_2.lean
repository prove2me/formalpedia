-- Prove2me | solution 2 for Formalism.L2.KerInert.FrLocB.hK_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:45:55.115718+00:00
-- url     : https://prove2.me/submissions/ad2d969a-2b8a-43ca-9fed-b06dc04a0257

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_f4.hex_5a.Thm_Formalism_L2_KerInert_FrLocB_isInt_cast
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_51.hex_bd.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_mm_unimod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable (D : D7)
namespace Formalism.L2.KerInert.FrLocB
theorem _root_.solution {x y : D.host.E} (hx : x ∈ AAs D) (hy : y ∈ AAs D) : IsIntegral ℤ (G0.hK D x y) := by
  obtain ⟨c, hc⟩ := (SD.mm_unimod D x).1 hx y hy
  show IsIntegral ℤ (Algebra.trace D.host.K D.host.E (x * D.host.conj y))
  rw [← hc]
  exact isInt_cast c.2
end Formalism.L2.KerInert.FrLocB
