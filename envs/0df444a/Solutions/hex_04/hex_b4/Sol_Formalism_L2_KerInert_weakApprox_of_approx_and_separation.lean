-- Prove2me | solution 1 for Formalism.L2.KerInert.weakApprox_of_approx_and_separation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:26:22.340948+00:00
-- url     : https://prove2.me/submissions/36bca2d1-6d61-46ea-91a6-31b03cd49da2

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_e2.hex_f6.Thm_Formalism_L2_KerInert_weak_approximation_places
import Theorems.hex_51.hex_c1.Thm_Formalism_L2_KerInert_weakApprox_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert
namespace Formalism.L2.KerInert
theorem _root_.solution : WeakApprox := weakApprox_of weak_approximation_places
end Formalism.L2.KerInert
