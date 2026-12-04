-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.mloc_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:47:29.688926+00:00
-- url     : https://prove2.me/submissions/a8049f96-b04b-420d-9b06-7f8967129db8

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_a5.hex_bd.Thm_Formalism_L2_KerInert_WAP_locInt_sub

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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.WAP
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {v : HeightOneSpectrum (𝓞 (fixF E))} {n : ℕ}
namespace Formalism.L2.KerInert.WAP
theorem _root_.solution {M N : Matrix (Fin n) (Fin n) E} (hM : MLoc v M) (hN : MLoc v N) : MLoc v (M - N) := fun i j => by
  rw [Matrix.sub_apply]
  exact locInt_sub (hM i j) (hN i j)
end Formalism.L2.KerInert.WAP
