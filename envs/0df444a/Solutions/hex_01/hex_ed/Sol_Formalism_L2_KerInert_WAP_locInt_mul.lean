-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.locInt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:16:36.377245+00:00
-- url     : https://prove2.me/submissions/1c535648-260d-4bd5-be43-211daf337499

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_da.hex_57.Thm_Formalism_L2_KerInert_WAP_mul_notMem
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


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
variable {v : HeightOneSpectrum (𝓞 (fixF E))}
namespace Formalism.L2.KerInert.WAP
theorem _root_.solution {e₁ e₂ : E} (h₁ : LocInt v e₁) (h₂ : LocInt v e₂) : LocInt v (e₁ * e₂) := by
  obtain ⟨a₁, s₁, hs₁, h₁⟩ := h₁
  obtain ⟨a₂, s₂, hs₂, h₂⟩ := h₂
  refine ⟨a₁ * a₂, s₁ * s₂, mul_notMem hs₁ hs₂, ?_⟩
  rw [map_mul, map_mul, map_mul, ← h₁, ← h₂]
  ring
end Formalism.L2.KerInert.WAP
