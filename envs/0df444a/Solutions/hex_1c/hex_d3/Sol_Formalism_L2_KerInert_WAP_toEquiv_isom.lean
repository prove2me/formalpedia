-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.toEquiv_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:06:34.447436+00:00
-- url     : https://prove2.me/submissions/ae4bd883-3409-40a9-b4a0-b5072be421fe

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_be.hex_78.Thm_Formalism_L2_KerInert_WAP_toEquiv_apply
import Theorems.hex_2c.hex_cc.Thm_Formalism_L2_KerInert_wa_hStd_apply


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
namespace Formalism.L2.KerInert.WAP
theorem _root_.solution {n : ℕ} (γ : GL (Fin n) E) (hγ : star (γ : Matrix (Fin n) (Fin n) E) * γ = 1) :
    toEquiv γ ∈ PI.UG.isom (PI.UG.hStd E n) := by
  intro x y
  rw [toEquiv_apply, toEquiv_apply, wa_hStd_apply, wa_hStd_apply]
  have hd : ∀ z w : Fin n → E, Formalism.BasicNotions.stdH E n z w = star z ⬝ᵥ w := fun z w => rfl
  rw [hd, hd, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose,
    hγ, Matrix.one_mulVec]
end Formalism.L2.KerInert.WAP
