-- Prove2me | solution 1 for PI.NRL.e_mem_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:44:41.754679+00:00
-- url     : https://prove2.me/submissions/631bbc50-eda1-42f7-9cda-bca97bfe8406

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_94.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_DiffIdealNeBot
import Theorems.hex_11.hex_33.Thm_PI_NRL_one_mem_ddS_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.NRL
theorem _root_.solution (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hΛ : IsRowLat D F0 Λ) (a : Fin D.R.rS) : F0.e a ∈ Λ := by
  have hx : F0.e a ∈ XS D F0 := by
    apply Submodule.subset_span
    refine ⟨a, 1, ?_, (one_smul _ _).symm⟩
    have h1 := one_mem_ddS_neg D (D.R.rS - (a : ℕ))
    rwa [Nat.cast_sub a.isLt.le] at h1
  rw [← hΛ.2.2] at hx
  exact (Submodule.mem_inf.mp hx).1
end PI.NRL
