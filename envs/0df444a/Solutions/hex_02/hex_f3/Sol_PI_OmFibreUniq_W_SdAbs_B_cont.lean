-- Prove2me | solution 1 for PI.OmFibreUniq.W.SdAbs.B_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:05:13.197805+00:00
-- url     : https://prove2.me/submissions/161bd412-3bd3-43ff-89a2-eb6bec7789a7

import Mathlib
import Definitions.hex_f1.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SmulMemHermR
import Definitions.hex_a9.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExCore
import Definitions.hex_90.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExChar
import Definitions.hex_1e.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExAbs
import Theorems.hex_f5.hex_51.Thm_PI_OmFibreUniq_W_SdAbs_B_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmFibreUniq PI.OmFibreUniq.W PI.OmFibreUniq.W.SdAbs
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Topology Filter NumberField IsDedekindDomain
open PI.VolStabSW.SdUniqW PI.OmFibreUniq.W.SdCore PI.OmFibreUniq.W.SdChar
open scoped ENNReal
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
  {V : Type} [AddCommGroup V] [Module (Fv F v) V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul (Fv F v) V] [T2Space V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] (B : V → V → Fv F v)
namespace PI.OmFibreUniq.W.SdAbs
theorem _root_.solution (hBa : ∀ x x' y, B (x + x') y = B x y + B x' y)
    (hBs : ∀ (c : Fv F v) x y, B (c • x) y = c * B x y) (hBsym : ∀ x y, B x y = B y x)
    (hBc : ∀ x, Continuous (B x)) {ι : Type} [Fintype ι] (β β' : ι → V)
    (h1 : ∀ x, x = ∑ j, B x (β' j) • β j) : Continuous (fun p : V × V => B p.1 p.2) := by
  have e : (fun p : V × V => B p.1 p.2) = fun p => ∑ j, B (β' j) p.1 * B (β j) p.2 := by
    funext p
    rw [B_expand v B hBa hBs β β' h1]
    exact Finset.sum_congr rfl fun j _ => by rw [hBsym p.1 (β' j)]
  rw [e]
  exact continuous_finset_sum _ fun j _ =>
    ((hBc (β' j)).comp continuous_fst).mul ((hBc (β j)).comp continuous_snd)
end PI.OmFibreUniq.W.SdAbs
