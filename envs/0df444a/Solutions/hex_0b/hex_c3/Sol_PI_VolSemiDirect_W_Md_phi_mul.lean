-- Prove2me | solution 1 for PI.VolSemiDirect.W.Md.phi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:57:01.230259+00:00
-- url     : https://prove2.me/submissions/9efbb75d-4d06-482a-95b6-a8b6ccc3f16e

import Mathlib
import Definitions.hex_c1.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModDefs
import Definitions.hex_cc.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ReflectionFixesNormal
import Definitions.hex_65.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModUni
import Definitions.hex_c5.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModComp
import Definitions.hex_0e.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HeisenbergCoordinatesMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.Md
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {r : ℕ} {P : Frame E M r} {T : F}
variable (hσσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J) (hP : P.IsStd σ J T) (h2 : (2 : E) ≠ 0)
include hσσ hJ hP h2
namespace PI.VolSemiDirect.W.Md
theorem _root_.solution (n₀ n : FrameUnipotentSubgroup R σ J P) :
    wv (phiW hσσ hJ hP (n₀ * n)) = wv (phiW hσσ hJ hP n₀) + wv (phiW hσσ hJ hP n) ∧
      phiSv hσσ hJ hP (n₀ * n) = phiSv hσσ hJ hP n₀ + phiSv hσσ hJ hP n +
        betaM R σ J (wv (phiW hσσ hJ hP n₀)) (wv (phiW hσσ hJ hP n)) := by
  have hl : lin R σ J ((n₀ * n : FrameUnipotentSubgroup R σ J P) : HA R σ J) =
      Lr σ J P T (wv (phiW hσσ hJ hP n₀) + wv (phiW hσσ hJ hP n))
        (phiSv hσσ hJ hP n₀ + phiSv hσσ hJ hP n +
          betaM R σ J (wv (phiW hσσ hJ hP n₀)) (wv (phiW hσσ hJ hP n))) := by
    refine LinearMap.ext fun v => ?_
    rw [Subgroup.coe_mul, lin_mul, lin_eq_Lr hσσ hJ hP n₀, lin_eq_Lr hσσ hJ hP n,
      Lr_comp hσσ hJ hP h2 (w := wv (phiW hσσ hJ hP n₀)) (w' := wv (phiW hσσ hJ hP n))
      (fun a => (phiW hσσ hJ hP n₀ a).2) (fun a => (phiW hσσ hJ hP n a).2)]
  exact phi_of_lin hσσ hJ hP (n₀ * n)
    (fun a => (Wsub R σ J P).add_mem (phiW hσσ hJ hP n₀ a).2 (phiW hσσ hJ hP n a).2) _ hl
end PI.VolSemiDirect.W.Md
