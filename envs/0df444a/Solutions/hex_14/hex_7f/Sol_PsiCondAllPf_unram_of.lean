-- Prove2me | solution 1 for PsiCondAllPf.unram_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:48:12.654543+00:00
-- url     : https://prove2.me/submissions/9179a78e-c381-40b2-a5fd-5c826a299b1a

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.S
open PsiCondAllPf
variable {F : Type} [Field F] [NumberField F]
namespace PsiCondAllPf
theorem _root_.solution (p : ℕ) (hp : p.Prime) (v : HeightOneSpectrum (𝓞 F))
    (hv : ((p : ℕ) : 𝓞 F) ∈ v.asIdeal)
    (he : (Ideal.span {(p : ℤ)}).ramificationIdx' v.asIdeal = 1) : Algebra.IsUnramifiedAt ℤ v.asIdeal := by
  have hmem : v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) := by
    rw [Formalism.L2.SG.Pf.TypedLoc.primesOver_eq F hp]
    exact ⟨v, hv, rfl⟩
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hmem.2
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (p := Ideal.span {(p : ℤ)}) (q := v.asIdeal)
    (Formalism.L2.SG.Pf.TypedLoc.span_p_ne_bot hp)] at he
  exact (Algebra.isUnramifiedAt_iff_of_isDedekindDomain (R := ℤ)).2 he
end PsiCondAllPf
