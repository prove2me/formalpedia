-- Prove2me | solution 2 for PI.VolStabS.two_ne_zero_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:47:54.826355+00:00
-- url     : https://prove2.me/submissions/b0eae4e5-df90-4110-844e-19a2034eef7a

import Mathlib
import Definitions.hex_00.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntL
import Definitions.hex_a2.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntD
import Definitions.hex_44.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntQ
import Definitions.hex_1f.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHL
import Definitions.hex_61.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCnt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) {σ : E →ₐ[F] E} (A : AntiB F E σ)
namespace PI.VolStabS
theorem _root_.solution (h2 : Valued.v (algebraMap F (Fv F v) 2) = 1) :
    (2 : 𝓞 F ⧸ v.asIdeal) ≠ 0 := by
  intro h0
  have hmem : (2 : 𝓞 F) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    first
      | (rw [map_ofNat]; exact h0)
      | exact h0
      | exact_mod_cast h0
  have hv : v.intValuation (2 : 𝓞 F) = 1 := by
    have e : algebraMap F (Fv F v) 2 = ((2 : F) : v.adicCompletion F) := rfl
    have e2 : (2 : F) = algebraMap (𝓞 F) F 2 := (map_ofNat _ 2).symm
    rw [e, IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation', e2,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at h2
    exact h2
  have hlt : v.intValuation (2 : 𝓞 F) < 1 := by
    first
      | exact (v.intValuation_lt_one_iff_mem _).2 hmem
      | exact (v.intValuation_lt_one_iff_dvd _).2 ((Ideal.dvd_span_singleton).2 hmem)
  exact absurd hv (ne_of_lt hlt)
end PI.VolStabS
