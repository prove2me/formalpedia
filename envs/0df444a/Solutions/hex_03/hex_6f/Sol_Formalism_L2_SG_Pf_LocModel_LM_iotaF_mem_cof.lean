-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.LM.iotaF_mem_cof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:06:04.909147+00:00
-- url     : https://prove2.me/submissions/7e184528-15e5-4a15-89e8-d0d913e9fd5e

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Theorems.hex_81.hex_b0.Thm_Formalism_L2_SG_Pf_LocModel_LM_memO_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel Formalism.L2.SG.Pf.LocModel.LM
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.LocModel.LM
theorem _root_.solution (D : Formalism.BasicNotions.D7) (x : D.host.F) :
    ∀ᶠ p in Filter.cofinite, (D.s.atP p).ιF x ∈ 𝒪[(D.s.atP p).Fp] := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 D.host.F) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hI : Ideal.span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb0
  have hfin := Ideal.finite_factors hI
  filter_upwards [hfin.compl_mem_cofinite] with p hp
  have hbp : b ∉ p.asIdeal := by
    intro h
    apply hp
    show p.asIdeal ∣ Ideal.span {b}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact h
  have hvb : p.valuation D.host.F (algebraMap (𝓞 D.host.F) D.host.F b) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    first
    | exact (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff (v := p)).2 hbp
    | (apply le_antisymm (p.intValuation_le_one _)
       rw [← not_lt, IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
       exact hbp)
    | (apply le_antisymm (p.intValuation_le_one _)
       rw [← not_lt, IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_dvd,
         Ideal.dvd_span_singleton]
       exact hbp)
  have hva : p.valuation D.host.F (algebraMap (𝓞 D.host.F) D.host.F a) ≤ 1 := by
    first
    | exact p.valuation_le_one a
    | exact p.valuation_le_one (K := D.host.F) a
  rw [memO_iff, ← map_one (D.s.atP p).ιF, (D.s.atP p).val, map_one, map_div₀, hvb, div_one]
  exact hva
end Formalism.L2.SG.Pf.LocModel.LM
