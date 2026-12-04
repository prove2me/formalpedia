-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_NcVal_VolUL_volTProdU_of__72227fdc452f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:49:00.761499+00:00
-- url     : https://prove2.me/submissions/d4c02d79-2da1-4424-ba43-7fe9396e941f

import Mathlib
import Definitions.hex_d2.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUHaar
import Definitions.hex_0f.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolTProd
import Definitions.hex_6d.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolULeaf
import Theorems.hex_ec.hex_f7.Thm_Formalism_L2_SG_Pf_NcVal_VolUL_sd_facts
import Theorems.hex_2f.hex_3f.Thm_Formalism_L2_SG_Pf_NcVal_VolUL_volTAff_of
import Theorems.hex_db.hex_90.Thm_Formalism_L2_SG_Pf_NcVal_VolUL_volTO_meas
import Theorems.hex_4e.hex_0b.Thm_Formalism_L2_SG_Pf_NcVal_VolUL_volTUSet_meas
import Theorems.hex_1f.hex_d5.Thm_Formalism_L2_SG_Pf_NcVal_volTProdU_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.VolUL
open Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
open scoped ENNReal NNReal TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.NcVal.VolUL
theorem _root_.solution (hψ : IsCharAF F ψ) (hfin : Module.finrank F E = 2) (hann : AnnAt (E := E) ψ v)
    (hd : absV v (dV v) = 1) {g : ℕ} (hg0 : g ≠ 0) (hg : absV v (g : Fv F v) = (g : ℝ)⁻¹) (r : ℕ) :
    VolTProdU (E := E) ψ v g r := by
  obtain ⟨-, hS, hO⟩ := sd_facts ψ v hψ hfin hann hd (UIdx r)
  exact volTProdU_of ψ v g r (volTUSet_meas v hg0 r) (volTO_meas v (UIdx r))
    (volTAff_of ψ v hψ hfin hann hd hg0 hg (UIdx r)) hO
end Formalism.L2.SG.Pf.NcVal.VolUL
