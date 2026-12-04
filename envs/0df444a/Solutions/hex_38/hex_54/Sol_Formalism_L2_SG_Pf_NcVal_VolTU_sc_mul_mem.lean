-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.VolTU.sc_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:31:27.534041+00:00
-- url     : https://prove2.me/submissions/cd5b687e-39bd-48cf-baf9-68f8d9c93b23

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolTSt
import Definitions.hex_da.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolTUnit
import Theorems.hex_cf.hex_04.Thm_Formalism_L2_SG_Pf_NcVal_VolTU_mem_OEv
import Theorems.hex_53.hex_88.Thm_Formalism_L2_SG_Pf_NcVal_VolTU_sc_mul_eq_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.L2.SG.Pf.NcVal.VolTU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.NcVal.VolTU
theorem _root_.solution {c : Fv F v} (hc : c ∈ v.adicCompletionIntegers F) {x : Fv F v ⊗[F] E}
    (hx : x ∈ OEv (E := E) v) : sc (E := E) v c * x ∈ OEv (E := E) v := by
  rw [mem_OEv] at hx ⊢
  rw [sc_mul_eq_smul]
  have := (OS (E := E) v).smul_mem (⟨c, hc⟩ : v.adicCompletionIntegers F) hx
  exact this
end Formalism.L2.SG.Pf.NcVal.VolTU
