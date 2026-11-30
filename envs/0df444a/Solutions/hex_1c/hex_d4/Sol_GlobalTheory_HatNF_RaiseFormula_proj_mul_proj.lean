-- Prove2me | solution 1 for GlobalTheory.HatNF.RaiseFormula.proj_mul_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:37:30.031683+00:00
-- url     : https://prove2.me/submissions/7387b5b7-43c7-40ae-96e2-27aa91684601

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_d7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProjRaisingProjEqSmul
import Theorems.hex_55.hex_31.Thm_GlobalTheory_HatNF_RaiseFormula_kap_mul_proj
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.RaiseFormula
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
omit [StarRing A]
namespace GlobalTheory.HatNF.RaiseFormula
theorem _root_.solution (κ : (M.Ty P → ℂ) →ₐ[ℂ] A) {ρ ρ' : M.Ty P} (h : ρ' ≠ ρ) :
    NF.proj κ ρ' * NF.proj κ ρ = 0 := by
  have := kap_mul_proj κ (fun x => if x = ρ' then 1 else 0) ρ
  rw [if_neg (Ne.symm h), zero_smul] at this
  exact this
end GlobalTheory.HatNF.RaiseFormula
