-- Prove2me | solution 1 for UpperTheory.Esk.ModulusCharacterLemmas.away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T18:29:29.806641+00:00
-- url     : https://prove2.me/submissions/fc6a0e4e-d8de-44ae-ace5-d651e84d0a84

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_78.hex_5e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfGMod
import Theorems.hex_8f.hex_d5.Thm_UpperTheory_Esk_ModulusCharacterLemmas_val_exp
import Theorems.hex_01.hex_db.Thm_UpperTheory_Esk_ModulusCharacterLemmas_norm_eq
import Theorems.hex_97.hex_dd.Thm_UpperTheory_Esk_ModulusCharacterLemmas_normV_eq
import Theorems.hex_e4.hex_63.Thm_UpperTheory_Esk_ModulusCharacterLemmas_nu_nat
import Theorems.hex_ea.hex_f9.Thm_UpperTheory_Esk_ModulusCharacterLemmas_not_dvd
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_f4.hex_03.Thm_Formalism_L2_Col_GFamS_Ev_norm_eq
import Theorems.hex_4c.hex_39.Thm_Formalism_L2_Col_GFam_Ev_norm_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_83.hex_7b.Thm_GlobalTheory_BetaAdd_norm_eq
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_CuspRep_CuspSub_IsUnitary_norm_eq
import Theorems.hex_fd.hex_82.Thm_GlobalTheory_LocM_KF_norm_eq
import Theorems.hex_49.hex_f0.Thm_GlobalTheory_MatchParts_norm_eq
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_3c.hex_87.Thm_GlobalTheory_NormSign_norm_eq
import Theorems.hex_d5.hex_23.Thm_GlobalTheory_ToricDistribution_normV_eq
import Theorems.hex_b9.hex_e6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_norm_eq
import Theorems.hex_0e.hex_a4.Thm_UpperTheory_HF_Formalism_HC_HostRaw_Inert_not_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ModulusCharacterLemmas
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.Esk.ModulusCharacterLemmas
theorem _root_.solution {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (w : Pl F) (h : ((l : ℕ) : 𝓞 F) ∉ w.asIdeal)
    {x : w.adicCompletion F} (hx : x ≠ 0) : nu ι (‖x‖ : ℂ) = 1 := by
  obtain ⟨m, hm⟩ := val_exp hx
  rw [norm_eq w hm, Complex.ofReal_zpow, Complex.ofReal_natCast, map_zpow₀, ← normV_eq, nu_nat ι (not_dvd w h),
    one_zpow]
end UpperTheory.Esk.ModulusCharacterLemmas
