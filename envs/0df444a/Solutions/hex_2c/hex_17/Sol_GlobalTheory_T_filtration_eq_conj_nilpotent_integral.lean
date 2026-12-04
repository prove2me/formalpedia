-- Prove2me | solution 1 for GlobalTheory.T.filtration_eq_conj_nilpotent_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:27:20.700997+00:00
-- url     : https://prove2.me/submissions/62f2374c-072f-469c-a91d-666a760baa1b

import Mathlib
import Definitions.hex_6f.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationEqConjNilpotentIntegral
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_06.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationEqConjNilpotentIntegralStatement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_bf.hex_d4.Thm_P2M_GlobalTheory_CompanionTheory_IwJac_FiltTop_filt_top__45e713179544
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ϖ : kˣ), ord k ϖ = 1 → ∀ x : Fin n → ℤ, StrictAnti x → filt ϖ x n = (nO k n).map (MulAut.conj (tor ϖ x)).toMonoidHom := by
  first | exact @GlobalTheory.CompanionTheory.IwJac.FiltTop.filt_top' | exact GlobalTheory.CompanionTheory.IwJac.FiltTop.filt_top' | (intros; apply GlobalTheory.CompanionTheory.IwJac.FiltTop.filt_top' <;> assumption)
end _root_.GlobalTheory.T
