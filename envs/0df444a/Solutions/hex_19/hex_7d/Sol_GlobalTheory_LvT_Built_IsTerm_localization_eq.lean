-- Prove2me | solution 1 for GlobalTheory.LvT.Built.IsTerm.localization_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:38:15.821295+00:00
-- url     : https://prove2.me/submissions/b67edc38-be8c-4ada-9126-958c3fa713cd

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_46.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeUnit
import Definitions.hex_cc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationFinOrderApply
import Definitions.hex_82.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnfoldingIsGoodCyclotomicInvariantReferenceLatti
import Definitions.hex_60.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VolqExistsPow
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntOfHomAt
import Definitions.hex_21.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfPow
import Definitions.hex_29.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BadPrimeNormPrimeNeLevelPrime
import Theorems.hex_81.hex_a3.Thm_GlobalTheory_LvT_Built_IsTerm_badPrimeNorm_prime_ne_levelPrime
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_6f.hex_6b.Thm_Formalism_UG_Final_HeckeUnit
import Theorems.hex_09.hex_13.Thm_GlobalTheory_CharVal_natCast_notMem_of_ne
import Theorems.hex_6f.hex_8a.Thm_GlobalTheory_ColPeriod_T_mem_of_piT_mem
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_ColPeriod_mem_divs
import Theorems.hex_65.hex_c8.Thm_GlobalTheory_ColPeriod_natCast_notMem_of_ne
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.IsTerm
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
open GlobalTheory.ColPeriod GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}
namespace GlobalTheory.LvT.Built.IsTerm
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hS : Pr.T u ∈ S) {n : ℕ}
    {N N' : Submodule (𝓞 X.E) (Sp X.E n)} (h : SameOff (Pr.vT u) N N') (P : rowSG Pr sel mu) :
    localization₂ P.1.asIdeal N = localization₂ P.1.asIdeal N' := by
  have h1 := badPrimeNorm_prime_ne_levelPrime hX hPr hsel hS P
  have h2 : ((Pr.T u : ℕ) : 𝓞 X.E) ∉ P.1.asIdeal :=
    natCast_notMem_of_ne (hPr.T_prime u) h1.1 h1.2.symm P.1 (Ideal.absNorm_mem _)
  refine h P.1 fun Q hQ => ?_
  have h3 := T_mem_of_piT_mem hPr u (GlobalTheory.ColPeriod.mem_divs hQ)
  refine ⟨fun e => h2 (e ▸ h3), fun e => h2 ?_⟩
  rw [e, mem_conjP, map_natCast]
  exact h3
end GlobalTheory.LvT.Built.IsTerm
