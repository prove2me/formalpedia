-- Prove2me | solution 1 for GlobalTheory.VacFamily.frMove_mul_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:19:13.132892+00:00
-- url     : https://prove2.me/submissions/481a38ed-ff25-4bb5-a0a3-0a03845978ee

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_d5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CplxOfFrame
import Definitions.hex_6c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrame
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Definitions.hex_b3.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompAtMtMul
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicVacuumReadsMultipleClassicalVacuumStatement
import Definitions.hex_68.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormAdelicClassicalVacuumFactorEqStatement
import Definitions.hex_56.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationRealMovesFrameDetCharStatement
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmulStatement
import Definitions.hex_92.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVacuumMultiplierConstantPerLattice
import Theorems.hex_dd.hex_44.Thm_GlobalTheory_VacFamily_compAt_fin
import Theorems.hex_de.hex_8b.Thm_GlobalTheory_RatAut_compAt_fin
import Theorems.hex_0d.hex_dc.Thm_GlobalTheory_RealWeil_compAt_fin
import Theorems.hex_7b.hex_b6.Thm_GlobalTheory_UnitaryChar_compAt_mt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacFamily
namespace GlobalTheory.VacFamily
theorem _root_.solution {D : D7} (θ : InfFam D) (W : HSp D) (X : Data D.host.E W.rank)
    (u : GA D W) {k : GA D W} (hk : k ∈ GfC W) (x : Frame X.Ψ W.rank) :
    frMove θ W rfl X (u * k) x = frMove θ W rfl X u x := by
  funext τ
  have e : realM θ (Formalism.L2.Theta.mt W (u * k)) τ.1 = realM θ (Formalism.L2.Theta.mt W u) τ.1 := by
    unfold realM
    split_ifs with h
    · rw [GlobalTheory.UnitaryChar.compAt_mt_mul, compAt_fin θ W hk, Matrix.mul_one]
    · rfl
  unfold frMove
  rw [e]
end GlobalTheory.VacFamily
