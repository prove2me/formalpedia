-- Prove2me | solution 1 for GlobalTheory.HeckeCompl.hecke_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:05:01.914586+00:00
-- url     : https://prove2.me/submissions/fc2b4aa8-9aed-4058-80d7-9d8fee2eea5b

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
import Definitions.hex_41.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralHeckeElementExists
import Theorems.hex_bf.hex_1c.Thm_GlobalTheory_HeckeCompl_mt_one
import Theorems.hex_cc.hex_2b.Thm_GlobalTheory_HeckeCompl_fin_one
import Theorems.hex_e2.hex_87.Thm_GlobalTheory_HeckeCompl_idem_fin
import Theorems.hex_4a.hex_a1.Thm_GlobalTheory_HeckeCompl_int_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_ed.hex_c0.Thm_GlobalTheory_LatDual_lamHat_selfDual_and_module
import Theorems.hex_d5.hex_7e.Thm_GlobalTheory_SplitPlace_mt_one
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.HeckeCompl
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt LamHat)
open Formalism.IndefR.Bridge (IsDC)
open scoped Matrix
variable {D : D7} {V : HSp D}
namespace GlobalTheory.HeckeCompl
theorem _root_.solution {e : Formalism.L2.Theta.AE D} (he : e * e = e) (ϖ : 𝓞 D.host.E) : IsHeckeElt V e (ϖ : D.host.E) 0 1 := by
  have hm := (GlobalTheory.LatDual.lamHat_selfDual_and_module V).2
  have h1 : finPart D 1 ∈ intAE D := by
    rw [map_one]; exact int_mem 1
  refine ⟨one_mem _, fun i j => ?_, fun y hy => ?_, fun y hy => ⟨_, hm _ (int_mem ϖ) y hy, ?_⟩, 1, 1, h1, h1, ?_, ?_⟩
  · rw [mt_one, sub_self, Matrix.zero_apply, mul_zero]
  · rw [fin_one, Matrix.one_mulVec]
    exact hm _ (GlobalTheory.AdIdem.idempotent_mem_intAE D _ (idem_fin he)) y hy
  · rw [fin_one, Matrix.one_mulVec]
  · rw [mul_one, mul_one]
  · rw [mt_one, Matrix.det_one, pow_zero, mul_one, mul_one]
end GlobalTheory.HeckeCompl
