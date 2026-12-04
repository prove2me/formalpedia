-- Prove2me | solution 1 for GlobalTheory.AdTh.MovedDatum.mulVec_finVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:56:39.243323+00:00
-- url     : https://prove2.me/submissions/d2a5f048-abda-434d-a76d-ec0c77d3a378

import Mathlib
import Definitions.hex_53.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirstStatement
import Definitions.hex_61.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevelStatement
import Definitions.hex_6b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPointSmulIntegralOfFourierCoeffNeZeroStatement
import Definitions.hex_9b.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubIdempotentSmulMemLatticeStatement
import Definitions.hex_8e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentSumConjSumOrthogonalDvdStatement
import Definitions.hex_94.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicMatrixMemLatticeOfColumnsStatement
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a3.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignSecond
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.MovedDatum
variable {D : D7}
namespace GlobalTheory.AdTh.MovedDatum
theorem _root_.solution (W : HSp D) (k g : GA D W) (v : Fin W.rank → D.host.E) (hv : v ∈ latG W g) :
    (finHom W k).1 *ᵥ finVec W v ∈ latGHat W (k * g) := by
  have hadd : ∀ x y, finVec W (x + y) = finVec W x + finVec W y := fun x y =>
    funext fun i => TensorProduct.tmul_add _ _ _
  have hzero : finVec W 0 = 0 := funext fun i => TensorProduct.tmul_zero _ _
  have key : ∀ c : 𝓞 D.host.E, (finHom W k).1 *ᵥ finVec W (c • v) ∈ latGHat W (k * g) := by
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, ha, v, ⟨z, hz, hv⟩, rfl⟩ := hw
      intro c
      refine AddSubgroup.subset_closure ⟨(c : D.host.E) * a,
        Submodule.smul_mem (D.host.AA : Submodule (𝓞 D.host.E) D.host.E) c ha, _, ⟨z, hz, rfl⟩, ?_⟩
      have e1 : finVec W (c • a • v) =
          ((1 : Af D.host.F) ⊗ₜ[D.host.F] ((c : D.host.E) * a)) • finVec W v := by
        funext i
        change (1 : Af D.host.F) ⊗ₜ[D.host.F] ((c : D.host.E) * (a * v i)) = _ * ((1 : Af D.host.F) ⊗ₜ[D.host.F] v i)
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_assoc]
      rw [e1, Matrix.mulVec_smul, ← hv, map_mul, Units.val_mul, Matrix.mulVec_mulVec]
      rfl
    | zero => intro c; rw [smul_zero, hzero, Matrix.mulVec_zero]; exact zero_mem _
    | add x y _ _ hx hy => intro c; rw [smul_add, hadd, Matrix.mulVec_add]; exact add_mem (hx c) (hy c)
    | smul a x _ hx => intro c; rw [smul_smul]; exact hx _
  have := key 1
  rwa [one_smul] at this
end GlobalTheory.AdTh.MovedDatum
