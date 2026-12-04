-- Prove2me | Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
-- name    : Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:16:46.444126+00:00
-- url     : https://prove2.me/theorems/97705c62-d7d4-5b28-8f1e-24f86a0299fb
-- title:
--   Alternating Form Standard Hermitian
-- statement:
--   Definitions and structural lemmas for Alternating Form Standard Hermitian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
section Formal
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Formal
section Inj
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Inj
section Halves
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]
section Mod
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
end Mod
variable {ι : Type} [Fintype ι] {a b : ℕ}
end Halves
section Lifts
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
end Lifts
section TwHomS
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end TwHomS
section Norm
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Norm
section TwDual
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
end TwDual
section Vol
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
end Vol
section VolumeCarry
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
variable {a b : ℕ}
end VolumeCarry
section Direct
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Direct
section DirectL
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end DirectL
namespace Test
def H1 : Sesq ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun z w => z * (starRingEnd ℂ) w)
    (by intro x y w; ring) (by intro c x w; simp only [smul_eq_mul, RingHom.id_apply]; ring)
    (by intro x y w; simp only [map_add]; ring) (by intro c x w; simp only [smul_eq_mul, map_mul]; ring)
def Lp (p : ℝ) : AddSubgroup ℂ where
  carrier := {z | (∃ m : ℤ, z.re = p * m) ∧ ∃ n : ℤ, z.im = n / p}
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨⟨m, hm⟩, n, hn⟩ ⟨⟨m', hm'⟩, n', hn'⟩
    exact ⟨⟨m + m', by rw [Complex.add_re, hm, hm']; push_cast; ring⟩, ⟨n + n', by rw [Complex.add_im, hn, hn']; push_cast; ring⟩⟩
  neg_mem' := by
    rintro x ⟨⟨m, hm⟩, n, hn⟩
    exact ⟨⟨-m, by rw [Complex.neg_re, hm]; push_cast; ring⟩, ⟨-n, by rw [Complex.neg_im, hn]; push_cast; ring⟩⟩
def α1 (z : ℂ) : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I * ((z.re * z.im : ℝ) : ℂ))
end Test
end Formalism.L2.Ker


