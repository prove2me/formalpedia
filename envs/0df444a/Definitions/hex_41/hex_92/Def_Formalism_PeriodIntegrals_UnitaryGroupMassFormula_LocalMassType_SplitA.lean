-- Prove2me | Definitions.hex_41.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitA
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitA
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:40:36.790135+00:00
-- url     : https://prove2.me/theorems/4192467b-94ae-5cda-908f-1c88059e7a41
-- title:
--   Split A
-- statement:
--   Definitions and structural lemmas for Split A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/SplitA.lean

import Definitions.hex_a9.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SatSplit
import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE
import Theorems.hex_00.hex_eb.Thm_PI_LocMassTypU_inclR_mem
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
namespace PI.LocMassTypS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
open scoped TensorProduct
open PI.LocMassTypW
section Gen
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {e : A}
theorem idem_mul_compl (he : e * e = e) : e * (1 - e) = 0 := by
  rw [mul_sub, mul_one, he, sub_self]
theorem compl_idem (he : e * e = e) : (1 - e) * (1 - e) = 1 - e := by
  rw [sub_mul, one_mul, idem_mul_compl he, sub_zero]
theorem linInd (he : e * e = e) (h0 : e ≠ 0) (h1 : e ≠ 1) : LinearIndependent K ![e, 1 - e] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1' : (1 - e) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hs : s • e = 0 := by
    have := congrArg (· * e) hst
    simp only [add_mul, smul_mul_assoc, he, mul_comm (1 - e) e, idem_mul_compl he, smul_zero,
      add_zero, zero_mul] at this
    exact this
  have ht : t • (1 - e) = 0 := by
    have := congrArg (· * (1 - e)) hst
    simp only [add_mul, smul_mul_assoc, idem_mul_compl he, compl_idem he, smul_zero,
      zero_add, zero_mul] at this
    exact this
  exact ⟨(smul_eq_zero.1 hs).resolve_right h0, (smul_eq_zero.1 ht).resolve_right h1'⟩
variable [FiniteDimensional K A] (h2 : Module.finrank K A = 2) (he : e * e = e) (h0 : e ≠ 0)
  (h1 : e ≠ 1)
def B : Module.Basis (Fin 2) K A :=
  basisOfLinearIndependentOfCardEqFinrank (linInd he h0 h1) (by simp [h2])
theorem B_apply (i : Fin 2) : B h2 he h0 h1 i = ![e, 1 - e] i := by
  simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
def c1 (x : A) : K := (B h2 he h0 h1).repr x 0
def c2 (x : A) : K := (B h2 he h0 h1).repr x 1
theorem decomp (x : A) : x = c1 h2 he h0 h1 x • e + c2 h2 he h0 h1 x • (1 - e) := by
  have := (B h2 he h0 h1).sum_repr x
  rw [Fin.sum_univ_two, B_apply, B_apply] at this
  simpa [c1, c2] using this.symm
theorem mul_e (x : A) : x * e = c1 h2 he h0 h1 x • e := by
  conv_lhs => rw [decomp h2 he h0 h1 x]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, he, mul_comm (1 - e) e, idem_mul_compl he,
    smul_zero, add_zero]
theorem mul_ce (x : A) : x * (1 - e) = c2 h2 he h0 h1 x • (1 - e) := by
  conv_lhs => rw [decomp h2 he h0 h1 x]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, idem_mul_compl he, compl_idem he, smul_zero,
    zero_add]
include h0 in
theorem uniq1 {c d : K} (h : c • e = d • e) : c = d := smul_left_injective K h0 h
include h1 in
theorem uniq2 {c d : K} (h : c • (1 - e) = d • (1 - e)) : c = d :=
  smul_left_injective K (sub_ne_zero.2 (Ne.symm h1)) h
def p1 : A →+* K where
  toFun := c1 h2 he h0 h1
  map_one' := uniq1 h0 (by rw [← mul_e h2 he h0 h1, one_mul, one_smul])
  map_mul' x y := uniq1 h0 (by
    rw [← mul_e h2 he h0 h1, mul_assoc, mul_e h2 he h0 h1 y, mul_smul_comm, mul_e h2 he h0 h1 x,
      smul_smul, mul_comm])
  map_zero' := uniq1 h0 (by rw [← mul_e h2 he h0 h1, zero_mul, zero_smul])
  map_add' x y := uniq1 h0 (by
    rw [← mul_e h2 he h0 h1, add_mul, mul_e h2 he h0 h1 x, mul_e h2 he h0 h1 y, add_smul])
def p2 : A →+* K where
  toFun := c2 h2 he h0 h1
  map_one' := uniq2 h1 (by rw [← mul_ce h2 he h0 h1, one_mul, one_smul])
  map_mul' x y := uniq2 h1 (by
    rw [← mul_ce h2 he h0 h1, mul_assoc, mul_ce h2 he h0 h1 y, mul_smul_comm, mul_ce h2 he h0 h1 x,
      smul_smul, mul_comm])
  map_zero' := uniq2 h1 (by rw [← mul_ce h2 he h0 h1, zero_mul, zero_smul])
  map_add' x y := uniq2 h1 (by
    rw [← mul_ce h2 he h0 h1, add_mul, mul_ce h2 he h0 h1 x, mul_ce h2 he h0 h1 y, add_smul])
end Gen
section Split
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F))
attribute [local instance] LocMassOrdSF.finDim_FE
theorem oev_one : (1 : Fv F v ⊗[F] E) ∈ OEv (E := E) v := by
  have := PI.LocMassTypU.inclR_mem (E := E) v 1
  simpa using this
theorem oev_mul {a b : Fv F v ⊗[F] E} (ha : a ∈ OEv (E := E) v) (hb : b ∈ OEv (E := E) v) :
    a * b ∈ OEv (E := E) v := by
  change a ∈ Submodule.span (v.adicCompletionIntegers F)
    ((fun x : 𝓞 E => inclR (F := F) (Fv F v) (x : E)) '' Set.univ) at ha
  change b ∈ Submodule.span (v.adicCompletionIntegers F)
    ((fun x : 𝓞 E => inclR (F := F) (Fv F v) (x : E)) '' Set.univ) at hb
  change a * b ∈ Submodule.span (v.adicCompletionIntegers F)
    ((fun x : 𝓞 E => inclR (F := F) (Fv F v) (x : E)) '' Set.univ)
  induction ha using Submodule.span_induction with
  | mem a' ha' =>
    obtain ⟨α, -, rfl⟩ := ha'
    induction hb using Submodule.span_induction with
    | mem b' hb' =>
      obtain ⟨β, -, rfl⟩ := hb'
      exact Submodule.subset_span ⟨α * β, trivial, by simp [map_mul]⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
def OEvR : Subring (Fv F v ⊗[F] E) where
  carrier := OEv (E := E) v
  mul_mem' := oev_mul v
  one_mem' := oev_one v
  add_mem' := PI.LocMassTypU.oev_add v
  zero_mem' := PI.LocMassTypU.oev_zero v
  neg_mem' := PI.LocMassTypU.oev_neg v
def cm : E ⊗[F] Fv F v ≃ₐ[F] Fv F v ⊗[F] E := Algebra.TensorProduct.comm F E (Fv F v)
end Split
end PI.LocMassTypS


