-- Prove2me | Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T19:23:00.679425+00:00
-- url     : https://prove2.me/theorems/6a57412f-d511-5d06-ab84-1d439fb70fa1
-- title:
--   Algebra Map Int Mem Int Ad
-- statement:
--   Definitions and structural lemmas for Algebra Map Int Mem Int Ad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/AlgebraMapIntMemIntAd.lean

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_46.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_AdeleIntA_int_R
import Theorems.hex_17.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_AdeleIntA_mem_of_isInt
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
namespace PI.IwaMeasEx.Nrm
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open Formalism.MainNotions.S
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem inclE_mem {a : E} (ha : a ∈ Formalism.UG.intOE E) : Formalism.UG.inclE (F := F) (Af F) a ∈ IntAf F E :=
  Subring.subset_closure (Or.inl ⟨⟨a, ha⟩, rfl⟩)
variable (F E) in

def trT : E ⊗[F] Af F →ₗ[F] Af F :=
  TensorProduct.lift ((LinearMap.lsmul F (Af F)).comp (Algebra.trace F E))
theorem trT_tmul (e : E) (t : Af F) :
    trT F E (e ⊗ₜ[F] t) = algebraMap F (Af F) (Algebra.trace F E e) * t := by
  simp [trT, Algebra.smul_def]
theorem algebraMap_int_mem_intAd (c : 𝓞 F) :
    algebraMap F (Af F) (algebraMap (𝓞 F) F c) ∈ Formalism.UG.intAd F := fun v =>
  Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory.AdeleIntA.int_R v c
theorem trT_mem (z : E ⊗[F] Af F) (hz : z ∈ IntAf F E) : trT F E z ∈ Formalism.UG.intAd F := by
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  let f : 𝓞 E →ₐ[ℤ] E ⊗[F] Af F :=
    ((Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap (𝓞 E) E)).toIntAlgHom
  let g : Formalism.UG.intAd F →ₐ[ℤ] E ⊗[F] Af F :=
    ((Algebra.TensorProduct.includeRight (R := F) (A := E) (B := Af F)).toRingHom.comp
      (Formalism.UG.intAd F).subtype).toIntAlgHom
  let ψ := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have hle : IntAf F E ≤ ψ.toRingHom.range := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨⟨x, ⟨o, rfl⟩⟩, rfl⟩ | ⟨y, rfl⟩)
    · refine ⟨o ⊗ₜ 1, ?_⟩
      show ψ (o ⊗ₜ 1) = _
      rw [Algebra.TensorProduct.lift_tmul]
      show (algebraMap (𝓞 E) E o ⊗ₜ[F] (1 : Af F)) * ((1 : E) ⊗ₜ[F] (((1 : Formalism.UG.intAd F) : Af F))) = _
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, OneMemClass.coe_one]
    · refine ⟨1 ⊗ₜ y, ?_⟩
      show ψ (1 ⊗ₜ y) = _
      rw [Algebra.TensorProduct.lift_tmul]
      show (algebraMap (𝓞 E) E 1 ⊗ₜ[F] (1 : Af F)) * ((1 : E) ⊗ₜ[F] ((y : Af F))) = _
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, map_one]
  obtain ⟨w, rfl⟩ := hle hz
  clear hz
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul o y =>
    have h1 : ψ.toRingHom (o ⊗ₜ y) = (algebraMap (𝓞 E) E o) ⊗ₜ[F] (y : Af F) := by
      show ψ (o ⊗ₜ y) = _
      rw [Algebra.TensorProduct.lift_tmul]
      show (algebraMap (𝓞 E) E o ⊗ₜ[F] (1 : Af F)) * ((1 : E) ⊗ₜ[F] ((y : Af F))) = _
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h1, trT_tmul]
    have hint : IsIntegral ℤ (Algebra.trace F E (algebraMap (𝓞 E) E o)) :=
      Algebra.isIntegral_trace (RingOfIntegers.isIntegral_coe o)
    obtain ⟨c, hc⟩ := IsIntegralClosure.isIntegral_iff (A := 𝓞 F) |>.1 hint
    rw [← hc]
    exact mul_mem (algebraMap_int_mem_intAd c) y.2
  | add x y hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy
theorem mem_intOE (e : E) (he : Formalism.UG.inclE (F := F) (Af F) e ∈ IntAf F E) : e ∈ Formalism.UG.intOE E := by
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  let S : Subring E := (IntAf F E).comap (Formalism.UG.inclE (F := F) (Af F))
  have hOE : ∀ o : 𝓞 E, algebraMap (𝓞 E) E o ∈ S := fun o =>
    Subring.subset_closure (Or.inl ⟨⟨_, o, rfl⟩, rfl⟩)
  have htrF : ∀ z ∈ S, Algebra.trace F E z ∈ (algebraMap (𝓞 F) F).range := by
    intro z hz
    refine Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory.AdeleIntA.mem_of_isInt (R := 𝓞 F) _ (fun v => ?_)
    have h1 := trT_mem _ hz
    have h2 : Formalism.UG.inclE (F := F) (Af F) z = z ⊗ₜ[F] (1 : Af F) := rfl
    rw [h2, trT_tmul, mul_one] at h1
    exact h1 v
  have htrQ : ∀ z ∈ S, ∃ k : ℤ, Algebra.trace ℚ E z = k := by
    intro z hz
    obtain ⟨c, hc⟩ := htrF z hz
    rw [← Algebra.trace_trace (S := F), ← hc]
    have hint : IsIntegral ℤ (Algebra.trace ℚ F (algebraMap (𝓞 F) F c)) :=
      Algebra.isIntegral_trace (RingOfIntegers.isIntegral_coe c)
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    exact ⟨k, by rw [← hk]; simp⟩
  let b := NumberField.integralBasis E
  have hB : (Algebra.traceForm ℚ E).Nondegenerate := traceForm_nondegenerate ℚ E
  let bd := (Algebra.traceForm ℚ E).dualBasis hB b
  have hSN : ∀ z ∈ S, z ∈ Submodule.span ℤ (Set.range bd) := by
    intro z hz
    rw [← bd.sum_repr z]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
    obtain ⟨k, hk⟩ := htrQ (z * b i) (S.mul_mem hz (by rw [integralBasis_apply]; exact hOE _))
    rw [hk, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let SA : Subalgebra ℤ E :=
    { S with algebraMap_mem' := fun k => by rw [algebraMap_int_eq, eq_intCast]; exact intCast_mem S k }
  have hfg : (Subalgebra.toSubmodule SA).FG :=
    (Submodule.fg_span (Set.finite_range bd)).of_le fun z hz => hSN z hz
  have hint : IsIntegral ℤ e := IsIntegral.of_mem_of_fg SA hfg e he
  obtain ⟨y, hy⟩ := IsIntegralClosure.isIntegral_iff (A := 𝓞 E) |>.1 hint
  exact ⟨y, hy⟩
end Gen
section Unit
open Formalism.L2.S.S7.GLOne
variable (I : AutInst)
abbrev iE : I.E →+* AEf I := Formalism.UG.inclE (F := I.F) (Af I.F)
def cid (u : (AEf I)ˣ) : Submodule (𝓞 I.E) I.E where
  carrier := {e | ((u⁻¹ : (AEf I)ˣ) : AEf I) * iE I e ∈ IntAf I.F I.E}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
    exact add_mem ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro r e he
    simp only [Set.mem_ofPred_eq] at *
    rw [Algebra.smul_def, map_mul, mul_left_comm]
    exact mul_mem (inclE_mem (RingHom.mem_range_self _ r)) he
theorem exists_nat_two (u : (AEf I)ˣ) : ∃ N : ℕ, 1 ≤ N ∧ (N : AEf I) * u ∈ IntAf I.F I.E ∧
    (N : AEf I) * ((u⁻¹ : (AEf I)ˣ) : AEf I) ∈ IntAf I.F I.E := by
  obtain ⟨a, ha, hua⟩ := AfT.exists_nat_mul_mem I (u : AEf I)
  obtain ⟨b, hb, hub⟩ := AfT.exists_nat_mul_mem I ((u⁻¹ : (AEf I)ˣ) : AEf I)
  refine ⟨a * b, Nat.mul_pos ha hb, ?_, ?_⟩
  · rw [Nat.cast_mul, mul_comm (a : AEf I), mul_assoc]
    exact mul_mem (natCast_mem _ _) hua
  · rw [Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem _ _) hub
theorem isFractional_cid (u : (AEf I)ˣ) : IsFractional (𝓞 I.E)⁰ (cid I u) := by
  obtain ⟨N, hN, hu, -⟩ := exists_nat_two I u
  have hN0 : ((N : ℕ) : 𝓞 I.E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨(N : 𝓞 I.E), mem_nonZeroDivisors_of_ne_zero hN0, fun b hb => ?_⟩
  have h : Formalism.UG.inclE (F := I.F) (Af I.F) ((N : I.E) * b) ∈ IntAf I.F I.E := by
    have e : iE I ((N : I.E) * b) = ((N : AEf I) * u) * (((u⁻¹ : (AEf I)ˣ) : AEf I) * iE I b) := by
      rw [map_mul, map_natCast, mul_assoc, ← mul_assoc (u : AEf I), Units.mul_inv, one_mul]
    rw [e]
    exact mul_mem hu hb
  obtain ⟨y, hy⟩ := mem_intOE _ h
  refine ⟨y, ?_⟩
  rw [Algebra.smul_def, map_natCast]
  exact hy
def FI (u : (AEf I)ˣ) : FractionalIdeal (𝓞 I.E)⁰ I.E := ⟨cid I u, isFractional_cid I u⟩
end Unit
end PI.IwaMeasEx.Nrm
end


