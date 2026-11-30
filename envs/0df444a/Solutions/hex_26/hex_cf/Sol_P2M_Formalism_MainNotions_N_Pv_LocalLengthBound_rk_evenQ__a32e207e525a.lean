-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_evenQ__a32e207e525a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:14:21.728733+00:00
-- url     : https://prove2.me/submissions/f856dd0e-794e-4927-9d8a-ff7cff620507

import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Theorems.hex_17.hex_29.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_filLev_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_72.hex_8a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_fildR_anti
import Theorems.hex_44.hex_53.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_multV_nonneg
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


section
set_option linter.unusedVariables false
noncomputable section
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct Formalism.BasicNotions
section Even
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable [NeZero n] (W : LocWach PD LL O v n)
variable {d : ℕ} {T₁ T₂ : LocLat G Qp LL O} {F : LatHom T₁.L T₂.L} {b : ZMod n → ℕ} {S η m : ℕ}
private theorem exists_embedding_extending_emb (hK : Function.Bijective (algebraMap K₀ K)) (i : ZMod n) :
    ∃ τ : K →ₐ[Qp] LL, τ.comp (IsScalarTower.toAlgHom Qp K₀ K) = W.emb i := by
  let e : K₀ ≃ₐ[Qp] K := AlgEquiv.ofBijective (IsScalarTower.toAlgHom Qp K₀ K) hK
  refine ⟨(W.emb i).comp (e.symm : K →ₐ[Qp] K₀), ?_⟩
  ext x
  show W.emb i (e.symm (IsScalarTower.toAlgHom Qp K₀ K x)) = W.emb i x
  rw [show IsScalarTower.toAlgHom Qp K₀ K x = e x from rfl, e.symm_apply_apply]
end Even
end Formalism.MainNotions.N.Pv.LocalLengthBound
end
end

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable [NeZero n] (W : LocWach PD LL O v n)
variable {d : ℕ} {T₁ T₂ : LocLat G Qp LL O} {F : LatHom T₁.L T₂.L} {b : ZMod n → ℕ} {S η m : ℕ}
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL) (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (hS : Formalism.MainNotions.RamifiedCoefficientChains.SetCS W d T₁ T₂ F b S η m) (i : ZMod n)
    (hi : (i.val + d) % 2 = 0) :
    finrank LL ↥((Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 (-(η : ℤ))).map
      (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 0).mkQ) ≤ m := by
  have hK : Function.Bijective (algebraMap K₀ K) := hS.1.1
  have hT2 : IsCrys PD T₂.ρ := hS.2.2.2.2.2.1.2.1
  have hsum := hS.2.2.2.2.2.2.2.1
  obtain ⟨τ, hτ⟩ := exists_embedding_extending_emb W hK i
  rw [rk_filLev_eq W hK hQ T₂ hT2 i τ hτ, rk_filLev_eq W hK hQ T₂ hT2 i τ hτ]
  haveI hfd : FiniteDimensional LL ↥(DdRE PD T₂.ρ τ) := ((hQ hK T₂.V T₂.ρ hT2).2 τ).1
  have hfdF : ∀ a : ℤ, FiniteDimensional LL ↥(FildR PD T₂.ρ τ a) := fun a =>
    Submodule.finiteDimensional_of_le (show FildR PD T₂.ρ τ a ≤ DdRE PD T₂.ρ τ from inf_le_left)
  haveI := hfdF (-(η : ℤ))
  haveI := hfdF 0
  have hNA : FildR PD T₂.ρ τ 0 ≤ FildR PD T₂.ρ τ (-(η : ℤ)) :=
    rk_fildR_anti (PD := PD) (ρ := T₂.ρ) (τ := τ) (by omega)
  have hrk := LinearMap.finrank_range_add_finrank_ker
    ((FildR PD T₂.ρ τ 0).mkQ.domRestrict (FildR PD T₂.ρ τ (-(η : ℤ))))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe hNA).finrank_eq] at hrk

  have htel : ∀ k : ℕ, (finrank LL ↥(FildR PD T₂.ρ τ (-(k : ℤ))) : ℤ) - finrank LL ↥(FildR PD T₂.ρ τ 0) =
      ∑ j ∈ Finset.range k, multV PD T₂.ρ τ (-((j : ℤ) + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      unfold Formalism.WeaklyAdmissibleFiltrations.multV
      have e1 : (-((k : ℤ) + 1) + 1) = -(k : ℤ) := by ring
      have e2 : (-(((k + 1 : ℕ)) : ℤ)) = -((k : ℤ) + 1) := by push_cast; ring
      rw [e1, e2]
      ring
  let emb : ℕ ↪ ℤ := ⟨fun j : ℕ => -((j : ℤ) + 1), fun x y h => by have h' : -((x : ℤ) + 1) = -((y : ℤ) + 1) := h; omega⟩
  have hsub : (Finset.range η).map emb ⊆
      Finset.Icc (-(η : ℤ)) (η : ℤ) := by
    intro a ha
    rw [Finset.mem_map] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    show -(η : ℤ) ≤ -((j : ℤ) + 1) ∧ -((j : ℤ) + 1) ≤ (η : ℤ)
    omega
  have h2 : ∑ j ∈ Finset.range η, multV PD T₂.ρ τ (-((j : ℤ) + 1)) ≤
      ∑ a ∈ Finset.Icc (-(η : ℤ)) (η : ℤ), multV PD T₂.ρ τ a := by
    calc ∑ j ∈ Finset.range η, multV PD T₂.ρ τ (-((j : ℤ) + 1))
        = ∑ a ∈ (Finset.range η).map emb, multV PD T₂.ρ τ a := (Finset.sum_map (Finset.range η) emb (multV PD T₂.ρ τ)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => rk_multV_nonneg (PD := PD) (T := T₂) (τ := τ) (a := a))
  have h3 := hsum i τ hτ
  have h1 := htel η
  have hz : ((finrank LL ↥((FildR PD T₂.ρ τ (-(η : ℤ))).map (FildR PD T₂.ρ τ 0).mkQ) : ℕ) : ℤ) +
      finrank LL ↥(FildR PD T₂.ρ τ 0) = finrank LL ↥(FildR PD T₂.ρ τ (-(η : ℤ))) := by
    exact_mod_cast hrk
  have : ((finrank LL ↥((FildR PD T₂.ρ τ (-(η : ℤ))).map (FildR PD T₂.ρ τ 0).mkQ) : ℕ) : ℤ) ≤ m := by
    linarith
  exact_mod_cast this
end Formalism.MainNotions.N.Pv.LocalLengthBound
