-- Prove2me | solution 1 for GlobalTheory.MomT.CosetSum.lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:11:25.580581+00:00
-- url     : https://prove2.me/submissions/0de26fad-5580-4be3-8e85-ede41b6a08ff

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_f2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsTranslateRationalPointUnitDenominatorStatement
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
import Theorems.hex_d9.hex_5b.Thm_GlobalTheory_MomT_CosetSum_sm
import Theorems.hex_a7.hex_6e.Thm_GlobalTheory_MomT_CosetSum_cop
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetSum
variable {E : Type} [Field E] [NumberField E] {H : Type} [AddCommGroup H] [Module E H] [Module (𝓞 E) H]
  [IsScalarTower (𝓞 E) E H]
namespace GlobalTheory.MomT.CosetSum
theorem _root_.solution [StarRing E] (M M'' B : Submodule (𝓞 E) H) (ω : H → H → ℝ) (π σ : 𝓞 E) (p g c : ℕ)
    (hπσ : π * σ = p) (hcop : IsCoprime π σ) (hp0 : p ≠ 0) (hg : g.Coprime p) (hc : c.Coprime p)
    (hadd : ∀ x y z, ω x (y + z) = ω x y + ω x z) (hanti : ∀ x y, ω x y = -ω y x)
    (hstar : ∀ (r : E) x y, ω (r • x) y = ω x (star r • y)) (hσ : star (π : E) = σ)
    (hM : ∀ x, x ∈ M ↔ ∀ y ∈ M, ∃ n : ℤ, ω x y = n) (hM'' : ∀ x, x ∈ M'' ↔ ∀ y ∈ M'', ∃ n : ℤ, ω x y = n)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ∃ n : ℤ, ω x y = n)
    (h1 : ∀ y ∈ M, (π : E) • y ∈ M'') (h2 : ∀ y ∈ M'', (σ : E) • y ∈ M)
    (b1 : ∀ y ∈ M, ((g : E) * ((π : E) / σ)) • y ∈ B) (b2 : ∀ y ∈ B, ((g : E) * ((σ : E) / π)) • y ∈ M) :
    ∃ B' B₁ B₂ : AddSubgroup H,
      (∀ y, y ∈ B' ↔ y ∈ B ∧ ∀ m ∈ M ⊓ M'', ∃ n : ℤ, ω ((((c * g : ℕ) : E) * σ) • m) y = n) ∧ B₁ ≤ B' ∧ B₂ ≤ B' ∧
      (∀ y ∈ B, y ∈ M → y ∈ B') ∧ (∀ y ∈ B', ∃ y₁ ∈ B₁, ∃ y₂ ∈ B₂, y - (y₁ + y₂) ∈ M.toAddSubgroup) ∧
      (∀ y₁ ∈ B₁, ∀ y₂ ∈ B₂, y₁ + y₂ ∈ M.toAddSubgroup → y₁ ∈ M.toAddSubgroup) ∧
      (∀ R, IsReps M.toAddSubgroup B₁ R → IsReps M.toAddSubgroup M''.toAddSubgroup R) ∧ ∀ y ∈ B₂, (g : E) • y ∈ M := by
  have hpE : (p : E) = π * σ := by exact_mod_cast congrArg (fun x : 𝓞 E => (x : E)) hπσ.symm
  have hp' : (p : E) ≠ 0 := by exact_mod_cast hp0
  have hπ0 : (π : E) ≠ 0 := fun h => hp' (by rw [hpE, h, zero_mul])
  have hσ0 : (σ : E) ≠ 0 := fun h => hp' (by rw [hpE, h, mul_zero])
  have hπ : star (σ : E) = π := by rw [← hσ, star_star]
  have h0 : ∀ x, ω x 0 = 0 := fun x => by have := hadd x 0 0; rw [add_zero] at this; linarith
  have hneg : ∀ x y, ω x (-y) = -ω x y := fun x y => by
    have := hadd x y (-y); rw [add_neg_cancel, h0] at this; linarith
  have hgp : IsCoprime (g : 𝓞 E) (π * σ) := by rw [hπσ]; exact Nat.Coprime.cast hg
  have hcgp : IsCoprime ((c * g : ℕ) : 𝓞 E) (p : 𝓞 E) := Nat.Coprime.cast (Nat.Coprime.mul_left hc hg)
  let B' : AddSubgroup H :=
    { carrier := {y | y ∈ B ∧ ∀ m ∈ M ⊓ M'', ∃ n : ℤ, ω ((((c * g : ℕ) : E) * σ) • m) y = n}
      zero_mem' := ⟨zero_mem _, fun m _ => ⟨0, by simp [h0]⟩⟩
      add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, fun m hm => by
        obtain ⟨n, hn⟩ := hx.2 m hm
        obtain ⟨k, hk⟩ := hy.2 m hm
        exact ⟨n + k, by rw [hadd, hn, hk]; push_cast; rfl⟩⟩
      neg_mem' := fun {x} hx => ⟨neg_mem hx.1, fun m hm => by
        obtain ⟨n, hn⟩ := hx.2 m hm
        exact ⟨-n, by rw [hneg, hn]; push_cast; rfl⟩⟩ }
  let B₂ : AddSubgroup H := B.toAddSubgroup.map (DistribSMul.toAddMonoidHom H (p : E))
  have hB₂ : ∀ y, y ∈ B₂ ↔ ∃ z ∈ B, (p : E) • z = y := fun y => Iff.rfl
  have hg₂ : ∀ y ∈ B₂, (g : E) • y ∈ M := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (hB₂ y).1 hy
    refine sm M (π * π) (b2 z hz) ?_
    rw [hpE]; push_cast; match_scalars; field_simp
  refine ⟨B', M''.toAddSubgroup ⊓ B.toAddSubgroup, B₂, fun y => Iff.rfl, ?_, ?_, ?_, ?_, ?_, ?_, hg₂⟩
  · intro y hy
    exact ⟨hy.2, fun m hm => (hM'' _).1 (sm M'' ((c * g : ℕ) * σ) hm.2 (by push_cast; rfl)) y hy.1⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := (hB₂ y).1 hy
    refine ⟨sm B p hz (by push_cast; rfl), fun m hm => ?_⟩
    have : (p : E) = star (p : E) := by simp
    rw [this, ← hstar]
    refine hB _ (sm B (c * σ * σ * σ) (b1 m hm.1) ?_) z hz
    rw [hpE]; push_cast; match_scalars; field_simp
  · intro y hy hyM
    exact ⟨hy, fun m hm => (hM _).1 (sm M ((c * g : ℕ) * σ) hm.1 (by push_cast; rfl)) y hyM⟩
  · intro y hy
    have e1 : ((π * π : 𝓞 E) : E) • (((c * g : ℕ) : E) • y) ∈ M'' := by
      rw [hM'']
      intro m hm
      obtain ⟨n, hn⟩ := hy.2 ((σ : E) • m) ⟨h2 m hm, sm M'' σ hm rfl⟩
      rw [smul_smul, hstar] at hn
      refine ⟨-n, ?_⟩
      rw [hanti, Int.cast_neg, ← hn]
      congr 2
      simp only [star_mul, hπ, star_natCast]
      push_cast; module
    have e2 : (σ : E) • (((c * g : ℕ) : E) • y) ∈ M'' := by
      refine sm M'' c (h1 _ (b2 y hy.1)) ?_
      push_cast; match_scalars; field_simp
    have e3 := cop M'' (hcop.mul_left hcop) e1 e2
    obtain ⟨u, v, huv⟩ := hcgp
    have huv' : (u : E) * ((c * g : ℕ) : E) + v * p = 1 := by exact_mod_cast congrArg (fun x : 𝓞 E => (x : E)) huv
    refine ⟨(u : E) • (((c * g : ℕ) : E) • y), ⟨sm M'' u e3 rfl, sm B (u * (c * g : ℕ)) hy.1 (by push_cast; module)⟩,
      (p : E) • ((v : E) • y), (hB₂ _).2 ⟨_, sm B v hy.1 rfl, rfl⟩, ?_⟩
    rw [smul_smul, smul_smul, ← add_smul, mul_comm (p : E), huv', one_smul, sub_self]
    exact zero_mem _
  · intro y₁ hy₁ y₂ hy₂ hs
    have e1 : ((g : 𝓞 E) : E) • y₁ ∈ M := by
      have := sub_mem (sm M g hs rfl) (hg₂ y₂ hy₂)
      convert this using 1
      push_cast; module
    exact cop M hgp.of_mul_right_right e1 (h2 _ hy₁.1)
  · rintro R ⟨r1, r2, r3⟩
    refine ⟨fun x hx => (r1 x hx).1, r2, fun m hm => ?_⟩
    obtain ⟨u, v, huv⟩ := hgp.of_mul_right_right.mul_left hcop
    have huv' : (u : E) * (g * π) + v * σ = 1 := by exact_mod_cast congrArg (fun x : 𝓞 E => (x : E)) huv
    obtain ⟨x, hx, hx'⟩ := r3 (((u : E) * (g * π)) • m) ⟨sm M'' (u * (g * π)) hm (by push_cast; rfl),
      sm B u (b1 _ (h2 m hm)) (by match_scalars; field_simp)⟩
    refine ⟨x, hx, ?_⟩
    have := add_mem hx' (sm M v (h2 m hm) rfl)
    convert this using 1
    rw [smul_smul, sub_add_eq_add_sub, ← add_smul, huv', one_smul]
end GlobalTheory.MomT.CosetSum
