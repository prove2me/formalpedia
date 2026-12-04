-- Prove2me | Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T09:48:38.842139+00:00
-- url     : https://prove2.me/theorems/dddd95d8-200a-549a-a736-5947141b685d
-- title:
--   Cob One Eq Zero Of Connecting
-- statement:
--   Definitions and structural lemmas for Cob One Eq Zero Of Connecting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CobOneEqZeroOfConnecting.lean

import Mathlib
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_14.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BialgebraPullbackTwoConvMulSymmetricCocycleStatement
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackMulPOfPTorsionInvariantStatement
import Definitions.hex_05.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryTranslationInvariantPTorsionStatement
import Definitions.hex_aa.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSymmetricCocyclesOfPullbackMulPStatement
import Definitions.hex_60.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionAdditiveFnPDivGroupStatement
import Definitions.hex_59.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivCocycleMemRangeCobOfPullbackMulPStatement
import Definitions.hex_36.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFunctionCartierDualTangentBijectiveStatement
import Definitions.hex_92.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZeroStatement
import Definitions.hex_2c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFunctionsFlatBaseChangeBijectiveStatement
import Definitions.hex_8a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveSemilinearLiftBaseChangeBijectiveStatement
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5c.hex_9e.Thm_GlobalTheory_PDivGroup_eq_zero_of_cob_eq_zero
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_30.hex_34.Thm_GlobalTheory_PDivGroup_natCast_smul_id_app
import Theorems.hex_d3.hex_22.Thm_GlobalTheory_PDivGroup_pullbackTwo_mulP_injective
import Theorems.hex_3c.hex_89.Thm_GlobalTheory_PDivGroup_resOne_mulBy
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_PDivGroup_resOne_succ
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PDivGroup_resOne_zero
import Theorems.hex_dc.hex_31.Thm_GlobalTheory_PDivGroup_res_comp_mulP
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_d9.hex_cb.Thm_GlobalTheory_PDivGroup_rigLevel_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_PDiv_CocycleSum_val_tmul
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_PDiv_SemiBialgHom_levelRig_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_25.hex_89.Thm_GlobalTheory_PDiv_mulBy_of_cobOne_eq_zero
import Theorems.hex_2e.hex_b5.Thm_GlobalTheory_PerfdLat_ConstTate_Stable_add
import Theorems.hex_69.hex_50.Thm_GlobalTheory_T_bialgebraPullbackTwo_convMul_symmetricCocycle
import Theorems.hex_c2.hex_4f.Thm_GlobalTheory_T_coboundary_translation_invariant_pTorsion
import Theorems.hex_04.hex_a0.Thm_GlobalTheory_T_exists_extension_additive_fn_pDivGroup
import Theorems.hex_e4.hex_10.Thm_GlobalTheory_T_exists_pullback_mulP_of_pTorsion_invariant
import Theorems.hex_c2.hex_a4.Thm_GlobalTheory_T_mem_symmetricCocycles_of_pullback_mulP
import Theorems.hex_93.hex_d9.Thm_GlobalTheory_T_pDivCocycle_mem_range_cob_of_pullback_mulP
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.PDiv.CocycleSum.val_tmul
attribute [local simp] GlobalTheory.PDiv.SemiBialgHom.levelRig_mk
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.resOne_succ
attribute [local simp] GlobalTheory.PDivGroup.resOne_zero
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.rigLevel_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra CategoryTheory WithConv
namespace GlobalTheory
namespace PDiv
end PDiv
namespace PDivGroup
open PDiv
variable {p : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {G H : PDivGroup p R}
theorem vecExtMap_add (f g : G ⟶ H) : vecExtMap (f + g) = vecExtMap f + vecExtMap g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let B : G.funs := ⟨fun n => LinearMap.mul' R _ (TensorProduct.map (f.app n : H.A n →ₗ[R] G.A n)
      (g.app n : H.A n →ₗ[R] G.A n) (c.1 n)), fun n => by
    dsimp only
    rw [← (c.2 n).2]
    generalize c.1 (n + 1) = t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [res_app]⟩
  change Submodule.Quotient.mk (cocyclesMap (f + g) c) =
    Submodule.Quotient.mk (cocyclesMap f c + cocyclesMap g c)
  refine (Submodule.Quotient.eq _).2 ⟨B, Subtype.ext (funext fun n => ?_)⟩
  exact eq_sub_iff_add_eq'.2 (T.bialgebraPullbackTwo_convMul_symmetricCocycle (f.app n) (g.app n) (c.1 n) (c.2 n).1).symm
variable [Fact p.Prime] (G)
theorem vecExtMap_natCast_smul_id (hp : (p : R) = 0) : vecExtMap ((p : ℤ_[p]) • 𝟙 G) = 0 := by
  have h := map_nsmul (AddMonoidHom.mk' (vecExtMap (G := G) (H := G)) vecExtMap_add) p (𝟙 G)
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← Nat.cast_smul_eq_nsmul R, hp, zero_smul] at h
  exact h
theorem cocyclesMap_natCast_val (c : G.cocycles) (n : ℕ) :
    (cocyclesMap ((p : ℤ_[p]) • 𝟙 G) c).1 n = pullbackTwo (mulBy R (G.A n) p) (c.1 n) := by
  rw [← natCast_smul_id_app]; rfl
theorem exists_connecting (hp : (p : R) = 0) (x : G.VecExt) : ∃ b : G.A 1, (∃ (c : G.cocycles) (B : G.funs), Submodule.Quotient.mk c = x ∧
      G.cob B = cocyclesMap ((p : ℤ_[p]) • 𝟙 G) c ∧ Coalgebra.counit (R := R) b = 0 ∧ B.1 1 = b) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨B, hB⟩ := (Submodule.Quotient.mk_eq_zero _).1
    (LinearMap.congr_fun (G.vecExtMap_natCast_smul_id hp) (Submodule.Quotient.mk c))
  let K : G.funs := ⟨fun n => algebraMap R _ (counit (B.1 1)), fun n => AlgHomClass.commutes (G.res n) _⟩
  have hK : funsMap ((p : ℤ_[p]) • 𝟙 G) K = K :=
    Subtype.ext (funext fun n => AlgHomClass.commutes (Hom.app _ n) _)
  refine ⟨_, c - G.cob K, B - K, (Submodule.Quotient.eq _).2 ⟨-K, by simp⟩, ?_, ?_, rfl⟩
  · rw [map_sub, map_sub, cocyclesMap_cob, hK, hB]
  · change counit (R := R) (B.1 1 - algebraMap R _ (counit (B.1 1))) = 0
    rw [map_sub, counit_algebraMap, sub_self]
variable {G}
theorem cobOne_eq_zero_of_connecting {x : G.VecExt} {b : G.A 1} (h : (∃ (c : G.cocycles) (B : G.funs), Submodule.Quotient.mk c = x ∧
      G.cob B = cocyclesMap ((p : ℤ_[p]) • 𝟙 G) c ∧ Coalgebra.counit (R := R) b = 0 ∧ B.1 1 = b)) :
    cobOne R _ b = 0 := by
  obtain ⟨c, B, -, h1, h2, rfl⟩ := h
  have hm : ∀ a : G.A 1, mulBy R _ p a = algebraMap R _ (counit a) := G.resOne_mulBy 0
  have h3 : cobOne R _ (B.1 1) = pullbackTwo (mulBy R (G.A 1) p) (c.1 1) :=
    (congrArg (fun c : G.cocycles => c.1 1) h1).trans (G.cocyclesMap_natCast_val c 1)
  have h4 : (mulBy R (G.A 1) p).comp (mulBy R (G.A 1) p) = mulBy R (G.A 1) p :=
    BialgHom.ext fun a => by rw [BialgHom.comp_apply, hm, hm, counit_algebraMap]
  rw [h3, ← h4, pullTwo_comp, ← h3, pullTwo_cobOne, hm, h2, map_zero, map_zero]
theorem connecting_unique (hp : (p : R) = 0) {x : G.VecExt} {b b' : G.A 1}
    (h : (∃ (c : G.cocycles) (B : G.funs), Submodule.Quotient.mk c = x ∧
      G.cob B = cocyclesMap ((p : ℤ_[p]) • 𝟙 G) c ∧ Coalgebra.counit (R := R) b = 0 ∧ B.1 1 = b))
    (h' : (∃ (c : G.cocycles) (B : G.funs), Submodule.Quotient.mk c = x ∧
      G.cob B = cocyclesMap ((p : ℤ_[p]) • 𝟙 G) c ∧ Coalgebra.counit (R := R) b' = 0 ∧ B.1 1 = b')) : b = b' := by
  obtain ⟨c, B, rfl, h1, h2, rfl⟩ := h
  obtain ⟨c', B', h0, h1', h2', rfl⟩ := h'
  obtain ⟨D, hD⟩ := (Submodule.Quotient.eq _).1 h0
  have h3 : B' - B - funsMap ((p : ℤ_[p]) • 𝟙 G) D = 0 := G.eq_zero_of_cob_eq_zero hp (by
    rw [map_sub, map_sub, h1, h1', ← cocyclesMap_cob, hD, map_sub, sub_self])
  have h4 : B'.1 1 - B.1 1 = algebraMap R _ (counit (D.1 1)) := by
    rw [← G.resOne_mulBy 0, resOne_zero, ← natCast_smul_id_app]
    exact congrArg (fun z : G.funs => z.1 1) (sub_eq_zero.1 h3)
  have h5 := congrArg (counit (R := R)) h4
  rw [map_sub, h2, h2', sub_zero, counit_algebraMap] at h5
  rw [← h5, map_zero, sub_eq_zero] at h4
  exact h4.symm
theorem exists_of_cobOne_eq_zero {b : G.A 1} (hb : cobOne R _ b = 0) :
    ∃ x : G.VecExt, (∃ (c : G.cocycles) (B : G.funs), Submodule.Quotient.mk c = x ∧
      G.cob B = cocyclesMap ((p : ℤ_[p]) • 𝟙 G) c ∧ Coalgebra.counit (R := R) b = 0 ∧ B.1 1 = b) := by
  obtain ⟨B, hB, hB'⟩ := T.exists_extension_additive_fn_pDivGroup G b hb
  choose c hc using fun n => T.exists_pullback_mulP_of_pTorsion_invariant G n _ (T.coboundary_translation_invariant_pTorsion G n _ b (hB' n)).1 (T.coboundary_translation_invariant_pTorsion G n _ b (hB' n)).2
  have h1 : ∀ n, pullbackTwo (G.res n) (c (n + 1)) = c n := fun n => G.pullbackTwo_mulP_injective n (by
    rw [← pullTwo_comp, mulP_comp_res, ← res_comp_mulP, pullTwo_comp, hc, hc, pullTwo_cobOne, B.2])
  let c' : G.cocycles := ⟨c, fun n => ⟨T.mem_symmetricCocycles_of_pullback_mulP G n _ (hc n ▸ cobOne_mem _), h1 n⟩⟩
  have h2 : ∀ n, (G.cob B).1 (n + 1) = (cocyclesMap ((p : ℤ_[p]) • 𝟙 G) c').1 (n + 1) := fun n => by
    rw [cocyclesMap_natCast_val, ← mulP_comp_res, pullTwo_comp]
    exact (hc n).symm.trans (congrArg _ (h1 n).symm)
  refine ⟨_, c', B, rfl, Subtype.ext (funext fun n => ?_), (mulBy_of_cobOne_eq_zero hb 0).2, hB⟩
  rw [← ((G.cob B).2 n).2, h2, ((cocyclesMap ((p : ℤ_[p]) • 𝟙 G) c').2 n).2]
variable (G)
def extChar (hp : (p : R) = 0) : G.VecExt →ₗ[R] LinearMap.ker (cobOne R (G.A 1)) where
  toFun x := ⟨(G.exists_connecting hp x).choose,
    cobOne_eq_zero_of_connecting (G.exists_connecting hp x).choose_spec⟩
  map_add' x y := Subtype.ext (connecting_unique hp (G.exists_connecting hp _).choose_spec (by
    obtain ⟨c, B, h0, h1, h2, h3⟩ := (G.exists_connecting hp x).choose_spec
    obtain ⟨c', B', h0', h1', h2', h3'⟩ := (G.exists_connecting hp y).choose_spec
    refine ⟨c + c', B + B', by rw [← h0, ← h0']; rfl, by rw [map_add, map_add, h1, h1'], ?_,
      congrArg₂ (· + ·) h3 h3'⟩
    exact (map_add _ _ _).trans (by rw [h2, h2', add_zero])))
  map_smul' r x := Subtype.ext (connecting_unique hp (G.exists_connecting hp _).choose_spec (by
    obtain ⟨c, B, h0, h1, h2, h3⟩ := (G.exists_connecting hp x).choose_spec
    refine ⟨r • c, r • B, by rw [← h0]; rfl, by rw [map_smul, map_smul, h1], ?_,
      congrArg (r • ·) h3⟩
    exact (map_smul _ _ _).trans (by rw [h2, smul_zero])))
theorem extChar_eq_iff (hp : (p : R) = 0) (x : G.VecExt) (b : G.A 1) :
    (G.extChar hp x).1 = b ↔ (∃ (c : G.cocycles) (B : G.funs), Submodule.Quotient.mk c = x ∧
      G.cob B = cocyclesMap ((p : ℤ_[p]) • 𝟙 G) c ∧ Coalgebra.counit (R := R) b = 0 ∧ B.1 1 = b) :=
  ⟨fun h => h ▸ (G.exists_connecting hp x).choose_spec,
    connecting_unique hp (G.exists_connecting hp x).choose_spec⟩
theorem extChar_bijective (hp : (p : R) = 0) : Function.Bijective (G.extChar hp) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun b => ?_⟩
  · obtain ⟨c, B, rfl, h1, -, h3⟩ := (G.extChar_eq_iff hp x 0).1 (congrArg Subtype.val hx)
    exact (Submodule.Quotient.mk_eq_zero _).2 (T.pDivCocycle_mem_range_cob_of_pullback_mulP G c B h1 h3)
  · obtain ⟨x, hx⟩ := exists_of_cobOne_eq_zero b.2
    exact ⟨x, Subtype.ext ((G.extChar_eq_iff hp x _).2 hx)⟩
def extCharEquiv (hp : (p : R) = 0) : G.VecExt ≃ₗ[R] LinearMap.ker (cobOne R (G.A 1)) :=
  LinearEquiv.ofBijective _ (G.extChar_bijective hp)
variable {G}
variable (G) in

def rigToLie (hp : (p : R) = 0) : G.RigExt →ₗ[R] G.dual.Lie :=
  G.primLie ∘ₗ G.extChar hp ∘ₗ G.rigToExt
section BaseChange
variable (G R') [Algebra R R']
end BaseChange
end PDivGroup
end GlobalTheory


