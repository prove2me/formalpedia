-- Prove2me | Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:03:03.197152+00:00
-- url     : https://prove2.me/theorems/28f6ca6f-124b-5a48-87ae-452ae6274bd2
-- title:
--   Prismatic Dieudonne Perfd Iff
-- statement:
--   Definitions and structural lemmas for Prismatic Dieudonne Perfd Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrismaticDieudonnePerfdIff.lean

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_4a.hex_ee.Thm_GlobalTheory_CartierDual_baseChange_map
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_MemLoc_CrisUnique_exists_isEps
import Theorems.hex_14.hex_4b.Thm_GlobalTheory_MemLoc_IsEps_isPrimitiveRoot_untilt
import Theorems.hex_a0.hex_4c.Thm_GlobalTheory_MemLoc_Model_exists_isEps
import Theorems.hex_a1.hex_36.Thm_GlobalTheory_PDivGroup_Test_hodgeTate_values
import Theorems.hex_f0.hex_16.Thm_GlobalTheory_PDivGroup_baseChangeMap_add
import Theorems.hex_e9.hex_92.Thm_GlobalTheory_PDivGroup_constHom_comp_charHom
import Theorems.hex_8b.hex_2a.Thm_GlobalTheory_PDivGroup_finite_tate
import Theorems.hex_22.hex_6e.Thm_GlobalTheory_PDivGroup_finrank_tate
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_PDivGroup_free_tate
import Theorems.hex_6e.hex_57.Thm_GlobalTheory_PDivGroup_hodgeTate_smul
import Theorems.hex_e1.hex_e1.Thm_GlobalTheory_PDivGroup_hodgeTate_tateMap
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_30.hex_34.Thm_GlobalTheory_PDivGroup_natCast_smul_id_app
import Theorems.hex_88.hex_28.Thm_GlobalTheory_PDivGroup_pairing_flip_bijective
import Theorems.hex_e4.hex_2f.Thm_GlobalTheory_PDivGroup_pairing_tateMap
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_42.hex_27.Thm_ReciprocityTheory_PGsh_Ainf_zeta_succ_pow
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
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
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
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
open CategoryTheory WittVector Ideal
namespace GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
structure PrismData (p : ℕ) [Fact p.Prime] : Type 1 where

  M : ∀ S : CycPerfd p, PDivGroup p S.R → ModuleCat.{0} (Ainf p S.R)

  map : ∀ (S : CycPerfd p) (G H : PDivGroup p S.R), (G ⟶ H) →+ (M S H →ₗ[Ainf p S.R] M S G)

  φ : ∀ (S : CycPerfd p) (G : PDivGroup p S.R), M S G →ₛₗ[(frobenius : Ainf p S.R →+* Ainf p S.R)] M S G

  lie : ∀ (S : CycPerfd p) (G : PDivGroup p S.R), M S G →ₛₗ[fontaineTheta S.R p] G.dual.Lie

  du : ∀ (S : CycPerfd p) (G : PDivGroup p S.R), M S G.dual ≃ₗ[Ainf p S.R] Module.Dual (Ainf p S.R) (M S G)

  l : ∀ S : CycPerfd p, M S (PDivGroup.mu p S.R)

  e : ∀ S : CycPerfd p, M S (const p S.R)

  projective : ∀ S G, Module.Projective (Ainf p S.R) (M S G)

  finite : ∀ S G, Module.Finite (Ainf p S.R) (M S G)

  rank_eq : ∀ S G q, Module.rankAtStalk (R := Ainf p S.R) (M S G) q = G.height

  exists_φ_eq : ∀ S G m, ∃ n, φ S G n = frobenius (xi S.ε) • m

  lie_projective : ∀ (S : CycPerfd p) (G : PDivGroup p S.R), Module.Projective S.R G.dual.Lie

  lie_finite : ∀ (S : CycPerfd p) (G : PDivGroup p S.R), Module.Finite S.R G.dual.Lie

  lie_surjective : ∀ S G, Function.Surjective (lie S G)

  lie_eq_zero_iff : ∀ S G m, lie S G m = 0 ↔ ∃ n, φ S G m = frobenius (xi S.ε) • n

  map_id : ∀ S G, map S G G (𝟙 G) = LinearMap.id

  map_comp : ∀ S G H K (f : G ⟶ H) (g : H ⟶ K), map S G K (f ≫ g) = map S G H f ∘ₗ map S H K g

  map_φ : ∀ S G H (f : G ⟶ H) (m : M S H), map S G H f (φ S H m) = φ S G (map S G H f m)

  lie_map : ∀ S G H (f : G ⟶ H) (m : M S H),
    lie S G (map S G H f m) = lieMap H.dual G.dual (dualHom G H f) (lie S H m)

  du_map : ∀ S G H (f : G ⟶ H) (m : M S H) (x : M S G.dual),
    du S H (map S H.dual G.dual (dualHom G H f) x) m = du S G x (map S G H f m)

  l_bijective : ∀ S, Function.Bijective (LinearMap.toSpanSingleton (Ainf p S.R) _ (l S))

  e_bijective : ∀ S, Function.Bijective (LinearMap.toSpanSingleton (Ainf p S.R) _ (e S))

  φ_l : ∀ S, φ S _ (l S) = frobenius (xi S.ε) • l S

  φ_e : ∀ S, φ S _ (e S) = e S

  map_eps : ∀ S, map S _ _ (epsHom (zeta S.ε) S.zeta_zero (zeta_succ_pow S.ε)) (l S) = Sandwich.mu S.ε • e S

  du_e_l : ∀ S, du S (PDivGroup.mu p S.R) (e S) (l S) = 1

  baseChange : ∀ (S S' : CycPerfd p) [Algebra S.R S'.R] (α : Ainf p S.R →+* Ainf p S'.R), S.Over S' α →
    ∃ bc : ∀ G : PDivGroup p S.R, M S G →ₛₗ[α] M S' (G.baseChange S'.R),
      (∀ G, Submodule.span (Ainf p S'.R) (Set.range (bc G)) = ⊤ ∧ ∀ m, bc G (φ S G m) = φ S' _ (bc G m)) ∧
      (∀ (G H : PDivGroup p S.R) (f : G ⟶ H) (m : M S H),
        bc G (map S G H f m) = map S' _ _ (baseChangeMap S'.R f) (bc H m)) ∧
      ∀ j : PDivGroup.mu p S'.R ⟶ (PDivGroup.mu p S.R).baseChange S'.R,
        (∀ n, j.app n (1 ⊗ₜ AddMonoidAlgebra.single 1 1) = AddMonoidAlgebra.single 1 1) →
          map S' _ _ j (bc _ (l S)) = l S'
attribute [instance] PrismData.projective PrismData.finite
section Const
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
structure ConstTate (ε : (PDivGroup.mu p O).Tate) (G : PDivGroup p O) : Type where

  t : Fin G.height → G.Tate

  t' : Fin G.height → G.dual.Tate

  pair : ∀ i j, pairing G O (t i) (t' j) = if i = j then ε else 0
theorem pairing_bidual (G : PDivGroup p O) (t : G.Tate) (χ : G.dual.Tate) :
    pairing G.dual O χ (tateCongr O G.bidual t) = pairing G O t χ :=
  muRoot_ext fun n => by
    rw [muRoot_pairing, muRoot_pairing, ← charHom_app_muT]
    change χ.pt n ((dualChar G t).app n _) = _
    rw [dualChar_app_muT, ← apply_charElem]
    rfl
theorem constHom_comp_dualChar (G : PDivGroup p O) (t : G.Tate) (χ : G.dual.Tate) :
    constHom G.dual χ ≫ dualChar G t = constHom (PDivGroup.mu p O) (pairing G O t χ) := by
  rw [← pairing_bidual]
  exact constHom_comp_charHom χ _
section BaseChange
variable (O' : Type) [CommRing O'] [Algebra O O'] {G : PDivGroup p O}
theorem baseChange_mulP (G : PDivGroup p O) (n : ℕ) : (G.baseChange O').mulP n = PDiv.bcMap O' (G.mulP n) :=
  PDiv.bc_hom_ext fun a => by
    obtain ⟨b, rfl⟩ := G.res_surjective n a
    have h := map_nsmul (AddMonoidHom.mk' (baseChangeMap (G := G) (H := G) O') (baseChangeMap_add O')) p (𝟙 G)
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← Nat.cast_smul_eq_nsmul ℤ_[p]] at h
    have h1 : baseChangeMap O' ((p : ℤ_[p]) • 𝟙 G) = (p : ℤ_[p]) • 𝟙 (G.baseChange O') :=
      h.trans (congrArg _ ((baseChangeFunctor p O O').map_id G))
    have h2 := congrArg (fun f => Hom.app f (n + 1) (1 ⊗ₜ b)) h1
    simp only [baseChangeMap_app, natCast_smul_id_app] at h2
    rw [PDiv.bcMap_tmul, mulP_res]
    exact ((G.baseChange O').mulP_res n (1 ⊗ₜ b)).trans h2.symm
def bcTate (t : G.Tate) : (G.baseChange O').Tate :=
  ⟨fun n => Algebra.TensorProduct.lift (AlgHom.id O' O') ((Algebra.ofId O O').comp (t.pt n)) fun _ _ => .all _ _,
    fun n => Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun a => by
      rw [baseChange_mulP]
      simp [t.pt_mulP])⟩
@[simp] theorem bcTate_pt (t : G.Tate) (n : ℕ) (r : O') (a : G.A n) :
    (bcTate O' t).pt n (r ⊗ₜ a) = r * algebraMap O O' (t.pt n a) := rfl
omit [Fact p.Prime] in

theorem isGroupLikeElem_one_tmul (χ : G.dual.Tate) (n : ℕ) :
    IsGroupLikeElem O' ((1 : O') ⊗ₜ[O] charElem χ n) where
  counit_eq_one := by simp [(isGroupLikeElem_charElem χ n).counit_eq_one]
  comul_eq_tmul_self := by
    simp [TensorProduct.comul_tmul, (isGroupLikeElem_charElem χ n).comul_eq_tmul_self]
def bcChar (χ : G.dual.Tate) : (G.baseChange O').dual.Tate :=
  ⟨fun n => evalPoint _ (isGroupLikeElem_one_tmul O' χ n), fun n => AlgHom.ext fun φ => by
    change ((G.baseChange O').dual.mulP n φ) ((1 : O') ⊗ₜ[O] charElem χ (n + 1)) = φ.ofConv (1 ⊗ₜ charElem χ n)
    rw [dual_mulP, CartierDual.map_apply, ← res_charElem χ n]
    rfl⟩
@[simp] theorem charElem_bcChar (χ : G.dual.Tate) (n : ℕ) : charElem (bcChar O' χ) n = 1 ⊗ₜ charElem χ n :=
  CartierDual.eq_of_forall_apply (R := O') fun φ => apply_charElem _ n φ
theorem muRoot_pairing_bc (t : G.Tate) (χ : G.dual.Tate) (n : ℕ) :
    muRoot (pairing _ O' (bcTate O' t) (bcChar O' χ)) n = algebraMap O O' (muRoot (pairing G O t χ) n) := by
  rw [muRoot_pairing, muRoot_pairing, charElem_bcChar, bcTate_pt, one_mul]
def dualBaseChange (G : PDivGroup p O) : (G.baseChange O').dual ≅ G.dual.baseChange O' where
  hom := ⟨fun n => CartierDual.baseChangeHom O O' (G.A n), fun n => BialgHom.ext fun x => by
    change CartierDual.map ((G.baseChange O').mulP n) _ = _
    rw [baseChange_mulP]
    exact (CartierDual.baseChange_map O' (G.mulP n) x).symm⟩
  inv := ⟨fun n => (CartierDual.baseChange O O' (G.A n)).symm, fun n => BialgHom.ext fun x => by
    obtain ⟨y, rfl⟩ := (CartierDual.baseChange O O' (G.A (n + 1))).surjective x
    change PDiv.bcMap O' (CartierDual.map (G.mulP n)) ((CartierDual.baseChange O O' (G.A (n + 1))).symm
      (CartierDual.baseChange O O' (G.A (n + 1)) y)) = (CartierDual.baseChange O O' (G.A n)).symm
        (CartierDual.map ((G.baseChange O').mulP n) (CartierDual.baseChange O O' (G.A (n + 1)) y))
    rw [baseChange_mulP, PDiv.bcMap, PDiv.bcMap, ← CartierDual.baseChange_map, BialgEquiv.symm_apply_apply,
      BialgEquiv.symm_apply_apply]⟩
  hom_inv_id := hom_ext fun n => BialgHom.ext fun a => (CartierDual.baseChange O O' (G.A n)).apply_symm_apply a
  inv_hom_id := hom_ext fun n => BialgHom.ext fun a => (CartierDual.baseChange O O' (G.A n)).symm_apply_apply a
end BaseChange
namespace ConstTate
variable {ε : (PDivGroup.mu p O).Tate} {G : PDivGroup p O}
def ofPerfect (t : Fin G.height → G.Tate) (t' : Fin G.height → G.dual.Tate) (P : GL (Fin G.height) ℤ_[p])
    (h : ∀ i j, pairing G O (t i) (t' j) = P i j • ε) : ConstTate ε G where
  t := t
  t' j := ∑ k, P⁻¹ k j • t' k
  pair i j := by
    have h1 : ∑ k, P i k * P⁻¹ k j = if i = j then 1 else 0 := by
      have h2 := congrFun (congrFun P.mul_inv i) j
      rwa [Matrix.mul_apply, Matrix.one_apply] at h2
    simp only [map_sum, map_smul, h, smul_smul, mul_comm (P⁻¹ _ j)]
    rw [← Finset.sum_smul, h1]
    split_ifs <;> simp
variable (c : ConstTate ε G)
def dual : ConstTate ε G.dual where
  t := c.t'
  t' i := tateCongr O G.bidual (c.t i)
  pair j i := by rw [pairing_bidual, c.pair]; simp only [eq_comm]
def ofIso {H : PDivGroup p O} (e : G ≅ H) (h : H.height = G.height) : ConstTate ε H where
  t i := tateMap G H O e.hom (c.t (Fin.cast h i))
  t' j := tateMap _ _ O (dualHom H G e.inv) (c.t' (Fin.cast h j))
  pair i j := by
    rw [pairing_tateMap, ← tateMap_comp, ← dualHom_comp, e.hom_inv_id, dualHom_id, tateMap_id, c.pair]
    simp only [Fin.cast_inj]
def toTate : (Fin G.height → ℤ_[p]) →ₗ[ℤ_[p]] G.Tate := Fintype.linearCombination ℤ_[p] c.t
def Stable (f : End G) (ρ : Matrix (Fin G.height) (Fin G.height) ℤ_[p]) : Prop :=
  ∀ i, tateMap G G O f (c.t i) = ∑ k, ρ k i • c.t k
def al : (Fin G.height → O) →ₗ[O] G.dual.omega := Fintype.linearCombination O fun i => hodgeTate G (c.t i)
def alDual : G.Lie →ₗ[O] (Fin G.height → O) := LinearMap.pi fun j => Module.Dual.eval O _ (dlog G (c.t' j))
def W : Submodule O (Fin G.height → O) := LinearMap.ker c.al
theorem al_apply (x : Fin G.height → O) : c.al x = ∑ i, x i • hodgeTate G (c.t i) :=
  Fintype.linearCombination_apply ..
@[simp] theorem alDual_apply (x : G.Lie) (j : Fin G.height) : c.alDual x j = x (dlog G (c.t' j)) := rfl
theorem Stable.al {c : ConstTate ε G} {f : End G} {ρ : Matrix (Fin G.height) (Fin G.height) ℤ_[p]} (hf : c.Stable f ρ)
    (φ : ℤ_[p] →+* O) (x : Fin G.height → O) : c.al ((ρ.map φ).mulVec x) = omegaDualMap G G f (c.al x) := by
  simp only [al_apply, map_sum, map_smul, ← hodgeTate_tateMap, hf _, hodgeTate_smul φ, Finset.smul_sum, smul_smul,
    Matrix.mulVec, dotProduct, Finset.sum_smul, Matrix.map_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]
def ofConst (ε : (PDivGroup.mu p O).Tate) : ConstTate ε (const p O) where
  t _ := constGen p O
  t' _ := (charHom (const p O)).symm (constHom _ ε)
  pair i j := by
    rw [pairing_apply, LinearEquiv.apply_symm_apply, tateMap_constHom, if_pos (Subsingleton.elim (α := Fin 1) i j)]
def ofMu (ε : (PDivGroup.mu p O).Tate) : ConstTate ε (PDivGroup.mu p O) where
  t _ := ε
  t' _ := constGen p O
  pair i j := by
    rw [pairing_apply, charHom_constGen, tateMap_id, if_pos (Subsingleton.elim (α := Fin 1) i j)]
theorem exists_bijective (C : Type) [Field C] [Algebra O C] [IsIntegrallyClosedIn O C] [IsAlgClosed C] [CharZero C]
    (ε : (PDivGroup.mu p O).Tate) (G : PDivGroup p O) : ∃ c : ConstTate ε G, Function.Bijective c.toTate := by
  haveI := G.finite_tate C
  haveI := G.free_tate C
  let b := Module.finBasisOfFinrankEq ℤ_[p] G.Tate (G.finrank_tate C)
  choose χ hχ using fun j : Fin G.height => (G.pairing_flip_bijective C).2
    (LinearMap.toSpanSingleton ℤ_[p] _ ε ∘ₗ b.coord j)
  refine ⟨⟨b, χ, fun i j => (LinearMap.congr_fun (hχ j) (b i)).trans ?_⟩, ?_⟩
  · simp [Finsupp.single_apply]
  · have h : ∀ x, Fintype.linearCombination ℤ_[p] b x = b.equivFun.symm x := fun x => by
      simp [Fintype.linearCombination_apply]
    exact (funext h : ⇑(Fintype.linearCombination ℤ_[p] b) = _) ▸ b.equivFun.symm.bijective
section BaseChange
variable (O' : Type) [CommRing O'] [Algebra O O']
def baseChange {ε' : (PDivGroup.mu p O').Tate} (h : ∀ n, muRoot ε' n = algebraMap O O' (muRoot ε n)) :
    ConstTate ε' (G.baseChange O') where
  t i := bcTate O' (c.t i)
  t' j := bcChar O' (c.t' j)
  pair i j := muRoot_ext fun n => by
    rw [muRoot_pairing_bc, c.pair]
    split_ifs
    · exact (h n).symm
    · rw [muRoot_zero, muRoot_zero, map_one]
end BaseChange
end ConstTate
end Const
section Lattices
open scoped Pointwise
def piMap {A B : Type} [CommRing A] [CommRing B] (σ : A →+* B) (ι : Type) : (ι → A) →ₛₗ[σ] (ι → B) where
  toFun x i := σ (x i)
  map_add' x y := funext fun i => map_add σ (x i) (y i)
  map_smul' a x := funext fun i => map_mul σ a (x i)
@[simp] theorem piMap_apply {A B : Type} [CommRing A] [CommRing B] (σ : A →+* B) (ι : Type) (x : ι → A) (i : ι) :
    piMap σ ι x i = σ (x i) := rfl
section Quot
variable {R X : Type} [CommRing R] [AddCommGroup X] [Module R X]
def quotIncl (N : Submodule R X) {P Q : Submodule R X} (h : P ≤ Q) :
    (P ⧸ N.comap P.subtype) →ₗ[R] Q ⧸ N.comap Q.subtype :=
  Submodule.mapQ _ _ (Submodule.inclusion h) fun _ hx => hx
def quotProj {N P : Submodule R X} (h : N ≤ P) (Q : Submodule R X) :
    (Q ⧸ N.comap Q.subtype) →ₗ[R] Q ⧸ P.comap Q.subtype :=
  Submodule.mapQ _ _ LinearMap.id fun _ hx => h hx
end Quot
variable {p : ℕ} [Fact p.Prime]
section Ring
variable (S : CycPerfd p)
instance thetaSurjective : RingHomSurjective (fontaineTheta S.R p) := ⟨S.surj⟩
def eps : (PDivGroup.mu p S.R).Tate := muTate S.R (zeta S.ε) S.zeta_zero (zeta_succ_pow S.ε)
@[simp] theorem muRoot_eps (n : ℕ) : muRoot (eps S) n = zeta S.ε n := muRoot_muTate ..
theorem constHom_eps : constHom _ (eps S) = epsHom (zeta S.ε) S.zeta_zero (zeta_succ_pow S.ε) := rfl
def muN (n : ℕ) : Ainf p S.R := Sandwich.mu (root^[n] S.ε)
def xiN (n : ℕ) : Ainf p S.R := xi (root^[n] S.ε)
theorem xiN_mul_muN (n : ℕ) : xiN S n * muN S (n + 1) = muN S n := by
  rw [muN, Function.iterate_succ_apply']
  exact xi_mul_nu _
theorem phiInv_muN (n : ℕ) : phiInv p S.R (muN S n) = muN S (n + 1) := by
  rw [muN, muN, Function.iterate_succ_apply']
  exact phiInv_mu _
theorem phiInv_xiN (n : ℕ) : phiInv p S.R (xiN S n) = xiN S (n + 1) := by
  rw [xiN, xiN, Function.iterate_succ_apply', xi, xi, map_sum]
  simp only [map_pow, phiInv, WittVector.map_teichmuller]
  rfl
theorem frobenius_muN (n : ℕ) : frobenius (muN S (n + 1)) = muN S n := by
  rw [← phiInv_muN, Dieudonne.frobenius_phiInv]
theorem frobenius_xiN (n : ℕ) : frobenius (xiN S (n + 1)) = xiN S n := by
  rw [← phiInv_xiN, Dieudonne.frobenius_phiInv]
theorem theta_muN (n : ℕ) : fontaineTheta S.R p (muN S n) = zeta S.ε n - 1 := by
  rw [muN, Sandwich.mu, map_sub, fontaineTheta_teichmuller, map_one, zeta]
theorem muRoot_eps_of_over {S S' : CycPerfd p} [Algebra S.R S'.R] {α : Ainf p S.R →+* Ainf p S'.R} (h : S.Over S' α)
    (n : ℕ) : muRoot (eps S') n = algebraMap S.R S'.R (muRoot (eps S) n) := by
  have h1 : α (muN S n) = muN S' n := by
    induction n with
    | zero => exact (map_sub α (teichmuller p S.ε) 1).trans (by rw [h.2.2, map_one]; rfl)
    | succ n ih => exact Dieudonne.frobenius_injective (by rw [← h.2.1, frobenius_muN, frobenius_muN, ih])
  have h2 := h.1 (muN S n)
  rwa [h1, theta_muN, theta_muN, map_sub, map_one, sub_left_inj, ← muRoot_eps, ← muRoot_eps] at h2
def base (h : ℕ) : Submodule S.R (Fin h → S.R) := (zeta S.ε 1 - 1) • ⊤
theorem mem_base {h : ℕ} (x : Fin h → S.R) : x ∈ base S h ↔ ∃ y, (zeta S.ε 1 - 1) • y = x := by
  simp [base, Submodule.mem_smul_pointwise_iff_exists]
end Ring
variable (D : PrismData p) {S : CycPerfd p}
def PrismData.eCoord (S : CycPerfd p) : D.M S (const p S.R) ≃ₗ[Ainf p S.R] Ainf p S.R :=
  (LinearEquiv.ofBijective _ (D.e_bijective S)).symm
@[simp] theorem PrismData.eCoord_smul_e (a : Ainf p S.R) : D.eCoord S (a • D.e S) = a :=
  (LinearEquiv.ofBijective _ (D.e_bijective S)).symm_apply_apply a
@[simp] theorem PrismData.eCoord_smul (m : D.M S (const p S.R)) : D.eCoord S m • D.e S = m :=
  (LinearEquiv.ofBijective _ (D.e_bijective S)).apply_symm_apply m
theorem PrismData.eCoord_φ (m : D.M S (const p S.R)) : D.eCoord S (D.φ S _ m) = frobenius (D.eCoord S m) := by
  conv_lhs => rw [← D.eCoord_smul m, map_smulₛₗ, D.φ_e, D.eCoord_smul_e]
abbrev PrismData.Cov (G : PDivGroup p S.R) : Type := D.M S G.dual
def PrismData.covMap (G H : PDivGroup p S.R) : (G ⟶ H) →+ (D.Cov G →ₗ[Ainf p S.R] D.Cov H) :=
  (D.map S H.dual G.dual).comp (dualHom G H).toAddMonoidHom
def PrismData.toLie (G : PDivGroup p S.R) : D.Cov G →ₛₗ[fontaineTheta S.R p] G.Lie :=
  (lieMap _ G G.bidual.inv).comp (D.lie S G.dual)
def PrismData.Fil (G : PDivGroup p S.R) : Submodule (Ainf p S.R) (D.Cov G) := LinearMap.ker (D.toLie G)
variable {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
def inj : (Fin G.height → Ainf p S.R) →ₗ[Ainf p S.R] D.Cov G :=
  Fintype.linearCombination (Ainf p S.R) fun i => D.map S G.dual (PDivGroup.mu p S.R) (dualChar G (c.t i)) (D.l S)
def coord : D.Cov G →ₗ[Ainf p S.R] (Fin G.height → Ainf p S.R) :=
  LinearMap.pi fun j => (D.eCoord S).toLinearMap ∘ₗ D.map S (const p S.R) G.dual (constHom G.dual (c.t' j))
theorem inj_apply (x : Fin G.height → Ainf p S.R) :
    inj D c x = ∑ i, x i • D.map S G.dual (PDivGroup.mu p S.R) (dualChar G (c.t i)) (D.l S) :=
  Fintype.linearCombination_apply ..
theorem coord_apply (m : D.Cov G) (j : Fin G.height) :
    coord D c m j = D.eCoord S (D.map S (const p S.R) G.dual (constHom G.dual (c.t' j)) m) := rfl
theorem coord_inj (x : Fin G.height → Ainf p S.R) : coord D c (inj D c x) = Sandwich.mu S.ε • x := by
  funext j
  have h : ∀ i, coord D c (D.map S G.dual (PDivGroup.mu p S.R) (dualChar G (c.t i)) (D.l S)) j =
      if i = j then Sandwich.mu S.ε else 0 := fun i => by
    rw [coord_apply, ← LinearMap.comp_apply, ← D.map_comp, constHom_comp_dualChar, c.pair]
    split_ifs
    · rw [constHom_eps, D.map_eps, D.eCoord_smul_e]
    · simp
  simp [inj_apply, Finset.sum_apply, h, mul_comm]
theorem coord_φ (m : D.Cov G) : coord D c (D.φ S G.dual m) = piMap frobenius _ (coord D c m) :=
  funext fun j => by rw [coord_apply, D.map_φ, D.eCoord_φ, piMap_apply, coord_apply]
def K (n : ℕ) : Submodule (Ainf p S.R) (Fin G.height → Ainf p S.R) :=
  Nat.rec (LinearMap.range (coord D c)) (fun _ N => N.comap (piMap frobenius _)) n
theorem K_succ (n : ℕ) : K D c (n + 1) = (K D c n).comap (piMap frobenius _) := rfl
theorem mem_K_succ (n : ℕ) (x : Fin G.height → Ainf p S.R) :
    x ∈ K D c (n + 1) ↔ piMap frobenius _ x ∈ K D c n := Iff.rfl
theorem muN_smul_mem_K (n : ℕ) (x : Fin G.height → Ainf p S.R) : muN S n • x ∈ K D c n := by
  induction n generalizing x with
  | zero => exact ⟨_, coord_inj D c x⟩
  | succ n ih => rw [mem_K_succ, map_smulₛₗ, frobenius_muN]; exact ih _
theorem xiN_smul_mem_K (n : ℕ) {x : Fin G.height → Ainf p S.R} (hx : x ∈ K D c (n + 1)) : xiN S n • x ∈ K D c n := by
  induction n generalizing x with
  | zero =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨k, hk⟩ := D.exists_φ_eq S G.dual m
    refine ⟨k, funext fun j => Dieudonne.frobenius_injective ?_⟩
    have h := congrFun (coord_φ D c k) j
    rw [hk, map_smul, hm] at h
    exact h.symm.trans (map_mul (frobenius : Ainf p S.R →+* Ainf p S.R) _ _).symm
  | succ n ih => rw [mem_K_succ, map_smulₛₗ, frobenius_xiN]; exact ih hx
def b : D.Cov G →ₛₗ[fontaineTheta S.R p] (Fin G.height → S.R) := (piMap (fontaineTheta S.R p) _).comp (coord D c)
def thetaK (n : ℕ) : Submodule S.R (Fin G.height → S.R) := (K D c n).map (piMap (fontaineTheta S.R p) _)
def H (n : ℕ) : Submodule S.R (Fin G.height → S.R) :=
  ((zeta S.ε 1 - 1) • thetaK D c (n + 1)).comap (LinearMap.lsmul S.R _ (zeta S.ε (n + 1) - 1))
theorem mem_H (n : ℕ) (x : Fin G.height → S.R) : x ∈ H D c n ↔ ∃ k ∈ K D c (n + 1),
    (zeta S.ε 1 - 1) • piMap (fontaineTheta S.R p) _ k = (zeta S.ε (n + 1) - 1) • x := by
  rw [H, Submodule.mem_comap, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, h⟩ => ⟨k, hk, h⟩, fun ⟨k, hk, h⟩ => ⟨_, ⟨k, hk, rfl⟩, h⟩⟩
theorem base_le_H (n : ℕ) : base S G.height ≤ H D c n := fun x hx => by
  obtain ⟨y, rfl⟩ := (mem_base S x).1 hx
  choose k hk using fun j => S.surj (y j)
  refine (mem_H D c n _).2 ⟨_, muN_smul_mem_K D c (n + 1) k, ?_⟩
  rw [map_smulₛₗ, theta_muN, smul_comm, show piMap (fontaineTheta S.R p) _ k = y from funext hk]
theorem H_succ_le (n : ℕ) : H D c (n + 1) ≤ H D c n := fun x hx => by
  obtain ⟨k, hk, h⟩ := (mem_H D c _ x).1 hx
  refine (mem_H D c n x).2 ⟨_, xiN_smul_mem_K D c (n + 1) hk, ?_⟩
  rw [map_smulₛₗ, smul_comm, h, smul_smul, ← theta_muN, ← map_mul, xiN_mul_muN, theta_muN]
abbrev LL (n : ℕ) : Type := H D c n ⧸ (H D c (n + 1)).comap (H D c n).subtype
abbrev QQ (r : ℕ) : Type := H D c r ⧸ (base S G.height).comap (H D c r).subtype
def qqIncl (r : ℕ) : QQ D c (r + 1) →ₗ[S.R] QQ D c r := quotIncl _ (H_succ_le D c r)
def qqProj (r : ℕ) : QQ D c r →ₗ[S.R] LL D c r := quotProj (base_le_H D c (r + 1)) _
theorem K_mu (n : ℕ) : K D (ConstTate.ofMu (eps S)) n = ⊤ := by
  induction n with
  | zero =>
    refine eq_top_iff.2 fun x _ => ⟨x (0 : Fin 1) • D.e S, funext fun j => ?_⟩
    change D.eCoord S (D.map S _ _ (constHom (const p S.R) (constGen p S.R)) _) = _
    rw [show constHom _ (constGen p S.R) = 𝟙 _ by rw [← LinearEquiv.eq_symm_apply, constHom_symm_apply, tateMap_id],
      D.map_id, LinearMap.id_apply, D.eCoord_smul_e, Subsingleton.elim (α := Fin 1) j 0]
  | succ n ih => rw [K_succ, ih, Submodule.comap_top]
open scoped Formalism.Per in

theorem exists_constTate (p : ℕ) [Fact p.Prime] : ∃ S : CycPerfd p, IsPrimitiveRoot (zeta S.ε 1) p ∧
    ∀ G : PDivGroup p S.R, ∃ c : ConstTate (eps S) G, Function.Bijective c.toTate := by
  obtain ⟨e, he⟩ := GlobalTheory.MemLoc.Model.exists_isEps p
  have hv := PadicComplexInt.integers p
  haveI : IsIntegrallyClosedIn (Formalism.Per.OC p) ℂ_[p] := isIntegrallyClosedIn_iff.2
    ⟨hv.hom_inj, fun hx => hv.exists_of_le_one (hv.isIntegral_iff_v_le_one.1 hx)⟩
  have h := ConstTate.exists_bijective (p := p) (O := Formalism.Per.OC p) ℂ_[p]
  exact ⟨CycPerfd.ofIntegers p (Formalism.Per.OC p) hv e he.isPrimitiveRoot_untilt, he.isPrimitiveRoot_untilt, h _⟩
example : ∃ S : CycPerfd p, Nonempty (ConstTate (eps S) (Test.prod (PDivGroup.mu p S.R) (const p S.R))) :=
  (exists_constTate p).imp fun _ h => ⟨(h.2 _).choose⟩
example : (ConstTate.ofMu (eps S)).W = ⊤ ∧ (ConstTate.ofMu (eps S)).alDual (muLieGen p S.R) = 1 ∧
    thetaK D (ConstTate.ofMu (eps S)) 0 = ⊤ :=
  ⟨eq_top_iff.2 fun _ _ => Subsingleton.elim (α := (const p S.R).omega) _ _,
    funext fun _ => (congrArg (muLieGen p S.R) (dlog_constGen (p := p) (O := S.R))).trans (muLieGen_dlogT p S.R),
    eq_top_iff.2 fun y _ => by
      choose k hk using fun j => S.surj (y j)
      exact ⟨k, by rw [K_mu]; trivial, funext hk⟩⟩
example : (ConstTate.ofConst (eps S)).al 1 ≠ 0 := fun h => by
  have h1 := ((ConstTate.ofConst (eps S)).al_apply 1).trans (Fin.sum_univ_one _)
  exact (Test.hodgeTate_values (Fact.out : ¬IsUnit (p : S.R))).2 ((one_smul S.R _).symm.trans (h1.symm.trans h))
example {S' : CycPerfd p} [Algebra S.R S'.R] {α : Ainf p S.R →+* Ainf p S'.R} (h : S.Over S' α) :
    ConstTate (eps S') (G.baseChange S'.R) := c.baseChange S'.R (muRoot_eps_of_over h)
end Lattices
end GlobalTheory.PerfdLat


