-- Prove2me | Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
-- name    : Formalism_LocalToGlobal_Columns_TiedPer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T05:43:08.944751+00:00
-- url     : https://prove2.me/theorems/ca6d740d-e84c-556c-ba9e-c46e040c6f77
-- title:
--   Tied Per
-- statement:
--   Definitions and structural lemmas for Tied Per, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_e4.hex_72.Thm_Formalism_L2_DIV_pairingBInvariant_holds
import Theorems.hex_37.hex_cb.Thm_Formalism_L2_DIV_pairingBNondegenerate_holds
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
namespace GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)
end GSD.Ev
namespace GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K]
structure Dua (S S' : GSD K) where
  eG : S.G ≃ S'.G
  eD : S.D ≃ S'.D
  smul : ∀ (g : S.G) (d : S.D), eD (g • d) = eG g • eD d

  B : S.V →ₗ[K] S'.V →ₗ[K] K
  inv : ∀ (g : S.G) (x : S.V) (y : S'.V), B (S.ρ g x) (S'.ρ (eG g) y) = B x y
  repr : ∀ ℓ : S.V →ₗ[K] K, ∃ y : S'.V, ∀ x, B x y = ℓ x
  ext : ∀ y y' : S'.V, (∀ x, B x y = B x y') → y = y'
namespace Dua
variable {S S' : GSD K} (P : Dua S S') (σ : K →+* ℂ)
def semi (y : S'.V) : S.V →ₛₗ[σ] ℂ where
  toFun x := σ (P.B x y)
  map_add' x x' := by rw [map_add, LinearMap.add_apply, map_add]
  map_smul' a x := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, smul_eq_mul]
variable {σ} (E : S.Ev σ) {ι : Type} [Fintype ι]
def jOf (b : ι → S'.EqFun) (z : ι → ℂ) : S.Cl → E.Y → ℂ :=
  fun c => ∑ a, starRingEnd ℂ (z a) • E.sharp (P.semi σ ((b a : S'.D → S'.V) (P.eD (S.outSec.rep c))))
end Dua
end GSD
section Pair
variable {E K : Type} [Field E] [Field K] {ι : Type} [Fintype ι] {n : ℕ}
theorem per_pair_smul (emb : ι → E →+* K) (lam : ι → DomWeight n) (γ : GL (Fin n) E) (s t : K) (hst : s * t = 1) (x y : VV K lam) :
    pairBK lam (s • rhoVr emb lam γ x) (t • rhoV emb lam γ y) = pairBK lam x y := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [pairingBInvariant_holds, ← mul_assoc, mul_comm t s, hst, one_mul]
theorem per_pair_repr [CharZero K] (lam : ι → DomWeight n) (ℓ : VV K lam →ₗ[K] K) : ∃ y : VV K lam, ∀ x, pairBK lam x y = ℓ x := by
  have hnd := pairingBNondegenerate_holds K ι n lam
  have hinj : Function.Injective (pairBK (K := K) lam).flip := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact hnd.2 y fun x => LinearMap.congr_fun hy x
  have : FiniteDimensional K (VV K lam) := Module.Finite.of_basis (bVV K lam)
  have hsurj : Function.Surjective (pairBK (K := K) lam).flip :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 hinj
  obtain ⟨y, hy⟩ := hsurj ℓ
  exact ⟨y, fun x => by rw [← hy]; rfl⟩
theorem per_pair_ext [CharZero K] (lam : ι → DomWeight n) (y y' : VV K lam) (h : ∀ x, pairBK lam x y = pairBK lam x y') : y = y' := by
  have hnd := pairingBNondegenerate_holds K ι n lam
  rw [← sub_eq_zero]
  exact hnd.2 _ fun x => by rw [map_sub, h x, sub_self]
end Pair
section Xp
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) {SG' : Finset (HeightOneSpectrum (𝓞 X.E))}
  (ΛM : LevFam X.E X.K (R.N R.m - 1) SG')
theorem per_chr_mul {n : ℕ} (Λ : LevFam X.E X.K n SG') (h : ↥Λ.grp) :
    ((Λ.inv.chr (⟨h.1, h.2⟩ : ↥Λ.inv.grp) : X.Kˣ) : X.K) * ((Λ.chr h : X.Kˣ) : X.K) = 1 := by
  rw [Λ.inv_chr, ← Units.val_mul, inv_mul_cancel, Units.val_one]
def perDua : GSD.Dua (ptGSD W ΛM) (rowGSD W ΛM) where
  eG := ⟨fun g => (g.1, ⟨g.2.1, g.2.2⟩), fun g => (g.1, ⟨g.2.1, g.2.2⟩), fun _ => rfl, fun _ => rfl⟩
  eD := Equiv.refl _
  smul := fun _ _ => rfl
  B := pairBK W.sgTrue
  inv := fun g x y => per_pair_smul X.emb W.sgTrue (ufGL X.E _ g.1) _ _ (per_chr_mul ΛM ⟨g.2.1, g.2.2⟩) x y
  repr := per_pair_repr W.sgTrue
  ext := per_pair_ext W.sgTrue
variable (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (hM : (rowGSD W ΛM).Ok)
end Xp
end Formalism.L2.Col


