-- Prove2me | Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
-- name    : Formalism_LocalToGlobal_Columns_CoefModB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:37:38.687137+00:00
-- url     : https://prove2.me/theorems/8c865647-ed9d-4312-afb3-423e9e15353d
-- title:
--   Coef Mod B
-- statement:
--   Definitions and structural lemmas for Coef Mod B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModB.lean

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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


set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
section Defs
variable {K : Type} [Field K] {σ : Type}
def fockB (f g : MvPolynomial σ K) : K := ∑ m ∈ f.support, f.coeff m * g.coeff m * (mfact m : K)
theorem fockB_eq_sum (f g : MvPolynomial σ K) (s : Finset (σ →₀ ℕ)) (hs : f.support ⊆ s) :
    fockB f g = ∑ m ∈ s, f.coeff m * g.coeff m * (mfact m : K) := by
  unfold fockB
  refine Finset.sum_subset hs fun m _ hm => ?_
  simp only [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, zero_mul, zero_mul]
def fockBL : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K :=
  LinearMap.mk₂ K fockB
    (by
      classical
      intro f f' g
      rw [fockB_eq_sum (f + f') g (f.support ∪ f'.support) support_add,
        fockB_eq_sum f g (f.support ∪ f'.support) Finset.subset_union_left,
        fockB_eq_sum f' g (f.support ∪ f'.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [coeff_add]; ring)
    (by
      intro c f g
      rw [fockB_eq_sum (c • f) g f.support (support_smul), fockB, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [coeff_smul, smul_eq_mul]; ring)
    (by
      intro f g g'
      simp only [fockB, coeff_add, mul_add, add_mul, Finset.sum_add_distrib])
    (by
      intro c f g
      simp only [fockB, coeff_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring)
variable {ι : Type} [Fintype ι] {n : ℕ}
def extNormB (K : Type) [Field K] (lam : ι → DomWeight n) : K :=
  ∏ τ, fockB (extremal K n (lam τ)) (extremal K n (lam τ))
def pairB (lam : ι → DomWeight n) : Pol K ι n →ₗ[K] Pol K ι n →ₗ[K] K :=
  (extNormB K lam)⁻¹ • fockBL
def pairBK (lam : ι → DomWeight n) : VV K lam →ₗ[K] VV K lam →ₗ[K] K :=
  (pairB lam).domRestrict₁₂ (VV K lam) (VV K lam)
end Defs
def PairBSymm : Prop :=
  ∀ (K : Type) [Field K] (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n) (F F' : Pol K ι n),
    pairB lam F F' = pairB lam F' F
def PairBStar : Prop :=
  ∀ (K : Type) [Field K] [StarRing K] (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n) (F F' : Pol K ι n),
    pairB lam F F' = pairP lam (fun _ => 1) (MvPolynomial.map (starRingEnd K) F) F'
def PairBInvK : Prop :=
  ∀ (K : Type) [Field K] (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n) (g : ι → GL (Fin n) K)
    (F F' : Pol K ι n), pairB lam (actP lam (invTrK g) F) (actP lam g F') = pairB lam F F'
def PairBInv : Prop :=
  ∀ (E K : Type) [Field E] [Field K] (ι : Type) [Fintype ι] (n : ℕ) (emb : ι → E →+* K) (lam : ι → DomWeight n)
    (γ : GL (Fin n) E) (x y : VV K lam), pairBK lam (rhoVr emb lam γ x) (rhoV emb lam γ y) = pairBK lam x y
def PairBNondeg : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n),
    (pairBK (K := K) lam).Nondegenerate
def PairBRat : Prop :=
  ∀ (K : Type) [Field K] (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n) (K0 : Subfield K) (i j : VVIdx lam),
    pairBK lam (bVV K lam i) (bVV K lam j) ∈ K0
def PairBExtremal : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n) (B : ι → GL (Fin n) K),
    pairB lam (actP lam (invTrK B) (ten fun τ => extremal K n (lam τ))) (actP lam B (ten fun τ => extremal K n (lam τ))) = 1
def PairBDualStd : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n) (x : Pol K ι n),
    x ∈ VV K lam →
    (x ∈ delStd K lam ↔ ∀ y ∈ nabStd K lam, pairB lam x y ∈ (1 : Submodule (𝓞 K) K)) ∧
    (x ∈ nabStd K lam ↔ ∀ y ∈ delStd K lam, pairB lam x y ∈ (1 : Submodule (𝓞 K) K))
def PairBDualK : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n)
    (M : ι → Submodule (𝓞 K) (Fin n → K)), (∀ τ, Submodule.IsLattice K (M τ)) → ∀ x : VV K lam,
    (x ∈ delK lam (fun τ => dualFr (M τ)) ↔ ∀ y ∈ nabK lam M, pairBK lam x y ∈ (1 : Submodule (𝓞 K) K)) ∧
    (x ∈ nabK lam (fun τ => dualFr (M τ)) ↔ ∀ y ∈ delK lam M, pairBK lam x y ∈ (1 : Submodule (𝓞 K) K))
def PairBDual : Prop :=
  ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] (ι : Type) [Fintype ι] (n : ℕ)
    (emb : ι → E →+* K) (lam : ι → DomWeight n) (L : Submodule (𝓞 E) (Fin n → E)), Submodule.IsLattice E L →
    ∀ x : VV K lam,
    (x ∈ delAtr emb lam L ↔ ∀ y ∈ nabAt emb lam L, pairBK lam x y ∈ (1 : Submodule (𝓞 K) K)) ∧
    (x ∈ nabAtr emb lam L ↔ ∀ y ∈ delAt emb lam L, pairBK lam x y ∈ (1 : Submodule (𝓞 K) K))
section Triv
variable {K : Type} [Field K]
variable {ι : Type} [Fintype ι] {n : ℕ}
end Triv
section Star
variable {K : Type} [Field K] [StarRing K]
end Star
end Formalism.L2.DIV


