-- Prove2me | Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T07:56:00.783157+00:00
-- url     : https://prove2.me/theorems/c57e5a32-c9cd-5190-b7de-205793e0a49c
-- title:
--   Mem Unit Off
-- statement:
--   Definitions and structural lemmas for Mem Unit Off, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemUnitOff.lean

import Mathlib
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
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
import Theorems.hex_da.hex_86.Thm_GlobalTheory_LvT_LevModel_isAct_actPP
import Theorems.hex_e7.hex_ba.Thm_GlobalTheory_LvT_LevModel_isAct_unique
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
namespace GlobalTheory.LvT.Inh
open Formalism.BasicNotions Classical NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.product_first_zeroth_parts (Ow ten blk CSpan IntSpan wSh)
instance mulActPP {q : ℕ} {F : Type} [Field F] (Lc : LocF q F) (n : ℕ) : MulAction (GL (Fin n) Lc.K) (LocF.PP Lc n) where
  smul := LevModel.actPP
  one_smul p := LevModel.isAct_unique (LevModel.isAct_actPP 1 p) (fun x => by simp)
  mul_smul g h p := LevModel.isAct_unique (LevModel.isAct_actPP (g * h) p) (fun x => by
    rw [Units.val_mul, ← Matrix.mulVec_mulVec]
    have h1 := LevModel.isAct_actPP g (LevModel.actPP h p) (Matrix.mulVec (h : Matrix (Fin n) (Fin n) Lc.K) x)
    have h2 := LevModel.isAct_actPP h p x
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩)
def IntGL {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (O : Subring K) (g : GL ι K) : Prop :=
  ∀ a b, (g : Matrix ι ι K) a b ∈ O ∧ ((g⁻¹ : GL ι K) : Matrix ι ι K) a b ∈ O
def intGL {K : Type} [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (O : Subring K) : Subgroup (GL ι K) where
  carrier := {g | IntGL O g}
  one_mem' a b := by
    have : (1 : Matrix ι ι K) a b ∈ O := by
      rw [Matrix.one_apply]; split_ifs
      · exact O.one_mem
      · exact O.zero_mem
    exact ⟨this, by simpa using this⟩
  mul_mem' {g h} hg hh a b := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply]
      exact O.sum_mem fun c _ => O.mul_mem (hg a c).1 (hh c b).1
    · rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply]
      exact O.sum_mem fun c _ => O.mul_mem (hh a c).2 (hg c b).2
  inv_mem' {g} hg a b := ⟨(hg a b).2, by rw [inv_inv]; exact (hg a b).1⟩
def valO {K : Type} [Field K] [NumberField K] (Q : HeightOneSpectrum (𝓞 K)) : Subring K :=
  (Q.valuation K).valuationSubring.toSubring
def unitGL (K : Type) [Field K] [StarRing K] (n : ℕ) : Subgroup (GL (Fin n) K) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) K)ᴴ * (g : Matrix (Fin n) (Fin n) K) = 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_setOf_eq] at hg hh ⊢
    rw [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (g : Matrix (Fin n) (Fin n) K), hg,
      Matrix.one_mul, hh]
  inv_mem' {g} hg := by
    simp only [Set.mem_setOf_eq] at hg ⊢
    have h1 : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (g : Matrix (Fin n) (Fin n) K)ᴴ := by
      rw [← Matrix.one_mul ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K), ← hg, Matrix.mul_assoc, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [h1, Matrix.conjTranspose_conjTranspose, ← h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
def unitOff {K : Type} [Field K] [NumberField K] [StarRing K] (P : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    Subgroup (GL (Fin n) K) :=
  unitGL K n ⊓ ⨅ Q : {Q : HeightOneSpectrum (𝓞 K) // Q ≠ P ∧ Q ≠ Formalism.L2.Col.conjPrime₂ P}, intGL (Fin n) (valO Q.1)
def latB {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    (B : HeightOneSpectrum (𝓞 K) → GL ι K) : Submodule (𝓞 K) (ι → K) where
  carrier := {x | ∀ Q a, ((((B Q)⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ x) a ∈ valO Q}
  add_mem' {x y} hx hy Q a := by
    rw [Matrix.mulVec_add]; exact (valO Q).add_mem (hx Q a) (hy Q a)
  zero_mem' Q a := by rw [Matrix.mulVec_zero]; exact (valO Q).zero_mem
  smul_mem' r x hx Q a := by
    rw [← algebraMap_smul K r x, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact (valO Q).mul_mem (Q.valuation_le_one r) (hx Q a)
def spanO {K ι : Type} [Field K] [Fintype ι] (σ : K →+* ℂ) (O : Subring K) {n : ℕ} (lam : ι → DomWeight n) :
    AddSubgroup (MvPolynomial (ι × Fin n × Fin n) ℂ) :=
  AddSubgroup.closure {p | ∃ (r : K) (f : ι → MvPolynomial (Fin n × Fin n) ℤ),
    r ∈ O ∧ (∀ τ, f τ ∈ delSq ℤ n (lam τ)) ∧
    p = σ r • ten (fun τ => MvPolynomial.map (Int.castRingHom ℂ) (f τ))}
def movC {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (c : ℤ) (g : ι → GL (Fin n) ℂ) :
    MvPolynomial (ι × Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (ι × Fin n × Fin n) ℂ :=
  blk fun τ => roundAct ℂ n (wSh (lam τ) c) (g τ)
structure Rp {K ι : Type} [Field K] [Fintype ι] (σ : K →+* ℂ) {n : ℕ} (lam : ι → DomWeight n) (c : ℤ) where
  d : ℕ
  d_pos : 0 < d
  co : (Fin d → ℂ) →ₗ[ℂ] MvPolynomial (ι × Fin n × Fin n) ℂ
  co_inj : Function.Injective co
  co_range : LinearMap.range co = CSpan lam
  co_int : ∀ (O : Subring K) y, co y ∈ spanO σ O lam ↔ ∀ a, ∃ r ∈ O, y a = σ r
  rho : (ι → GL (Fin n) K) →* GL (Fin d) K
  rho_co : ∀ g y, co ((rho g : Matrix (Fin d) (Fin d) K).map σ *ᵥ y) =
    movC lam c (fun τ => Matrix.GeneralLinearGroup.map σ (g τ)) (co y)
  rho_int : ∀ (O : Subring K) g, (∀ τ, IntGL O (g τ)) → IntGL O (rho g)
  H : (Fin d → ℂ) →ₗ⋆[ℂ] (Fin d → ℂ) →ₗ[ℂ] ℂ
  H_pos : ∀ y, y ≠ 0 → 0 < (H y y).re
  H_symm : ∀ y y', H y y' = starRingEnd ℂ (H y' y)
  H_rho : ∀ g : ι → GL (Fin n) K,
    (∀ τ, ((g τ : Matrix (Fin n) (Fin n) K).map σ)ᴴ * (g τ : Matrix (Fin n) (Fin n) K).map σ = 1) →
    ∀ y y', H ((rho g : Matrix (Fin d) (Fin d) K).map σ *ᵥ y) ((rho g : Matrix (Fin d) (Fin d) K).map σ *ᵥ y') = H y y'
structure Ar (D : D7) (T : ℕ) [Fact T.Prime] where
  Lc : LocF T (ZMod T)
  [st : StarRing Lc.K]
  j : Lc.K →+* D.what₂.LL
  j_star : ∀ x, D.what₂.embLL (j (star x)) = starRingEnd ℂ (D.what₂.embLL (j x))
  seen : D.what₂.places.Pl → Bool
  int_on : ∀ w, D.what₂.places.resChar w = T → ∀ x, j (if seen w then x else star x) ∈ Ow D w ↔ x ∈ Lc.O
  Γ : ∀ n, Subgroup (GL (Fin n) Lc.K)
  unit : ∀ n, Γ n ≤ unitGL Lc.K n
  int_off : ∀ n, ∀ g ∈ Γ n, ∀ w, D.what₂.places.resChar w ≠ T → ∀ a b, j ((g : Matrix (Fin n) (Fin n) Lc.K) a b) ∈ Ow D w
  free : ∀ n, ∀ g ∈ Γ n, ∀ p : LocF.PP Lc n, g • p = p → g = 1
  fin : ∀ n, Finite (MulAction.orbitRel.Quotient (Γ n) (LocF.PP Lc n))
attribute [instance] Ar.st
end GlobalTheory.LvT.Inh


