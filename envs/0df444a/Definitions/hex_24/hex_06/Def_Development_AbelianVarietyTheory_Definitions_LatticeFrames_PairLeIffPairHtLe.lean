-- Prove2me | Definitions.hex_24.hex_06.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairLeIffPairHtLe
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairLeIffPairHtLe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:14:07.621463+00:00
-- url     : https://prove2.me/theorems/2406416c-6c3a-5f92-a140-767eba06af00
-- title:
--   Pair Le Iff Pair Ht Le
-- statement:
--   Definitions and structural lemmas for Pair Le Iff Pair Ht Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/PairLeIffPairHtLe.lean

import Mathlib
import Definitions.hex_2e.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightWith
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
import Definitions.hex_9d.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SlopeStepG
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
namespace GlobalTheory.Core.Ht2
open NumberField Formalism.BasicNotions
section Generic
variable {K : Type} [Field K] [NumberField K] [StarRing K]
abbrev nrm (A : HLat K) (v : InfinitePlace K) (x : A.V) : ℝ := Formalism.HermitianLatticesTheory.normAt A.b A.X v x
def Framed (A : HLat K) : Prop := ∀ v, IsUnit (A.X v).det
def IsoAll (N A : HLat K) (e : N.V →ₗ[K] A.V) : Prop := ∀ v x, nrm A v (e x) = nrm N v x
def Norming (B M : HLat K) (pr : B.V →ₗ[K] Module.Dual K M.V) : Prop :=
  ∀ (w : B.V) (v : InfinitePlace K), ∃ z, v (pr w z) = nrm B v w ^ 2 ∧ nrm M v z = nrm B v w
def Reads (N B A M : HLat K) (Ψ : N.V →ₗ[K] B.V) (Φ : A.V →ₗ[K] Module.Dual K M.V) : Prop :=
  ∃ (e : N.V →ₗ[K] A.V) (pr : B.V →ₗ[K] Module.Dual K M.V),
    IsoAll N A e ∧ Norming B M pr ∧ ∀ x, Φ (e x) = pr (Ψ x)
def PairLe (A M : HLat K) (Φ : A.V →ₗ[K] Module.Dual K M.V) (h : ℝ) : Prop :=
  ∃ c : InfinitePlace K → ℝ, (∀ v x y, v (Φ x y) ^ 2 ≤ Real.exp (c v) * nrm A v x ^ 2 * nrm M v y ^ 2) ∧
    (1 / (Formalism.HN.nPl K : ℝ)) * ∑ v, c v ≤ h
def ValLe (N B : HLat K) (Ψ : N.V →ₗ[K] B.V) (h : ℝ) : Prop :=
  ∃ c : InfinitePlace K → ℝ, (∀ v x, nrm B v (Ψ x) ^ 2 ≤ Real.exp (c v) * nrm N v x ^ 2) ∧
    (1 / (Formalism.HN.nPl K : ℝ)) * ∑ v, c v ≤ h
theorem nrm_nonneg (A : HLat K) (v : InfinitePlace K) (x : A.V) : 0 ≤ nrm A v x :=
  Real.sqrt_nonneg _
theorem Norming.nrm_le {B M : HLat K} {pr : B.V →ₗ[K] Module.Dual K M.V} (hn : Norming B M pr) (w : B.V) (v : InfinitePlace K)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ y, v (pr w y) ≤ C * nrm M v y) : nrm B v w ≤ C := by
  obtain ⟨z, hz, hzn⟩ := hn w v
  have hw := nrm_nonneg B v w
  have hle := h z
  rw [hz, hzn] at hle
  nlinarith
theorem Reads.exists_nrm_le {N B A M : HLat K} {Ψ : N.V →ₗ[K] B.V} {Φ : A.V →ₗ[K] Module.Dual K M.V}
    (hr : Reads N B A M Ψ Φ) : ∃ e : N.V →ₗ[K] A.V, IsoAll N A e ∧ ∀ x v (C : ℝ), 0 ≤ C →
      (∀ y, v (Φ (e x) y) ≤ C * nrm M v y) → nrm B v (Ψ x) ≤ C := by
  obtain ⟨e, pr, he, hn, hΦ⟩ := hr
  refine ⟨e, he, fun x v C hC hb => hn.nrm_le (Ψ x) v hC fun y => ?_⟩
  rw [← hΦ x]
  exact hb y
theorem valLe_of_reads {N B A M : HLat K} {Ψ : N.V →ₗ[K] B.V} {Φ : A.V →ₗ[K] Module.Dual K M.V} {h : ℝ}
    (hr : Reads N B A M Ψ Φ) (hp : PairLe A M Φ h) : ValLe N B Ψ h := by
  obtain ⟨c, hc, hmean⟩ := hp
  obtain ⟨e, he, hbd⟩ := hr.exists_nrm_le
  refine ⟨c, fun v x => ?_, hmean⟩

  have hs : Real.exp (c v / 2) ^ 2 = Real.exp (c v) := by
    rw [sq, ← Real.exp_add, add_halves]
  have hE : 0 ≤ Real.exp (c v / 2) := (Real.exp_pos _).le
  have hN := nrm_nonneg N v x
  have key : nrm B v (Ψ x) ≤ Real.exp (c v / 2) * nrm N v x := by
    refine hbd x v _ (mul_nonneg hE hN) fun y => ?_
    have h1 := hc v (e x) y
    rw [he v x, ← hs] at h1
    have hM := nrm_nonneg M v y
    have hb : 0 ≤ Real.exp (c v / 2) * nrm N v x * nrm M v y := mul_nonneg (mul_nonneg hE hN) hM
    nlinarith
  have hk := nrm_nonneg B v (Ψ x)
  calc nrm B v (Ψ x) ^ 2 ≤ (Real.exp (c v / 2) * nrm N v x) ^ 2 := by nlinarith
    _ = Real.exp (c v) * nrm N v x ^ 2 := by rw [mul_pow, hs]
end Generic
namespace Std
variable (K : Type) [Field K] [NumberField K] [StarRing K] (n : ℕ)
@[reducible] def lat : HLat K where
  V := Fin n → K
  ι := Fin n
  b := Pi.basisFun K (Fin n)
  X := fun _ => 1
  L := Submodule.pi Set.univ (fun _ => (1 : Submodule (𝓞 K) K))
def dot : (lat K n).V →ₗ[K] Module.Dual K (lat K n).V := dotProductBilin K K
variable {K n}
theorem dot_apply (x y : Fin n → K) : dot K n x y = ∑ i, x i * y i := rfl
theorem nrm_sq (v : InfinitePlace K) (x : Fin n → K) : nrm (lat K n) v x ^ 2 = ∑ i, ‖v.embedding (x i)‖ ^ 2 := by
  unfold nrm Formalism.HermitianLatticesTheory.normAt Formalism.HermitianLatticesTheory.cnorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Formalism.HermitianLatticesTheory.fcoord, Formalism.HermitianLatticesTheory.vecAt, lat]
theorem norming_dot [IsGalois ℚ K] : Norming (lat K n) (lat K n) (dot K n) := by
  intro w v

  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) v.embedding
    (NumberField.ComplexEmbedding.conjugate v.embedding) (RingHom.ext_rat _ _)
  have hc : ∀ a, v.embedding (σ.symm a) = starRingEnd ℂ (v.embedding a) := fun a =>
    RingHom.congr_fun hσ a
  refine ⟨fun i => σ.symm (w i), ?_, ?_⟩
  · rw [nrm_sq, dot_apply, ← NumberField.InfinitePlace.norm_embedding_eq, map_sum]
    simp only [map_mul, hc, Complex.mul_conj]
    rw [← Complex.ofReal_sum, Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)]
    simp only [Complex.normSq_eq_norm_sq]
  · have h2 : nrm (lat K n) v (fun i => σ.symm (w i)) ^ 2 = nrm (lat K n) v w ^ 2 := by
      rw [nrm_sq, nrm_sq]
      simp only [hc, Complex.norm_conj]
    rw [← Real.sqrt_sq (nrm_nonneg _ v w), ← h2, Real.sqrt_sq (nrm_nonneg _ _ _)]
theorem reads_dot [IsGalois ℚ K] {m : ℕ} (Ψ : (lat K n).V →ₗ[K] (lat K m).V) :
    Reads (lat K n) (lat K m) (lat K n) (lat K m) Ψ (dot K m ∘ₗ Ψ) :=
  ⟨LinearMap.id, dot K m, fun _ _ => rfl, norming_dot, fun _ => rfl⟩
theorem pairLe_dot : PairLe (lat K n) (lat K n) (dot K n) 0 := by
  refine ⟨fun _ => 0, fun v x y => ?_, by simp⟩
  rw [Real.exp_zero, one_mul, nrm_sq, nrm_sq, dot_apply,
    ← NumberField.InfinitePlace.norm_embedding_eq, map_sum]

  have h1 : ‖∑ i, v.embedding (x i * y i)‖ ≤ ∑ i, ‖v.embedding (x i)‖ * ‖v.embedding (y i)‖ :=
    (norm_sum_le _ _).trans_eq (by simp only [map_mul, norm_mul])
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v.embedding (x i)‖)
    (fun i => ‖v.embedding (y i)‖)
  have h0 := norm_nonneg (∑ i, v.embedding (x i * y i))
  calc ‖∑ i, v.embedding (x i * y i)‖ ^ 2 ≤ (∑ i, ‖v.embedding (x i)‖ * ‖v.embedding (y i)‖) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2
example [IsGalois ℚ K] : ValLe (lat K 2) (lat K 2) LinearMap.id 0 := valLe_of_reads (reads_dot LinearMap.id) pairLe_dot
end Std
def PsiReads (D : D7) (u : D.what₂.Word) (A M : HLat D.what₂.LL) (Φ : A.V →ₗ[D.what₂.LL] Module.Dual D.what₂.LL M.V) : Prop :=
  Reads (D.div.Nu u) (Rk.Pt D u) A M (Rk.Psi D u) Φ
end GlobalTheory.Core.Ht2
end


