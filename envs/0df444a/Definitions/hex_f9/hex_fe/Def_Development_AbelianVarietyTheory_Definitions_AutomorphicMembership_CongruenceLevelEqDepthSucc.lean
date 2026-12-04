-- Prove2me | Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:33:21.454627+00:00
-- url     : https://prove2.me/theorems/f9fe3370-0da3-5fe1-a1b8-c3ff32daace1
-- title:
--   Congruence Level Eq Depth Succ
-- statement:
--   Definitions and structural lemmas for Congruence Level Eq Depth Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CongruenceLevelEqDepthSucc.lean

import Mathlib
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_60.hex_55.Thm_Formalism_L2_Col_blkDet_diagEmb
import Theorems.hex_0c.hex_f2.Thm_Formalism_L2_Col_blkIdx_replicate_lt
import Theorems.hex_a5.hex_5b.Thm_Formalism_L2_Col_blkIdx_replicate_of_le
import Theorems.hex_32.hex_25.Thm_Formalism_L2_Col_detChar_apply
import Theorems.hex_97.hex_b1.Thm_Formalism_L2_Col_diagEmb_injective
import Theorems.hex_46.hex_12.Thm_Formalism_L2_Col_diagEmb_val
import Theorems.hex_7b.hex_20.Thm_Formalism_L2_Col_exists_diagEmb
import Theorems.hex_3d.hex_19.Thm_Formalism_L2_Col_firstBlock_diagEmb_eq
import Theorems.hex_d4.hex_2c.Thm_Formalism_L2_Col_mem_btG
import Theorems.hex_4b.hex_d2.Thm_Formalism_L2_Col_twistPrimes_trivialTuple_empty
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b9.hex_4e.Thm_GlobalTheory_Mem_Col2_levRed_root
import Theorems.hex_55.hex_fb.Thm_GlobalTheory_Mem_Col2_mem_levRed
import Theorems.hex_b2.hex_68.Thm_GlobalTheory_Mem_Col2_tilF_deco
import Theorems.hex_ff.hex_1b.Thm_GlobalTheory_TopStep_extGH_apply
import Theorems.hex_6c.hex_93.Thm_GlobalTheory_TopStep_extI_val
import Theorems.hex_95.hex_98.Thm_GlobalTheory_TopStep_redGL_extI
import Theorems.hex_57.hex_16.Thm_GlobalTheory_TopStep_redGL_of_prinCong
import Theorems.hex_cd.hex_3c.Thm_GlobalTheory_TopStep_redV_redGL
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
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Diag
variable {κ K : Type} [CommRing κ] [Field K] {N n : ℕ}
theorem lev_ext {l l' : Lev κ K n} (e : l.H = l'.H) (e' : ∀ a h h', l.lam ⟨a, h⟩ = l'.lam ⟨a, h'⟩) : l = l' := by
  obtain ⟨H, lam⟩ := l
  obtain ⟨H', lam'⟩ := l'
  obtain rfl : H = H' := e
  obtain rfl : lam = lam' := MonoidHom.ext fun a => e' a.1 a.2 a.2
  rfl
def levDiag (h : n ≤ N) (l : Lev κ K n) : Lev κ K N where
  H := l.H.map (diagEmb κ h)
  lam := l.lam.comp (l.H.equivMapOfInjective _ (diagEmb_injective h)).symm.toMonoidHom
variable (h : n ≤ N) (l : Lev κ K n)
theorem diagEmb_mem_levDiag (g : GL (Fin n) κ) : diagEmb κ h g ∈ (levDiag h l).H ↔ g ∈ l.H :=
  Subgroup.mem_map_iff_mem (diagEmb_injective h)
theorem levDiag_lam {a : GL (Fin N) κ} {g : GL (Fin n) κ} (e : a = diagEmb κ h g) (ha : a ∈ (levDiag h l).H) (hg : g ∈ l.H) :
    (levDiag h l).lam ⟨a, ha⟩ = l.lam ⟨g, hg⟩ := by
  subst e
  exact congrArg l.lam ((l.H.equivMapOfInjective _ (diagEmb_injective h)).symm_apply_apply ⟨g, hg⟩)
theorem firstBlock_diagEmb_eq {r : ℕ} (hr : r ≤ n) (bl : List ℕ) (g : GL (Fin n) κ) (hg : g ∈ blockUT n κ r bl)
    (hg' : diagEmb κ h g ∈ blockUT N κ r bl) : blk0 N κ (hr.trans h) bl ⟨_, hg'⟩ = blk0 n κ hr bl ⟨g, hg⟩ := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  exact diagMat_of_lt (g : Matrix (Fin n) (Fin n) κ) (i := Fin.castLE (hr.trans h) i) (j := Fin.castLE (hr.trans h) j)
    (lt_of_lt_of_le i.2 hr) (lt_of_lt_of_le j.2 hr)
theorem diagEmb_mem_blockUT' {r : ℕ} (bl : List ℕ) {g : GL (Fin n) κ} (hg : g ∈ blockUT n κ r bl) :
    diagEmb κ h g ∈ blockUT N κ r bl := by
  refine mem_btG.2 fun i j hij => ?_
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  rw [diagEmb_val]
  by_cases hi : i.1 < n
  · by_cases hj : j.1 < n
    · rw [diagMat_of_lt _ hi hj]
      exact mem_btG.1 hg ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
    · rw [diagMat_of_not_right _ _ hj, Matrix.one_apply_ne hne]
  · rw [diagMat_of_not_left _ _ hi, Matrix.one_apply_ne hne]
theorem levDiag_HPar {r t m : ℕ} (hN : N = n + 1) (hn : n = r + m * t) (hr : r ≤ n) (hr' : r ≤ N) (H₀ : Subgroup (GL (Fin r) κ))
    (lam₀ : H₀ →* Kˣ) (χ : ℕ → κˣ →* Kˣ) :
    levDiag h (⟨HPar n κ hr (List.replicate m t) H₀, lamPar hr _ lam₀ χ⟩ : Lev κ K n) =
      ⟨HPar N κ hr' (List.replicate m t) H₀ ⊓ fixCol N κ (r + m * t),
        (lamPar hr' _ lam₀ χ).comp (Subgroup.inclusion inf_le_left)⟩ := by
  subst hN hn
  have hc : ∀ i, r + m * t ≤ i → coarse r (List.replicate m t) i = m + 1 := fun i hi => by
    rw [coarse_of_le (by omega), blkIdx_replicate_of_le t m _ (by omega)]
  refine lev_ext (Subgroup.ext fun M => ⟨?_, ?_⟩) ?_
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨h1, h2⟩ := mem_HPar.1 hg
    exact ⟨mem_HPar.2 ⟨diagEmb_mem_blockUT' h _ h1, by rwa [firstBlock_diagEmb_eq h hr _ g h1]⟩, diagEmb_mem_fixCol _ le_rfl g⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := mem_HPar.1 h1
    obtain ⟨g, rfl, hge⟩ := exists_diagEmb M h2 fun j hj => mem_btG.1 h3 _ j (by
      rw [Fin.val_last, hc _ le_rfl]
      by_cases c : j.1 < r
      · rw [coarse_of_lt c]; omega
      · have := blkIdx_replicate_lt t m (j.1 - r) (by omega)
        rw [coarse_of_le (by omega)]; omega)
    have h5 : g ∈ blockUT _ κ r (List.replicate m t) := mem_btG.2 fun i j hij => by
      rw [hge]; exact mem_btG.1 h3 i.castSucc j.castSucc hij
    exact ⟨g, mem_HPar.2 ⟨h5, by rwa [firstBlock_diagEmb_eq h hr _ g h5] at h4⟩, rfl⟩
  · rintro a ha ha'
    obtain ⟨g, hg, rfl⟩ := id ha
    rw [levDiag_lam h _ rfl ha hg]
    have h1 := HPar_le hr _ H₀ hg
    have h2 := diagEmb_mem_blockUT' h _ h1
    show lam₀ (HPar0 hr _ H₀ ⟨g, hg⟩) * detChar χ _ r _ ⟨g, h1⟩ =
      lam₀ (HPar0 hr' _ H₀ ⟨_, ha'.1⟩) * detChar χ _ r _ ⟨_, h2⟩
    congr 1
    · exact congrArg lam₀ (Subtype.ext (firstBlock_diagEmb_eq h hr _ g h1 h2).symm)
    · rw [detChar_apply, detChar_apply]
      refine Finset.prod_congr rfl fun c hc' => ?_
      rw [blkDet_diagEmb h _ (c + 1) (fun i hi => by
        have := Finset.mem_range.1 hc'
        rw [List.length_replicate] at this
        rw [hc i hi]; omega) g h1]
end Diag
section Cong
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {N n : ℕ}
variable (hN : N = n + 1) (P : HeightOneSpectrum (𝓞 E)) (c : ℕ) (l : Lev (𝓞 E ⧸ P.asIdeal) K n)
theorem sup_prinCong_le : (levRed P l).H.map (extI hN P) ⊔ prinCong N P (c + 1) ≤ (levRed P (levDiag (by omega : n ≤ N) l)).H := by
  refine sup_le ?_ fun k hk => ?_
  · rintro _ ⟨j, hj, rfl⟩
    rw [mem_levRed, redGL_extI, diagEmb_mem_levDiag]
    exact hj
  · rw [mem_levRed, redGL_of_prinCong c.succ_pos hk]
    exact one_mem _
def levCong : LevI E K N P where
  H := (levRed P l).H.map (extI hN P) ⊔ prinCong N P (c + 1)
  lam := (levRed P (levDiag (by omega : n ≤ N) l)).lam.comp (Subgroup.inclusion (sup_prinCong_le hN P c l))
variable {P}
theorem mem_levCong (k : GLint E N P) :
    k ∈ (levCong hN P c l).H ↔ ∃ j ∈ (levRed P l).H, (extI hN P j)⁻¹ * k ∈ prinCong N P (c + 1) := by
  show k ∈ (((levRed P l).H.map (extI hN P) ⊔ prinCong N P (c + 1) : Subgroup _) : Set _) ↔ _
  rw [Subgroup.mul_normal]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, b, hb, rfl⟩
    exact ⟨j, hj, by simpa using hb⟩
  · rintro ⟨j, hj, hb⟩
    exact ⟨_, ⟨j, hj, rfl⟩, _, hb, mul_inv_cancel_left _ _⟩
theorem inv_mul_mem_prinCong (a k : GLint E N P) : a⁻¹ * k ∈ prinCong N P c ↔
    ∀ x ∈ stdAt E N P, ((qOf P : E) ^ c)⁻¹ • (k.1 x - a.1 x) ∈ stdAt E N P := by
  refine forall₂_congr fun x _ => ?_
  have e : (a⁻¹ * k).1 x - x = (a⁻¹).1 (k.1 x - a.1 x) := by
    rw [map_sub]
    exact congrArg _ (LinearEquiv.symm_apply_apply a.1 x).symm
  rw [e, ← map_smul]
  exact (a⁻¹).2 _
theorem mem_levCong_iff (k : GLint E N P) :
    k ∈ (levCong hN P c l).H ↔ ∃ j ∈ (levRed P l).H,
      ∀ x ∈ stdAt E N P, ((qOf P : E) ^ (c + 1))⁻¹ • (k.1 x - sumE hN j.1 1 x) ∈ stdAt E N P := by
  simp only [mem_levCong, inv_mul_mem_prinCong, extI_val]
theorem prinCong_le_levCong : prinCong N P (c + 1) ≤ (levCong hN P c l).H := le_sup_right
theorem extI_mem_levCong (j : GLint E n P) : extI hN P j ∈ (levCong hN P c l).H ↔ j ∈ (levRed P l).H := by
  refine ⟨fun h => ?_, fun h => (mem_levCong hN c l _).2 ⟨j, h, by simpa using one_mem _⟩⟩
  have := sup_prinCong_le hN P c l h
  rwa [mem_levRed, redGL_extI, diagEmb_mem_levDiag] at this
theorem levCong_lam {k : GLint E N P} (hk : k ∈ (levCong hN P c l).H) {j : GLint E n P} (hj : j ∈ (levRed P l).H)
    (h : (extI hN P j)⁻¹ * k ∈ prinCong N P (c + 1)) : (levCong hN P c l).lam ⟨k, hk⟩ = (levRed P l).lam ⟨j, hj⟩ := by
  have e := redGL_of_prinCong c.succ_pos h
  rw [map_mul, map_inv, inv_mul_eq_one, redGL_extI] at e
  exact levDiag_lam _ l e.symm (sup_prinCong_le hN P c l hk) hj
theorem levCong_lam_extI {j : GLint E n P} (hk : extI hN P j ∈ (levCong hN P c l).H) (hj : j ∈ (levRed P l).H) :
    (levCong hN P c l).lam ⟨_, hk⟩ = (levRed P l).lam ⟨j, hj⟩ := levCong_lam hN c l hk hj (by simpa using one_mem _)
theorem levCong_last {k : GLint E N P} (hk : k ∈ (levCong hN P c l).H) {x : Sp E N} (hx : x ∈ stdAt E N P) :
    IntAt P (((qOf P : E) ^ (c + 1))⁻¹ * (k.1 x (Br.iL hN) - x (Br.iL hN))) := by
  obtain ⟨j, -, h⟩ := (mem_levCong_iff hN c l k).1 hk
  have := mem_stdAt.1 (h x hx) (Br.iL hN)
  rwa [Pi.smul_apply, Pi.sub_apply, sumE_last, Units.val_one, one_mul] at this
instance levCong_finiteIndex : (levCong hN P c l).H.FiniteIndex := Subgroup.finiteIndex_of_le (prinCong_le_levCong hN c l)
theorem levCong_root : ∃ m : ℕ, 0 < m ∧ ∀ k, (levCong hN P c l).lam k ^ m = 1 := by
  obtain ⟨m, hm, h⟩ := levRed_root P (levDiag (by omega : n ≤ N) l)
  exact ⟨m, hm, fun k => h _⟩
end Cong
section Top
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (P : LevFam X.E X.K R.r Pr.vGs)
theorem N_succ_of_eq {j : ℕ} (h : j = R.m) : R.N j = (R.N R.m - 1) + 1 := h ▸ N_m_succ R
def levGTop : LevFam X.E X.K (R.N R.m) Pr.vGs := fun w => levDiag (Nat.sub_le _ 1) (rowTyG Ch P w)
variable (R) in

def levQTop (c : ℕ) : LevQFam X.E X.K (R.N R.m) (QE sel (mu : Chr X.F X.E X.K)) := fun Q =>
  levCong (N_m_succ R) Q.1 c (rowTyQ R (mu : Chr X.F X.E X.K) (QE sel (mu : Chr X.F X.E X.K)) Q)
open Classical in

def topLevAt (c : ℕ) : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K)) where
  levG j := if h : j = R.m then fun w => levDiag (by have := N_succ_of_eq h; omega) (rowTyG Ch P w) else fun _ => ⟨⊤, 1⟩
  levQ j := if h : j = R.m then
      fun Q => levCong (N_succ_of_eq h) Q.1 c (rowTyQ R (mu : Chr X.F X.E X.K) (QE sel (mu : Chr X.F X.E X.K)) Q)
    else LevQFam.top X.E X.K (R.N j) _
  pref u j p := ∀ h : j = R.m, ∃ d : XPt Pr R sel mu, p = tilFr (N_succ_of_eq h) (Pr.piT u) d
variable (R) in

def topDep (M : ℕ) : ℕ := max (4 * R.m) (2 * R.m + 2 * M - 1)
variable (R) in

theorem topDep_succ (M : ℕ) : topDep R M + 1 = max (4 * R.m + 1) (2 * R.m + 2 * M) := by
  have := R.two_le_m
  unfold topDep
  omega
def topLev : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K)) := topLevAt Ch sel mu P (topDep R cst.M)
theorem topLevAt_levG_m (c : ℕ) : (topLevAt Ch sel mu P c).levG R.m = levGTop Ch P := dif_pos rfl
theorem topLevAt_levQ_m (c : ℕ) : (topLevAt Ch sel mu P c).levQ R.m = levQTop R sel mu c := dif_pos rfl
theorem topLevAt_finiteIndex (c j : ℕ) (Q : QE sel (mu : Chr X.F X.E X.K)) : ((topLevAt Ch sel mu P c).levQ j Q).H.FiniteIndex := by
  by_cases h : j = R.m
  · subst h
    rw [topLevAt_levQ_m]
    exact levCong_finiteIndex _ _ _
  · rw [show (topLevAt Ch sel mu P c).levQ j = LevQFam.top X.E X.K (R.N j) _ from dif_neg h]
    exact ⟨fun e => one_ne_zero (Subgroup.index_top.symm.trans e)⟩
theorem topLevAt_root (c j : ℕ) (Q : QE sel (mu : Chr X.F X.E X.K)) :
    ∃ m : ℕ, 0 < m ∧ ∀ k, ((topLevAt Ch sel mu P c).levQ j Q).lam k ^ m = 1 := by
  by_cases h : j = R.m
  · subst h
    rw [topLevAt_levQ_m]
    exact levCong_root _ _ _
  · rw [show (topLevAt Ch sel mu P c).levQ j = LevQFam.top X.E X.K (R.N j) _ from dif_neg h]
    exact ⟨1, one_pos, fun _ => pow_one _⟩
theorem topLev_levG_m : (topLev Ch sel mu cst P).levG R.m = levGTop Ch P := dif_pos rfl
theorem topLev_levQ_m : (topLev Ch sel mu cst P).levQ R.m = levQTop R sel mu (topDep R cst.M) := dif_pos rfl
theorem topLev_pref_m (u : Pr.Word) (p : ChPt (R := R) sel mu u R.m) :
    (topLev Ch sel mu cst P).pref u R.m p ↔ ∃ d, p = tilF sel mu u d := ⟨fun h => h rfl, fun h _ => h⟩
theorem mem_levGTop (w : Pr.vGs) (a : GL (Fin (R.N R.m)) (𝓞 X.E ⧸ w.1.asIdeal)) :
    a ∈ (levGTop Ch P w).H ↔ ∃ g ∈ (rowTyG Ch P w).H, diagEmb _ (Nat.sub_le _ 1) g = a := Iff.rfl
theorem mem_levGTop_grp (a : GLG X.E (R.N R.m) Pr.vGs) :
    a ∈ (levGTop Ch P).grp ↔ ∃ h ∈ (rowTyG Ch P).grp, extGH (N_m_succ R) h = a := by
  constructor
  · intro ha
    choose g hg e using fun w => (mem_levGTop Ch P w _).1 (ha w (Set.mem_univ w))
    exact ⟨g, fun w _ => hg w, funext fun w => (extGH_apply _ g w).trans (e w)⟩
  · rintro ⟨h, hh, rfl⟩ w -
    exact ⟨h w, hh w (Set.mem_univ w), (extGH_apply _ h w).symm⟩
theorem levGTop_eq (w : Pr.vGs) : levGTop Ch P w =
    ⟨HPar (R.N R.m) _ ((r_le_X' R).trans (Nat.sub_le _ 1)) (List.replicate R.m R.t) (P w).H ⊓ fixCol _ _ (R.r + R.m * R.t),
      (lamPar _ _ (P w).lam (chiAt Ch w)).comp (Subgroup.inclusion inf_le_left)⟩ :=
  levDiag_HPar _ (N_m_succ R) (rank_X'_eq R) _ _ _ _ _
variable {sel mu} in

theorem extQ_mem_levQTop (c : ℕ) (a : GLQ X.E (R.N R.m - 1) (QE sel (mu : Chr X.F X.E X.K))) :
    extQ X.E (N_m_succ R) _ a ∈ (levQTop R sel mu c).grp ↔ a ∈ (levQX R sel mu).grp :=
  forall₂_congr fun Q _ => extI_mem_levCong (N_m_succ R) c _ (a Q)
section Ok
variable (hPr : Pr.Ok) (hQ : ∀ (u : Pr.Word) (Q : QE sel (mu : Chr X.F X.E X.K)), Pr.piT u ∉ Q.1.asIdeal)
include hPr hQ
theorem topLevAt_ok (c : ℕ) : (topLevAt Ch sel mu P c).Ok where
  idx := topLevAt_finiteIndex Ch sel mu P c
  root j Q g := by
    obtain ⟨m, h, h'⟩ := topLevAt_root Ch sel mu P c j Q
    exact ⟨m, h, h' g⟩
  levG_top a ha := by
    rw [topLevAt_levG_m] at ha
    obtain ⟨h, -, e⟩ := (mem_levGTop_grp Ch P a).1 ha
    exact ⟨h, e⟩
  levQ_last Q k hk x hx := by
    rw [topLevAt_levQ_m] at hk
    obtain ⟨g, -, e⟩ := sup_prinCong_le _ _ _ _ hk
    have h2 := congrFun (redV_redGL k hx) (Br.iL (N_m_succ R))
    rw [← e] at h2
    refine h2.trans ?_
    simp only [Matrix.mulVec, dotProduct, diagEmb_val]
    have hh : ¬ (Br.iL (N_m_succ R)).1 < R.N R.m - 1 := lt_irrefl (R.N R.m - 1)
    simp only [diagMat_of_not_left _ _ hh]
    simp [Matrix.one_apply, redV]
  levQ_ini Q k hk i := by
    rw [topLevAt_levQ_m] at hk
    obtain ⟨g, -, e⟩ := sup_prinCong_le _ _ _ _ hk
    have h2 := congrFun (redV_redGL k (single_mem_stdAt (Br.iL (N_m_succ R)))) (Br.iC (N_m_succ R) i)
    rw [← e, redV_single, Matrix.mulVec_single_one] at h2
    refine h2.trans ?_
    show diagMat _ _ _ _ _ = 0
    have hh : ¬ (Br.iL (N_m_succ R)).1 < R.N R.m - 1 := lt_irrefl (R.N R.m - 1)
    rw [diagMat_of_not_right _ _ hh, Matrix.one_apply_ne]
    exact fun h => absurd (congrArg Fin.val h) i.2.ne
  pref_off u j h p := fun h' => absurd h' h
  pref_top u p h := by
    obtain ⟨d, rfl⟩ : ∃ d, p = tilF sel mu u d := h rfl
    exact ⟨d.deco, tilF_deco sel mu hPr u (hQ u) d⟩
theorem topLev_ok : (topLev Ch sel mu cst P).Ok := topLevAt_ok Ch sel mu P hPr hQ _
end Ok
theorem extGH_mem_topLev (h : (rowTyG Ch P).grp) : extGH (N_m_succ R) h.1 ∈ ((topLev Ch sel mu cst P).levG R.m).grp := by
  rw [topLev_levG_m]
  exact (mem_levGTop_grp Ch P _).2 ⟨h.1, h.2, rfl⟩
theorem extQ_mem_topLev (c : (levQX R sel mu).grp) : extQ X.E (N_m_succ R) _ c.1 ∈ ((topLev Ch sel mu cst P).levQ R.m).grp := by
  rw [topLev_levQ_m]
  exact (extQ_mem_levQTop _ _).2 c.2
abbrev TopG : Type := FrmG ((topLev Ch sel mu cst P).levG R.m) ((topLev Ch sel mu cst P).levQ R.m)
def extTop : FrmG (rowTyG Ch P) (levQX R sel mu) →* TopG Ch sel mu cst P :=
  (extUH (N_m_succ R)).prodMap
    ((((extGH (N_m_succ R)).comp (Subgroup.subtype _)).codRestrict _ (extGH_mem_topLev Ch sel mu cst P)).prodMap
      (((extQ X.E (N_m_succ R) _).comp (Subgroup.subtype _)).codRestrict _ (extQ_mem_topLev Ch sel mu cst P)))
section Til
variable (hPr : Pr.Ok) (u : Pr.Word) (hQ : ∀ Q : QE sel (mu : Chr X.F X.E X.K), Pr.piT u ∉ Q.1.asIdeal)
include hPr hQ
end Til
variable (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
example (u : Pr.Word) : ∃ p, (topLev Ch sel mu cst P).pref u R.m p :=
  ⟨_, (topLev_pref_m Ch sel mu cst P u _).2 ⟨DecoF.base _ _ _ _ _, rfl⟩⟩
example (c : ℕ) (Q : QE sel (mu : Chr X.F X.E X.K)) (h : (levQX R sel mu Q).H)
    (hk : extI (N_m_succ R) Q.1 h.1 ∈ (levQTop R sel mu c Q).H) :
    (levQTop R sel mu c Q).lam ⟨_, hk⟩ *
      lamQP (mu : Chr X.F X.E X.K) Q.1 (R.N R.m - 1) R.r (R.m * R.t) ⟨redGL _ Q.1 h.1, h.2⟩ = 1 := by
  rw [show (levQTop R sel mu c Q).lam ⟨_, hk⟩ = (levQX R sel mu Q).lam h from levCong_lam_extI _ _ _ hk h.2]
  exact inv_mul_cancel _
example (w : Pr.vGs) : ((topLev Ch sel mu cst P).levG R.m w).H ≤ fixCol _ _ (R.r + R.m * R.t) := by
  rw [topLev_levG_m, levGTop_eq]
  exact inf_le_right
example (Q : QE sel (mu : Chr X.F X.E X.K)) (k : GLint X.E (R.N R.m) Q.1) (hk : k ∈ ((topLev Ch sel mu cst P).levQ R.m Q).H)
    (x : Sp X.E (R.N R.m)) (hx : x ∈ stdAt X.E (R.N R.m) Q.1) :
    IntAt Q.1 (((qOf Q.1 : X.E) ^ max (4 * R.m + 1) (2 * R.m + 2 * cst.M))⁻¹ * (k.1 x (Br.iL (N_m_succ R)) - x (Br.iL (N_m_succ R)))) := by
  rw [topLev_levQ_m] at hk
  rw [← topDep_succ]
  exact levCong_last _ _ _ hk hx
example (h : R.m = 2) : topDep R 1 + 1 = 9 ∧ topDep R 5 + 1 = 14 := by
  rw [topDep_succ, topDep_succ, h]
  exact ⟨rfl, rfl⟩
example (hPr : Pr.Ok) (cst : LocCst X (rowSG Pr sel (mu0 X.F X.E X.K S))) : (topLev Ch sel (mu0 X.F X.E X.K S) cst P).Ok :=
  topLev_ok Ch sel _ cst P hPr fun u Q => by
    obtain ⟨Q, hQ⟩ := Q
    rw [twistPrimes_trivialTuple_empty] at hQ
    simp at hQ
end Top
end GlobalTheory.Mem.Col2


