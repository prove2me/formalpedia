-- Prove2me | Definitions.hex_45.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteGroupDataSeriesIdempotentsLabelSums
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteGroupDataSeriesIdempotentsLabelSums
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:18:44.267471+00:00
-- url     : https://prove2.me/theorems/4579224a-d025-5965-bacd-da0542a860eb
-- title:
--   Exists Finite Group Data Series Idempotents Label Sums
-- statement:
--   Definitions and structural lemmas for Exists Finite Group Data Series Idempotents Label Sums, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteGroupDataSeriesIdempotentsLabelSums.lean

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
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
attribute [local simp] Formalism.NG.epsMap_apply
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
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
namespace GlobalTheory.LzExist
section Alg
variable {A : Type} [Ring A] [Algebra ℂ A]
def IsDecomp (S : Finset A) : Prop :=
  (∀ e ∈ S, e * e = e) ∧ (∀ e ∈ S, ∀ z : A, e * z = z * e) ∧ (∀ e ∈ S, e ≠ 0) ∧
    (∀ e ∈ S, ∀ f ∈ S, e ≠ f → e * f = 0) ∧ ∑ e ∈ S, e = 1
def IsPrim (S : Finset A) : Prop :=
  ∀ t ∈ S, ∀ x : A, x * x = x → (∀ z, x * z = z * x) → x * t = x → x = 0 ∨ x = t
theorem linInd {S : Finset A} (h : IsDecomp S) : LinearIndependent ℂ (fun x : S => (x : A)) := by
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h1 : (∑ j ∈ s, c j • (j : A)) * (i : A) = c i • (i : A) := by
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, h.1 _ i.2]
    · intro j _ hji
      rw [smul_mul_assoc, h.2.2.2.1 _ j.2 _ i.2 (fun e => hji (Subtype.ext e)), smul_zero]
    · intro h'; exact absurd hi h'
  rw [hs, zero_mul] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_right (h.2.2.1 _ i.2)
theorem card_le [Module.Finite ℂ A] {S : Finset A} (h : IsDecomp S) : S.card ≤ Module.finrank ℂ A := by
  have := (linInd h).fintype_card_le_finrank
  simpa using this
theorem refine_decomp [DecidableEq A] {S : Finset A} (h : IsDecomp S) {t : A} (ht : t ∈ S) {x : A}
    (hx : x * x = x) (hc : ∀ z, x * z = z * x) (hxt : x * t = x) (h0 : x ≠ 0) (ht' : x ≠ t) :
    IsDecomp (insert x (insert (t - x) (S.erase t))) ∧
      (insert x (insert (t - x) (S.erase t))).card = S.card + 1 := by
  obtain ⟨hI, hC, hN, hO, hS⟩ := h
  have htx : t * x = x := by rw [← hc t, hxt]
  have hxs : ∀ s ∈ S.erase t, x * s = 0 := by
    intro s hs
    obtain ⟨hst, hs⟩ := Finset.mem_erase.1 hs
    rw [← hxt, mul_assoc, hO t ht s hs (Ne.symm hst), mul_zero]
  have hsx : ∀ s ∈ S.erase t, s * x = 0 := fun s hs => by rw [← hc s]; exact hxs s hs
  have hts : ∀ s ∈ S.erase t, (t - x) * s = 0 := by
    intro s hs
    obtain ⟨hst, hs'⟩ := Finset.mem_erase.1 hs
    rw [sub_mul, hO t ht s hs' (Ne.symm hst), hxs s hs, sub_zero]
  have hst' : ∀ s ∈ S.erase t, s * (t - x) = 0 := by
    intro s hs
    obtain ⟨hst, hs'⟩ := Finset.mem_erase.1 hs
    rw [mul_sub, hO s hs' t ht hst, hsx s hs, sub_zero]
  have hxtx : x * (t - x) = 0 := by rw [mul_sub, hxt, hx, sub_self]
  have htxx : (t - x) * x = 0 := by rw [sub_mul, htx, hx, sub_self]
  have htt : (t - x) * (t - x) = t - x := by
    rw [mul_sub, htxx, sub_zero, sub_mul, hI t ht, hxt]
  have htx0 : t - x ≠ 0 := fun h => ht' (sub_eq_zero.1 h).symm
  have hnot : ∀ y, y * y = y → y ≠ 0 → (∀ s ∈ S.erase t, y * s = 0) → y ∉ S.erase t := by
    intro y hy hy0 hys hmem
    exact hy0 (by rw [← hy]; exact hys y hmem)
  have hm1 : t - x ∉ S.erase t := hnot _ htt htx0 hts
  have hm2 : x ∉ insert (t - x) (S.erase t) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨fun e => h0 ?_, hnot _ hx h0 hxs⟩
    rw [← hx]; nth_rewrite 2 [e]; exact hxtx
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e he
    rw [Finset.mem_insert, Finset.mem_insert] at he
    rcases he with rfl | rfl | he
    · exact hx
    · exact htt
    · exact hI e (Finset.mem_of_mem_erase he)
  · intro e he z
    rw [Finset.mem_insert, Finset.mem_insert] at he
    rcases he with rfl | rfl | he
    · exact hc z
    · rw [sub_mul, mul_sub, hC t ht z, hc z]
    · exact hC e (Finset.mem_of_mem_erase he) z
  · intro e he
    rw [Finset.mem_insert, Finset.mem_insert] at he
    rcases he with rfl | rfl | he
    · exact h0
    · exact htx0
    · exact hN e (Finset.mem_of_mem_erase he)
  · intro e he f hf hef
    rw [Finset.mem_insert, Finset.mem_insert] at he hf
    rcases he with rfl | rfl | he <;> rcases hf with rfl | rfl | hf
    · exact absurd rfl hef
    · exact hxtx
    · exact hxs f hf
    · exact htxx
    · exact absurd rfl hef
    · exact hts f hf
    · exact hsx e he
    · exact hst' e he
    · exact hO e (Finset.mem_of_mem_erase he) f (Finset.mem_of_mem_erase hf) hef
  · rw [Finset.sum_insert hm2, Finset.sum_insert hm1, ← add_assoc, add_sub_cancel,
      Finset.add_sum_erase S (fun e => e) ht, hS]
  · rw [Finset.card_insert_of_notMem hm2, Finset.card_insert_of_notMem hm1,
      Finset.card_erase_of_mem ht]
    have := Finset.card_pos.2 ⟨t, ht⟩
    omega
theorem exists_prim [Module.Finite ℂ A] [Nontrivial A] : ∃ S : Finset A, IsDecomp S ∧ IsPrim S := by
  classical
  let P : ℕ → Prop := fun n => ∃ S : Finset A, IsDecomp S ∧ S.card = n
  have h1 : P 1 := ⟨{1}, ⟨by simp, by simp, by simp, by simp, by simp⟩, by simp⟩
  have hb : ∀ n, P n → n ≤ Module.finrank ℂ A := by
    rintro n ⟨S, hS, rfl⟩; exact card_le hS
  obtain ⟨S, hS, hc⟩ := Nat.findGreatest_spec (P := P) (m := 1) (n := Module.finrank ℂ A) (hb 1 h1) h1
  refine ⟨S, hS, ?_⟩
  intro t ht x hx hc' hxt
  by_contra hne
  rw [not_or] at hne
  obtain ⟨h2, h3⟩ := refine_decomp hS ht hx hc' hxt hne.1 hne.2
  have := Nat.le_findGreatest (P := P) (hb _ ⟨_, h2, rfl⟩) ⟨_, h2, rfl⟩
  omega
end Alg
section Lz
variable (g r : ℕ) [Fact g.Prime] (e : (ZMod g)[X] → MonoidAlgebra ℂ (GL (Fin r) (ZMod g)))
abbrev GA (a : ℕ) : Type := MonoidAlgebra ℂ (GL (Fin a) (ZMod g))
def decS (a : ℕ) : Finset (GA g a) := (exists_prim (A := GA g a)).choose
theorem decS_spec (a : ℕ) : IsDecomp (decS g a) ∧ IsPrim (decS g a) :=
  (exists_prim (A := GA g a)).choose_spec
def LabQ (a : ℕ) (x : GA g a) (f : (ZMod g)[X]) : Prop :=
  (f.Monic ∧ f.natDegree = a ∧ f.coeff 0 ≠ 0) ∧
    ∀ h : a = r, e f * cast (congrArg (GA g) h) x = cast (congrArg (GA g) h) x
open Classical in

def labF (a : ℕ) (x : GA g a) : (ZMod g)[X] :=
  if h : ∃ f, LabQ g r e a x f then h.choose else (X - C 1) ^ a
theorem labF_spec (a : ℕ) (x : GA g a) :
    (labF g r e a x).Monic ∧ (labF g r e a x).natDegree = a ∧ (labF g r e a x).coeff 0 ≠ 0 := by
  unfold labF
  split_ifs with h
  · exact h.choose_spec.1
  · refine ⟨(monic_X_sub_C 1).pow a, ?_, ?_⟩
    · rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    · rw [coeff_zero_eq_eval_zero]; simp
def lzE : PairedCharacterCondition.LzData g where
  Irr a := ↥(decS g a)
  finIrr a := inferInstance
  idem τ := τ.1
  idem_idem τ := (decS_spec g _).1.1 _ τ.2
  idem_central τ z := (decS_spec g _).1.2.1 _ τ.2 z
  idem_ne τ := (decS_spec g _).1.2.2.1 _ τ.2
  idem_orth τ σ h := (decS_spec g _).1.2.2.2.1 _ τ.2 _ σ.2 (fun e => h (Subtype.ext e))
  idem_sum a := by
    rw [Finset.sum_coe_sort (decS g a) (fun x => x)]; exact (decS_spec g a).1.2.2.2.2
  idem_prim τ x hx hc hxt := (decS_spec g _).2 _ τ.2 x hx hc hxt
  lab τ := labF g r e _ τ.1
  lab_spec τ := labF_spec g r e _ τ.1
  Rep a := Set ↥(decS g a)
  ofIrr τ := {τ}
  cons R τ := τ ∈ R
  cons_ofIrr _ _ := Set.mem_singleton_iff
  hc _ _ := ∅
end Lz
end GlobalTheory.LzExist


