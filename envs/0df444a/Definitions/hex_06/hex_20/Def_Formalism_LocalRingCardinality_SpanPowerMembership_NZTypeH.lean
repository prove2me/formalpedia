-- Prove2me | Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T07:56:55.129271+00:00
-- url     : https://prove2.me/theorems/06206391-dceb-5dfb-bf3f-0316524de472
-- title:
--   NZType H
-- statement:
--   Definitions and structural lemmas for NZType H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeH.lean

import Definitions.hex_d6.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeF
import Definitions.hex_f8.hex_c8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeG
import Theorems.hex_90.hex_27.Thm_Formalism_CyclotomicNorms_Sqf_monicOf_coeffs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_74.hex_15.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eT_ne_zero_174532c19e77
import Theorems.hex_9c.hex_c0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_esZ_central_fa8fc98da778
import Theorems.hex_b5.hex_bd.Thm_P2M_Formalism_BasicNotions_Examples__NZ_esZ_idem_8f1d0085a0ef
import Theorems.hex_f6.hex_7b.Thm_P2M_Formalism_BasicNotions_Examples__NZ_esZ_orth_08f376ba39d3
import Theorems.hex_60.hex_7d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_esZ_sum_c28b4fa1c3ea
import Theorems.hex_60.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__NZ_exists_char_2fc1fe4faba6
import Theorems.hex_70.hex_b1.Thm_P2M_Formalism_BasicNotions_Examples__NZ_one_sub_eT_ne_zero_d011cad6a312
import Theorems.hex_73.hex_e3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_seriesIdempotent_idem_ee159254e771
import Theorems.hex_63.hex_51.Thm_P2M_Formalism_BasicNotions_Examples__NZ_seriesIdempotent_ne_zero_b44f74db602e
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
import Theorems.hex_fe.hex_f0.Thm_P2M_Formalism_BasicNotions_Examples__teichIota_inj_2f136bef1054
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8


set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
structure Lbl where
  fA : ∀ k, (ZMod (H.g k))[X]
  fB : ∀ k, (ZMod (H.g k))[X]
  ne : ∀ k, fA k ≠ fB k
  okA : ∀ k, (fA k).Monic ∧ (fA k).natDegree = R.r ∧ (fA k).coeff 0 ≠ 0
  okB : ∀ k, (fB k).Monic ∧ (fB k).natDegree = R.r ∧ (fB k).coeff 0 ≠ 0
  good : ∀ k (PP J : Type) (t : PP → Bool), (∃ v, t v = true) → (∃ v, t v = false) →
    Formalism.CyclotomicNorms.IsGood R.r (H.g k) (fun v => if t v then fA k else fB k) (fun (_ : PP) (_ : J) => (1 : (ZMod (H.g k))ˣ))
variable {H} (Lb : Lbl H)
def tupL (k : Fin 2) (v : Fin R.f) : (ZMod (H.g k))[X] := if decide (v.1 ≠ 0) then Lb.fA k else Lb.fB k
theorem two_le_f (R : Ranks) : 2 ≤ R.f := by
  have : 0 < R.n := by unfold Ranks.n; positivity
  unfold Ranks.f; omega
theorem tupL_good (J : Type) (k : Fin 2) :
    Formalism.CyclotomicNorms.IsGood R.r (H.g k) (tupL Lb k) (fun (_ : Fin R.f) (_ : J) => (1 : (ZMod (H.g k))ˣ)) :=
  Lb.good k (Fin R.f) J (fun v => decide (v.1 ≠ 0)) ⟨⟨1, two_le_f R⟩, by simp⟩
    ⟨⟨0, by have := two_le_f R; omega⟩, by simp⟩
def labL {FT : Type} (k : Fin 2) (_ : FT) (v : Fin R.f) : (ZMod (H.g k))[X] := tupL Lb k v
theorem labL_monic {FT : Type} (k : Fin 2) (σ : FT) (v : Fin R.f) :
    (labL Lb k σ v).Monic ∧ (labL Lb k σ v).natDegree = R.r := by
  unfold labL tupL
  split_ifs
  · exact ⟨(Lb.okA k).1, (Lb.okA k).2.1⟩
  · exact ⟨(Lb.okB k).1, (Lb.okB k).2.1⟩
variable (H) in

def zL (k : Fin 2) : GL (Fin R.r) (ZMod (H.g k)) := -1
variable (H) in
theorem zL_ne_one (ht : THyp H) (k : Fin 2) : zL H k ≠ 1 := by
  intro h
  have hr : 0 < R.r := Nat.pos_of_ne_zero (r_ne_zero R)
  have h1 := congrArg (fun u : GL (Fin R.r) (ZMod (H.g k)) => (u : Matrix (Fin R.r) (Fin R.r) (ZMod (H.g k))) ⟨0, hr⟩ ⟨0, hr⟩) h
  simp only [zL, Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq] at h1
  have h2 : (2 : ZMod (H.g k)) = 0 := by linear_combination -h1
  have h3 : ((2 : ℕ) : ZMod (H.g k)) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at h3
  exact (ht.jac k).1 ((Nat.prime_dvd_prime_iff_eq (H.g_prime k) Nat.prime_two).mp h3)
def esL (K : Type) [Field K] (k : Fin 2) : (ZMod (H.g k))[X] → MonoidAlgebra K (GL (Fin R.r) (ZMod (H.g k))) :=
  esZ K (GL (Fin R.r) (ZMod (H.g k))) (Lb.fA k) (Lb.fB k)
variable (H) (what₂ : Rows.Data R) (h : NHyp H what₂)
abbrev ndG : NData R H what₂ := ndL H what₂ h (labL Lb) (labL_monic Lb)
theorem goodT_tupL : GoodT (ndG H Lb what₂ h) (tupL Lb) := fun k =>
  ⟨tupL_good Lb _ k, by
    have e : (fun (v : Fin R.f) (j : Fin R.m) => ((1 : (ZMod (H.g k))ˣ))⁻¹) = fun _ _ => 1 := by
      funext _ _; exact inv_one
    show Formalism.CyclotomicNorms.IsGood R.r (H.g k) (tupL Lb k) (fun (v : Fin R.f) (j : Fin R.m) => ((1 : (ZMod (H.g k))ˣ))⁻¹)
    rw [e]; exact tupL_good Lb _ k⟩
section Field
variable (K : Type) [Field K] [CharZero K]
def e0L : MonoidAlgebra K (G0g (ndG H Lb what₂ h)) := e0F (ndG H Lb what₂ h) (esL Lb K)
theorem labelIdempotent_idem : e0L H Lb what₂ h K * e0L H Lb what₂ h K = e0L H Lb what₂ h K :=
  seriesIdempotent_idem _ _ (fun k f => esZ_idem f) (fun k f f' hf => esZ_orth f f' hf)
theorem labelIdempotent_central (a) : e0L H Lb what₂ h K * a = a * e0L H Lb what₂ h K :=
  seriesIdempotent_central _ _ (fun k f a => esZ_central f a) a
theorem labelIdempotent_ne_zero (ht : THyp H) : e0L H Lb what₂ h K ≠ 0 :=
  seriesIdempotent_ne_zero _ _ (fun k f => esZ_idem f) (fun k f f' hf => esZ_orth f f' hf)
    (tupL Lb) (goodT_tupL H Lb what₂ h) (fun k v => by
      unfold esL esZ tupL
      by_cases hv : decide (v.1 ≠ 0) = true
      · rw [if_pos hv, if_pos rfl]; exact one_sub_eT_ne_zero (zL H k) (zL_ne_one H ht k)
      · rw [if_neg hv, if_neg (Lb.ne k).symm, if_pos rfl]; exact eT_ne_zero)
def qcL (g : G0g (ndG H Lb what₂ h)) : ℚ := (e0L H Lb what₂ h ℚ).coeff g
end Field
theorem labelIdempotent_mem_center : e0L H Lb what₂ h ℂ ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g (ndG H Lb what₂ h))) :=
  Subalgebra.mem_center_iff.mpr fun b => (labelIdempotent_central H Lb what₂ h ℂ b).symm
def omL (ht : THyp H) : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g (ndG H Lb what₂ h))) →ₐ[ℂ] ℂ :=
  (exists_char _ (labelIdempotent_mem_center H Lb what₂ h) (labelIdempotent_idem H Lb what₂ h ℂ) (labelIdempotent_ne_zero H Lb what₂ h ℂ ht)).choose
set_option synthInstance.maxHeartbeats 400000 in

def ntypesL (ht : THyp H) (htm : TameHyp H) : NTypes (nautL H what₂ h (labL Lb) (labL_monic Lb)) where
  Mray := H.E
  Mray_gal := IsGalois.tower_top_of_isGalois ℚ H.K H.E
  Mray_ab := galK_comm H
  Mray_unr := discr_prime H
  g_Mray := h.hg
  g_cond := ht.cond
  BB_disj := ht.bb
  bc := fun _ => {(R.r, 1)}
  bc_pos := fun _ p hp => by
    rw [Multiset.mem_singleton.mp hp]; exact ⟨Nat.pos_of_ne_zero (r_ne_zero R), one_pos⟩
  bc_sum := fun _ => by simp
  rbar := fun _ _ => 1
  rbar_open := fun _ _ => by simp
  tg := fun k v => (htm k _ ((nautL H what₂ h (labL Lb) (labL_monic Lb)).plGw_over k v)).choose
  tg_mem := fun k v => (htm k _ ((nautL H what₂ h (labL Lb) (labL_monic Lb)).plGw_over k v)).choose_spec.1
  tg_gen := fun k v => (htm k _ ((nautL H what₂ h (labL Lb) (labL_monic Lb)).plGw_over k v)).choose_spec
  inertiaCharpoly_type := fun k v L hL => by
    have : Fact (H.g k).Prime := ⟨H.g_prime k⟩
    have h0 : Multiset.card (L : Multiset ℂˣ) = 0 := hL.symm.trans natDegree_one
    show (X - 1 : ℂ[X]) ^ Multiset.card (L : Multiset ℂˣ) =
      ((Formalism.CyclotomicNorms.rootsBar (1 : (ZMod (H.g k))[X])).map fun x => X - C (@teichToC (H.g k) ⟨H.g_prime k⟩ x)).prod
    rw [h0]
    simp [Formalism.CyclotomicNorms.rootsBar]
  chiT_tg := fun i => i.elim
  heckeLoc_gamma_places := fun i => i.elim
  iota := fun k _ w => @teichIota (H.g k) (what₂.places.resChar w) ⟨H.g_prime k⟩ ⟨what₂.places.resChar_prime w⟩
  iota_inj := fun k _ w => @teichIota_inj (H.g k) (what₂.places.resChar w) ⟨H.g_prime k⟩
    ⟨what₂.places.resChar_prime w⟩
  teichC := fun k => @teichToC (H.g k) ⟨H.g_prime k⟩
  teichC_inj := fun k _ _ _ _ e => @teichToC_injective (H.g k) ⟨H.g_prime k⟩ _ _ e
  eSer := esL Lb ℂ
  eSer_idem := fun k f => esZ_idem (K := ℂ) f
  eSer_central := fun k f a => esZ_central (K := ℂ) f a
  eSer_orth := fun k f f' hff => esZ_orth (K := ℂ) f f' hff
  eSer_zero := fun k f hf => by
    unfold esL esZ
    rw [if_neg (fun e : f = Lb.fA k => hf (e ▸ Lb.okA k)), if_neg (fun e : f = Lb.fB k => hf (e ▸ Lb.okB k))]
  eSer_sum := fun k => by
    have : NeZero (H.g k) := ⟨(H.g_prime k).ne_zero⟩
    have hfin : {f : (ZMod (H.g k))[X] | f.Monic ∧ f.natDegree = R.r ∧ f.coeff 0 ≠ 0}.Finite := by
      apply (Set.finite_range (fun a : Fin R.r → ZMod (H.g k) => Formalism.CyclotomicNorms.monicOf a)).subset
      rintro f ⟨hm, hd, -⟩
      exact ⟨fun i => f.coeff i, Formalism.CyclotomicNorms.Sqf.monicOf_coeffs f hm hd⟩
    exact ⟨hfin.toFinset, fun f => by simp, esZ_sum (K := ℂ) (Lb.ne k) _ (by simpa using Lb.okA k)
      (by simpa using Lb.okB k)⟩
  cenAmb := fun μ => (Algebra.ofId ℂ (Module.End ℂ (what₂.Amb μ))).comp (omL H Lb what₂ h ht)
  cenMt := fun μ j => (Algebra.ofId ℂ (Module.End ℂ (what₂.Mt μ j))).comp (omL H Lb what₂ h ht)
  Par := Empty
  labPar := fun _ σ => σ.elim
  labPar_monic := fun _ σ => σ.elim
  locPar := fun σ => σ.elim
  locPar_dim := fun σ => σ.elim
  labPar_def := fun _ σ => σ.elim
  MtPar := fun _ _ σ => σ.elim
  AmbPar := fun _ σ => σ.elim
end Formalism.BasicNotions.Examples₂.NZ


