-- Prove2me | Definitions.hex_81.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQA
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:08:28.954726+00:00
-- url     : https://prove2.me/theorems/818d3188-6b3c-4a17-87de-cc6e30be295a
-- title:
--   Omega PQA
-- statement:
--   Definitions and structural lemmas for Omega PQA, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQA.lean

import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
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
noncomputable section
open Finset Matrix MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
section gen
variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]
end gen
variable {n : ℕ}
abbrev Qp (ε : Fin n → Bool) : Type := KPair ε ⊕ PCoord ε
def idxFun (ε : Fin n → Bool) : Fin n ⊕ (Qp ε ⊕ Qp ε) → Fin n × Fin n
  | Sum.inl a => (a, a)
  | Sum.inr (Sum.inl (Sum.inl k)) => k.1
  | Sum.inr (Sum.inl (Sum.inr p)) => p.1
  | Sum.inr (Sum.inr (Sum.inl k)) => k.1.swap
  | Sum.inr (Sum.inr (Sum.inr p)) => p.1.swap
theorem card_qp_eq_mul_pred_div_two (ε : Fin n → Bool) : Fintype.card (Qp ε) = n * (n - 1) / 2 := by
  rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
  simp only [ne_eq]
  rw [← Finset.filter_filter, ← Finset.filter_filter]
  have key : ∀ x : Fin n × Fin n,
      ((if ε x.1 = ε x.2 then 1 else 0) + (if ¬ε x.1 = ε x.2 then 1 else 0) : ℕ) = 1 := by
    intro x
    split_ifs <;> simp_all
  simp only [Finset.card_filter (fun x : Fin n × Fin n => ε x.1 = ε x.2),
    Finset.card_filter (fun x : Fin n × Fin n => ¬ε x.1 = ε x.2), ← Finset.sum_add_distrib, key,
    Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have h1 : ∀ a : Fin n, (∑ b : Fin n, if b < a then 1 else 0) = (a : ℕ) := by
    intro a
    rw [← Finset.card_filter]
    have : (Finset.univ.filter fun b : Fin n => b < a) = Finset.Iio a := by
      ext b
      simp
    rw [this, Fin.card_Iio]
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id]
theorem idxFun_bij (ε : Fin n → Bool) : Function.Bijective (idxFun ε) := by
  have hsurj : Function.Surjective (idxFun ε) := by
    rintro ⟨a, b⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · by_cases he : ε b = ε a
      · exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨(b, a), hab, he⟩)), rfl⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨(b, a), hab, he⟩)), rfl⟩
    · exact ⟨Sum.inl a, rfl⟩
    · by_cases he : ε a = ε b
      · exact ⟨Sum.inr (Sum.inl (Sum.inl ⟨(a, b), hab, he⟩)), rfl⟩
      · exact ⟨Sum.inr (Sum.inl (Sum.inr ⟨(a, b), hab, he⟩)), rfl⟩
  have hcard : Fintype.card (Fin n ⊕ (Qp ε ⊕ Qp ε)) = Fintype.card (Fin n × Fin n) := by
    rw [Fintype.card_sum, Fintype.card_sum, card_qp_eq_mul_pred_div_two, Fintype.card_prod, Fintype.card_fin]
    have h2 : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with h | h
      · exact Dvd.dvd.mul_right (even_iff_two_dvd.mp h) _
      · rcases n with _ | m
        · simp
        · apply Dvd.dvd.mul_left
          simpa [Nat.odd_add_one, even_iff_two_dvd] using h
    obtain ⟨k, hk⟩ := h2
    rw [hk, Nat.mul_div_cancel_left _ (by norm_num)]
    rcases n with _ | m
    · omega
    · simp only [Nat.add_sub_cancel] at hk
      nlinarith
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩
def idx (ε : Fin n → Bool) : Fin n ⊕ (Qp ε ⊕ Qp ε) ≃ Fin n × Fin n :=
  Equiv.ofBijective _ (idxFun_bij ε)
abbrev XC (ε : Fin n → Bool) : Type := (Fin n → ℂ) × (Qp ε → Fin 2 → ℂ)
def Fmap (ε : Fin n → Bool) (st : GCo ε × GCo ε) : XC ε :=
  (fun a => (st.1.1.1 a : ℂ) + (st.2.1.1 a : ℂ) * Complex.I,
   fun q => Sum.elim (fun k => ![st.1.1.2 k, st.2.1.2 k]) (fun p => ![st.1.2 p, st.2.2 p]) q)
def H0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 1, -Complex.I]
def Gl (ε : Fin n → Bool) : XC ε →ₗ[ℝ] XC ε :=
  LinearMap.prodMap (LinearMap.pi fun a => (Algebra.lmul ℝ ℂ Complex.I).comp (LinearMap.proj a))
    (LinearMap.pi fun q => ((Matrix.toLin' H0).restrictScalars ℝ).comp (LinearMap.proj q))
def sgc {ε : Fin n → Bool} : Qp ε → ℂ → ℂ
  | Sum.inl _ => fun z => -(starRingEnd ℂ z)
  | Sum.inr _ => fun z => starRingEnd ℂ z
def Avals (ε : Fin n → Bool) (x : XC ε) : Fin n ⊕ (Qp ε ⊕ Qp ε) → ℂ :=
  Sum.elim x.1 (Sum.elim (fun q => x.2 q 0) (fun q => sgc q (x.2 q 1)))
def Amap (ε : Fin n → Bool) (x : XC ε) : Fin n × Fin n → ℂ :=
  MeasurableEquiv.piCongrLeft (fun _ => ℂ) (idx ε) (Avals ε x)
def pairMap (ε : Fin n → Bool) (st : GCo ε × GCo ε) : Fin n × Fin n → ℂ :=
  fun ab => gMat st.1 ab.1 ab.2 + Complex.I * gMat st.2 ab.1 ab.2
end ReciprocityTheory.ChartRestriction.DS.OmegaPQAux


