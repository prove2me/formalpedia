-- Prove2me | Definitions.hex_84.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_TraceMulEqZero
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_TraceMulEqZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:53:18.013861+00:00
-- url     : https://prove2.me/theorems/841975c7-2a26-50da-97c6-a151a04be943
-- title:
--   Trace Mul Eq Zero
-- statement:
--   Definitions and structural lemmas for Trace Mul Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/ModulusInduction/TraceMulEqZero.lean

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker
namespace PositivityTheory.RgUd.T.Nil.Orb.BStep
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
theorem qZ_add (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (x y : Matrix (Fin n) (Fin n) k) :
    qZ Z (x + y) = qZ Z x + qZ Z y := by
  funext i; simp [qZ, mul_add, trace_add]
theorem qZ_sub (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (x y : Matrix (Fin n) (Fin n) k) :
    qZ Z (x - y) = qZ Z x - qZ Z y := by
  funext i; simp [qZ, mul_sub, trace_sub]
theorem qZ_smul (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (r : k) (x : Matrix (Fin n) (Fin n) k) :
    qZ Z (r • x) = r • qZ Z x := by
  funext i
  simp only [qZ, Pi.smul_apply, Matrix.mul_smul, trace_smul]
theorem piZ_mem (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (x : Matrix (Fin n) (Fin n) k) : piZ Z x ∈ Z := by
  unfold piZ
  split
  · rename_i h; exact h.choose_spec.1
  · exact Z.zero_mem
theorem reg_in (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z) {c : Matrix (Fin n) (Fin n) k}
    (hc : c ∈ Z) : ∃ g ∈ Z, c * g * c = c := by
  obtain ⟨hcomm, hred⟩ := hZ
  haveI := hred
  have hint : IsIntegral k c := Algebra.IsIntegral.isIntegral c
  have hp0 : minpoly k c ≠ 0 := minpoly.ne_zero hint
  obtain ⟨q, hpq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly k c) hp0 0
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h0
    apply hnd
    rw [map_zero, sub_zero, Polynomial.X_dvd_iff]
    exact h0
  have haZ : Polynomial.aeval c q.divX ∈ Z :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hc) (Polynomial.aeval_mem_adjoin_singleton k c)
  have hev : q.coeff 0 • c ^ Polynomial.rootMultiplicity 0 (minpoly k c)
      + c ^ Polynomial.rootMultiplicity 0 (minpoly k c) * c * Polynomial.aeval c q.divX = 0 := by
    have h1 := minpoly.aeval k c
    rw [hpq, ← Polynomial.X_mul_divX_add q] at h1
    simp only [map_mul, map_pow, map_sub, map_add, Polynomial.aeval_X, Polynomial.aeval_C, map_zero,
      sub_zero] at h1
    rw [mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, ← mul_assoc] at h1
    rw [add_comm]
    exact h1
  generalize Polynomial.rootMultiplicity 0 (minpoly k c) = m at hev
  generalize Polynomial.aeval c q.divX = a at hev haZ
  generalize q.coeff 0 = s at hev hq0
  have h2 : c ^ m * c * a = -(s • c ^ m) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hev
  have hgZ : (-(s⁻¹) • a) ∈ Z := Z.smul_mem haZ _
  have hmu : c ^ m * (1 - c * (-(s⁻¹) • a)) = 0 := by
    rw [mul_sub, mul_one, Matrix.mul_smul, Matrix.mul_smul, ← mul_assoc, h2, smul_neg, neg_smul,
      neg_neg, smul_smul, inv_mul_cancel₀ hq0, one_smul, sub_self]
  generalize -(s⁻¹) • a = g at hgZ hmu
  have hcg : Commute c g := hcomm c hc g hgZ
  have hcomm' : Commute c (1 - c * g) := (Commute.one_right c).sub_right ((Commute.refl c).mul_right hcg)
  have hpow : (c * (1 - c * g)) ^ (m + 1) = 0 := by
    rw [hcomm'.mul_pow, pow_succ', pow_succ', mul_assoc, ← mul_assoc (c ^ m), hmu, zero_mul, mul_zero]
  have hdZ : c * (1 - c * g) ∈ Z := Z.mul_mem hc (Z.sub_mem Z.one_mem (Z.mul_mem hc hgZ))
  have hnil : IsNilpotent (⟨c * (1 - c * g), hdZ⟩ : Z) :=
    ⟨m + 1, Subtype.ext (by simpa using hpow)⟩
  have hd0 : c * (1 - c * g) = 0 := congrArg Subtype.val hnil.eq_zero
  refine ⟨g, hgZ, ?_⟩
  rw [mul_sub, mul_one, sub_eq_zero] at hd0
  have hcg' : c * g = g * c := hcg
  rw [mul_assoc, ← hcg']
  exact hd0.symm
theorem idem_zero [CharZero k] (e : Matrix (Fin n) (Fin n) k) (he : e * e = e) (ht : trace e = 0) : e = 0 := by
  have hf : IsIdempotentElem (Matrix.toLin' e) := by
    show Matrix.toLin' e * Matrix.toLin' e = Matrix.toLin' e
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, he]
  have ht' : LinearMap.trace k _ (Matrix.toLin' e) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin n)), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
    exact ht
  have h0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hf ht'
  exact (LinearEquiv.map_eq_zero_iff _).1 h0
theorem trace_mul_eq_zero (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) {c : Matrix (Fin n) (Fin n) k}
    (hq : qZ Z c = 0) {b : Matrix (Fin n) (Fin n) k} (hb : b ∈ Z) : trace (b * c) = 0 := by
  have hsum := (Module.finBasis k Z).sum_repr ⟨b, hb⟩
  have hb' : b = ∑ i, ((Module.finBasis k Z).repr ⟨b, hb⟩ i) •
      (((Module.finBasis k Z) i : Z) : Matrix (Fin n) (Fin n) k) := by
    have h1 := congrArg Subtype.val hsum
    push_cast at h1
    exact h1.symm
  rw [hb', Finset.sum_mul, trace_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [Matrix.smul_mul, trace_smul]
  have h2 := congrFun hq i
  simp only [qZ, Pi.zero_apply] at h2
  rw [h2, smul_zero]
theorem qZ_inj [CharZero k] (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z)
    {c : Matrix (Fin n) (Fin n) k} (hc : c ∈ Z) (hq : qZ Z c = 0) : c = 0 := by
  obtain ⟨g, hg, hcgc⟩ := reg_in Z hZ hc
  have hgc : g * c = c * g := hZ.1 g hg c hc
  have hidem : (c * g) * (c * g) = c * g := by
    rw [← mul_assoc, hcgc]
  have htr : trace (c * g) = 0 := by
    rw [trace_mul_comm]
    exact trace_mul_eq_zero Z hq hg
  have he0 := idem_zero (c * g) hidem htr
  rw [← hcgc, he0, zero_mul]
theorem exists_qZ [CharZero k] (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z)
    (x : Matrix (Fin n) (Fin n) k) : ∃ c ∈ Z, qZ Z c = qZ Z x := by
  let φ : Z →ₗ[k] (Fin (Module.finrank k Z) → k) :=
    { toFun := fun c => qZ Z c.1
      map_add' := fun a b => qZ_add Z a.1 b.1
      map_smul' := fun r a => qZ_smul Z r a.1 }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact Subtype.ext (qZ_inj Z hZ a.2 ha)
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
  obtain ⟨a, ha⟩ := hsurj (qZ Z x)
  exact ⟨a.1, a.2, ha⟩
theorem piZ_spec [CharZero k] (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z)
    (x : Matrix (Fin n) (Fin n) k) : qZ Z (piZ Z x) = qZ Z x := by
  unfold piZ
  rw [dif_pos (exists_qZ Z hZ x)]
  exact (exists_qZ Z hZ x).choose_spec.2
theorem piZ_eq [CharZero k] (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z)
    {x c : Matrix (Fin n) (Fin n) k} (hc : c ∈ Z) (h : qZ Z c = qZ Z x) : piZ Z x = c := by
  have := qZ_inj Z hZ (Z.sub_mem (piZ_mem Z x) hc) (by rw [qZ_sub, piZ_spec Z hZ, h, sub_self])
  exact sub_eq_zero.mp this
def piL [CharZero k] (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z) :
    Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun := piZ Z
  map_add' x y := by
    refine piZ_eq Z hZ (Z.add_mem (piZ_mem Z x) (piZ_mem Z y)) ?_
    rw [qZ_add, qZ_add, piZ_spec Z hZ, piZ_spec Z hZ]
  map_smul' r x := by
    refine piZ_eq Z hZ (Z.smul_mem (piZ_mem Z x) r) ?_
    rw [qZ_smul, qZ_smul, piZ_spec Z hZ]; rfl
end PositivityTheory.RgUd.T.Nil.Orb.BStep


