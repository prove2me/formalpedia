-- Prove2me | Definitions.hex_06.hex_6a.Def_Formalism_LocalToGlobal_Columns_TwQLevU
-- name    : Formalism_LocalToGlobal_Columns_TwQLevU
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T06:35:43.693487+00:00
-- url     : https://prove2.me/theorems/066a8df3-9df6-53c3-bbf0-35e85f781204
-- title:
--   Tw QLev U
-- statement:
--   Definitions and structural lemmas for Tw QLev U, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLevU.lean

import Definitions.hex_44.hex_92.Def_Formalism_LocalToGlobal_Columns_TwQGrp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_1a.hex_d0.Thm_Formalism_L2_Col_qbK_conj
import Theorems.hex_75.hex_ab.Thm_Formalism_L2_Col_qsp_le_of_val
import Theorems.hex_9f.hex_42.Thm_Formalism_L2_Col_qsp_mod
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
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
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Col
open Formalism.UG
section Lev
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K]
  {v : HeightOneSpectrum (𝓞 F)} (P : HeightOneSpectrum (𝓞 E)) {n : ℕ} (φ : E →+* v.adicCompletion F)
  (hint : ∀ r : 𝓞 E, Valued.v (φ (algebraMap (𝓞 E) E r)) ≤ 1)
  (hPv : ∀ r : 𝓞 E, Valued.v (φ (algebraMap (𝓞 E) E r)) < 1 ↔ r ∈ P.asIdeal)
local notation "Kv" => v.adicCompletion F
def qbIota : ↥(GLint E n P) →* GL (Fin n) Kv :=
  (bc φ).comp ((toGLm E n).toMonoidHom.comp (GLint E n P).subtype)
theorem qbIota_apply (g : ↥(GLint E n P)) (i j : Fin n) :
    ((qbIota P φ g : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv) i j = φ (((toGLm E n g.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) i j) := rfl
theorem qsp_mem_locP {L : Submodule (𝓞 E) (Sp E n)} {x : Sp E n} :
    x ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal L ↔ ∃ s ∈ P.asIdeal.primeCompl, s • x ∈ L := Iff.rfl
theorem qsp_toGLm_apply (g : Sp E n ≃ₗ[E] Sp E n) (i j : Fin n) :
    ((toGLm E n g : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) i j = g (Pi.single j 1) i := by
  show LinearMap.toMatrix' (g : Sp E n →ₗ[E] Sp E n) i j = _
  exact LinearMap.toMatrix'_apply _ _ _
theorem qsp_entry_int (g : ↥(GLint E n P)) (i j : Fin n) :
    P.valuation E (((toGLm E n g.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) i j) ≤ 1 := by
  rw [qsp_toGLm_apply]
  have h1 : (Pi.single j 1 : Sp E n) ∈ stdAt E n P := by
    refine (qsp_mem_locP P).2 ⟨1, fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
    rw [one_smul]
    intro l _
    rw [Pi.single_apply]
    show (if l = j then (1 : E) else 0) ∈ (1 : Submodule (𝓞 E) E)
    by_cases h : l = j
    · rw [if_pos h]; exact Submodule.one_le.1 le_rfl
    · rw [if_neg h]; exact zero_mem _
  have h2 : g.1 (Pi.single j 1) ∈ stdAt E n P := (g.2 _).2 h1
  obtain ⟨s, hs, hsx⟩ := (qsp_mem_locP P).1 h2
  obtain ⟨a, ha⟩ := Submodule.mem_one.1 (hsx i trivial)
  have e : g.1 (Pi.single j 1) i * algebraMap (𝓞 E) E s = algebraMap (𝓞 E) E a := by
    rw [ha]
    show _ = (s • g.1 (Pi.single j 1)) i
    rw [Pi.smul_apply, Algebra.smul_def, mul_comm]
  have h3 := congrArg (P.valuation E) e
  rw [map_mul, (P.valuation_eq_one_iff_notMem (K := E)).2 hs, mul_one] at h3
  rw [h3]; exact P.valuation_le_one a
include hint hPv in
theorem qbIota_int (g : ↥(GLint E n P)) : qbInt ((qbIota P φ g : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv) := fun i j => by
  rw [qbIota_apply]
  exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (qsp_le_of_val P φ hint hPv _ (qsp_entry_int P g i j))
include hint hPv in
theorem qbIota_int_inv (g : ↥(GLint E n P)) :
    qbInt (((qbIota P φ g)⁻¹ : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv) := by
  rw [← map_inv]; exact qbIota_int P φ hint hPv g⁻¹
variable (Θ : LevI E K n P) (cm : v.adicCompletion F)
theorem qbU_mul_wit (hI : ∀ g : ↥(GLint E n P), qbInt ((qbIota P φ g : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv))
    (hI' : ∀ g : ↥(GLint E n P), qbInt (((qbIota P φ g)⁻¹ : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv))
    {a b : GL (Fin n) Kv} {g1 g2 : ↥(GLint E n P)} (ka : (qbIota P φ g1)⁻¹ * a ∈ qbK cm)
    (kb : (qbIota P φ g2)⁻¹ * b ∈ qbK cm) : (qbIota P φ (g1 * g2))⁻¹ * (a * b) ∈ qbK cm := by
  have h := (qbK cm).mul_mem (qbK_conj ka (hI g2) (hI' g2)) kb
  simp only [map_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left] at h ⊢
  exact h
theorem qbU_inv_wit (hI : ∀ g : ↥(GLint E n P), qbInt ((qbIota P φ g : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv))
    (hI' : ∀ g : ↥(GLint E n P), qbInt (((qbIota P φ g)⁻¹ : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv))
    {a : GL (Fin n) Kv} {g : ↥(GLint E n P)} (ka : (qbIota P φ g)⁻¹ * a ∈ qbK cm) :
    (qbIota P φ g⁻¹)⁻¹ * a⁻¹ ∈ qbK cm := by
  have h := qbK_conj ((qbK cm).inv_mem ka) (hI' g) (by rw [inv_inv]; exact hI g)
  simp only [map_inv, inv_inv, mul_inv_rev, mul_assoc, mul_inv_cancel, mul_one] at h ⊢
  exact h
include hint hPv in

def qbU : Subgroup (GL (Fin n) Kv) where
  carrier := {k | qbInt (k : Matrix (Fin n) (Fin n) Kv) ∧ qbInt ((k⁻¹ : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv) ∧
    ∃ g : ↥(GLint E n P), g ∈ Θ.H ∧ (qbIota P φ g)⁻¹ * k ∈ qbK cm}
  mul_mem' := by
    rintro a b ⟨ha1, ha2, g1, hg1, ka⟩ ⟨hb1, hb2, g2, hg2, kb⟩
    refine ⟨?_, ?_, g1 * g2, Θ.H.mul_mem hg1 hg2, ?_⟩
    · rw [Units.val_mul]; exact qbInt_mul ha1 hb1
    · rw [mul_inv_rev, Units.val_mul]; exact qbInt_mul hb2 ha2
    · exact qbU_mul_wit P φ cm (qbIota_int P φ hint hPv) (qbIota_int_inv P φ hint hPv) ka kb
  one_mem' := ⟨by rw [Units.val_one]; exact qbInt_one, by rw [inv_one, Units.val_one]; exact qbInt_one,
    1, Θ.H.one_mem, by simpa using (qbK cm).one_mem⟩
  inv_mem' := by
    rintro a ⟨ha1, ha2, g, hg, ka⟩
    exact ⟨ha2, by rw [inv_inv]; exact ha1, g⁻¹, Θ.H.inv_mem hg, qbU_inv_wit P φ cm (qbIota_int P φ hint hPv) (qbIota_int_inv P φ hint hPv) ka⟩
variable {N : ℕ} (d : E) (hd : d ≠ 0) (hdN : P.valuation E d ≤ WithZero.exp (-(N : ℤ)))
include hint hPv hd hdN in

theorem qbK_princ {g : ↥(GLint E n P)} (hg : qbIota P φ g ∈ qbK (φ d)) : lqPrinc P N (g : Sp E n ≃ₗ[E] Sp E n) := by
  intro i j
  obtain ⟨z, hz, e⟩ := hg.2.2 i j
  have e1 : (((qbIota P φ g : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv) - 1) i j =
      φ ((((toGLm E n g.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) - 1) i j) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, qbIota_apply, map_sub, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [e1] at e
  have h := qsp_mod P φ hint hPv _ d hd z ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 hz) e
  exact le_trans h hdN
variable (hΘ : ∀ g : ↥(GLint E n P), lqPrinc P N (g : Sp E n ≃ₗ[E] Sp E n) → ∃ h : g ∈ Θ.H, Θ.lam ⟨g, h⟩ = 1)
include hint hPv hd hdN hΘ in

theorem qbChr_wd {k : GL (Fin n) Kv} {g0 g1 : ↥(GLint E n P)} (h0 : g0 ∈ Θ.H) (h1 : g1 ∈ Θ.H)
    (k0 : (qbIota P φ g0)⁻¹ * k ∈ qbK (φ d)) (k1 : (qbIota P φ g1)⁻¹ * k ∈ qbK (φ d)) : Θ.lam ⟨g0, h0⟩ = Θ.lam ⟨g1, h1⟩ := by
  have hk : qbIota P φ (g0⁻¹ * g1) ∈ qbK (φ d) := by
    have e : qbIota P φ (g0⁻¹ * g1) = ((qbIota P φ g0)⁻¹ * k) * ((qbIota P φ g1)⁻¹ * k)⁻¹ := by
      rw [map_mul, map_inv]; try group
    rw [e]; exact (qbK (φ d)).mul_mem k0 ((qbK (φ d)).inv_mem k1)
  obtain ⟨h2, h3⟩ := hΘ _ (qbK_princ P φ hint hPv d hd hdN hk)
  have e2 : (⟨g1, h1⟩ : Θ.H) = ⟨g0, h0⟩ * ⟨g0⁻¹ * g1, h2⟩ := Subtype.ext (by simp)
  rw [e2, map_mul, h3, mul_one]
def qbWit (k : qbU P φ hint hPv Θ (φ d)) : Θ.H :=
  ⟨Classical.choose k.2.2.2, (Classical.choose_spec k.2.2.2).1⟩
theorem qbWit_spec (k : qbU P φ hint hPv Θ (φ d)) : (qbIota P φ (qbWit P φ hint hPv Θ d k).1)⁻¹ * k.1 ∈ qbK (φ d) :=
  (Classical.choose_spec k.2.2.2).2
def qbChr : qbU P φ hint hPv Θ (φ d) →* Kˣ where
  toFun k := Θ.lam (qbWit P φ hint hPv Θ d k)
  map_one' := by
    have := qbChr_wd P φ hint hPv Θ d hd hdN hΘ (qbWit P φ hint hPv Θ d 1).2 Θ.H.one_mem (qbWit_spec P φ hint hPv Θ d 1)
      (by simpa using (qbK (φ d)).one_mem)
    rw [show (⟨(qbWit P φ hint hPv Θ d 1).1, (qbWit P φ hint hPv Θ d 1).2⟩ : Θ.H) = qbWit P φ hint hPv Θ d 1 from rfl] at this
    rw [this]; exact map_one _
  map_mul' a b := by
    have hw := qbU_mul_wit P φ (φ d) (qbIota_int P φ hint hPv) (qbIota_int_inv P φ hint hPv) (qbWit_spec P φ hint hPv Θ d a) (qbWit_spec P φ hint hPv Θ d b)
    have := qbChr_wd P φ hint hPv Θ d hd hdN hΘ (qbWit P φ hint hPv Θ d (a * b)).2
      (Θ.H.mul_mem (qbWit P φ hint hPv Θ d a).2 (qbWit P φ hint hPv Θ d b).2) (qbWit_spec P φ hint hPv Θ d (a * b)) hw
    rw [show (⟨(qbWit P φ hint hPv Θ d (a * b)).1, (qbWit P φ hint hPv Θ d (a * b)).2⟩ : Θ.H) = qbWit P φ hint hPv Θ d (a * b) from rfl]
      at this
    rw [this, ← map_mul]
    rfl
end Lev
end Formalism.L2.Col


