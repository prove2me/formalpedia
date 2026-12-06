-- Prove2me | solution 1 for GlobalTheory.AdTh.SplitClass.reads_om_split
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:48:13.686485+00:00
-- url     : https://prove2.me/submissions/49084bed-9099-4f84-8bfb-4b5d259f2435

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_d5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CplxOfFrame
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
import Definitions.hex_92.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjAGphiEqSum
import Definitions.hex_6c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrame
import Definitions.hex_d3.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HxTranslateExponent
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumSplitPlaceReadsThetaClassically
import Theorems.hex_fe.hex_e9.Thm_Formalism_BasicNotions_Host_conj_sqrtMinusD
import Theorems.hex_29.hex_d8.Thm_GlobalTheory_AdTh_LatOf_isLatOf_tens
import Theorems.hex_80.hex_e5.Thm_GlobalTheory_AdTh_SplitClass_colsR_rowsC
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_AdTh_SplitClass_colsR_sub
import Theorems.hex_79.hex_19.Thm_GlobalTheory_AdTh_SplitClass_epsW_neg
import Theorems.hex_33.hex_d5.Thm_GlobalTheory_AdTh_SplitClass_exists_rat_sub_mem
import Theorems.hex_36.hex_7a.Thm_GlobalTheory_AdTh_SplitClass_exists_reps
import Theorems.hex_49.hex_7b.Thm_GlobalTheory_AdTh_SplitClass_finTens_sub
import Theorems.hex_4e.hex_94.Thm_GlobalTheory_AdTh_SplitClass_norm_epsW
import Theorems.hex_1e.hex_90.Thm_GlobalTheory_AdTh_SplitClass_om_eq_smul_sum
import Theorems.hex_62.hex_c0.Thm_GlobalTheory_AdTh_SplitClass_reads_smul
import Theorems.hex_66.hex_27.Thm_GlobalTheory_AdTh_SplitClass_reads_sum
import Theorems.hex_bc.hex_f9.Thm_GlobalTheory_AdTh_VacProj_mem_vset
import Theorems.hex_0d.hex_24.Thm_GlobalTheory_AdTh_VacProj_projA_gphi_eq_sum
import Theorems.hex_73.hex_3f.Thm_GlobalTheory_AdTh_reads_heisO_finOf
import Theorems.hex_59.hex_00.Thm_GlobalTheory_AdTh_reads_linear_injective
import Theorems.hex_0c.hex_db.Thm_GlobalTheory_FinTranslate_isTheta_sum_heisO_fin
import Theorems.hex_7b.hex_79.Thm_GlobalTheory_FrameCplx_cplx_of_frame
import Theorems.hex_52.hex_db.Thm_GlobalTheory_SW_TensLat_tens_selfDual_semichar_index
import Theorems.hex_73.hex_4e.Thm_GlobalTheory_SW_TensVac_Good_overlap
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_SW_TensVac_heisG_smul
import Theorems.hex_4e.hex_e5.Thm_GlobalTheory_SW_TensVac_ip_smul_left
import Theorems.hex_fa.hex_31.Thm_GlobalTheory_SplitIdem_star_eq_conj
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_f3.hex_4a.Thm_GlobalTheory_VacSign_isFinOf_iff
import Theorems.hex_8d.hex_97.Thm_GlobalTheory_VacSign_isLatVac_iff_epsW
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 800000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SplitClass
open GlobalTheory.SplitScalar
set_option maxHeartbeats 800000
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (χV χW : (AE D)ˣ →* Circle) (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)), IsPair ψ θ V W χV χW om → ∀ (r g : ℕ) (hr : W.rank = r) (X : Data D.host.E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r), IsMod W hr X → IsSympl X bas → ∀ (H : Geo.Tor.Host D.host.E), (H.rt : D.host.E) = D.host.sqrtMinusD → ∀ (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (ΛV₁ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (Λ' Λ₁ : Lt D.host.E V.rank) (L : Lt D.host.E r), IsSelfDualC V ΛV → IsSelfDualC V ΛV₁ → IsSelfDualC W ΛW → (∀ v : Fin V.rank → D.host.E, v ∈ Λ' ↔ (fun j => star (v j)) ∈ ΛV) → (∀ v : Fin V.rank → D.host.E, v ∈ Λ₁ ↔ (fun j => star (v j)) ∈ ΛV₁) → (∀ L₀ : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E), L₀ = Submodule.span (𝓞 D.host.E) {w | ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ v ∈ ΛW, w = a • v} → L = latR hr L₀) → ∀ (x : Frame X.Ψ r) (s : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ), IsONFr X x → IsInvOf W hr X x s → ∀ f, IsVacO ψ θ V W (fun _ => 1) s (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) f → ∀ φ : TF V.rank g, Reads θ V W hr X bas idx f φ x → ∀ (e : AE D) (h : GA D V) (y : (AE D)ˣ), IsSplitIdem D e → SuppAt e V h → IsDetAt e V h y → (∀ u : WO V W, u ∈ (latO V W (ΛV₁ : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True) ↔ ∃ u₀ ∈ (latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True), u = actO V W h 1 u₀) → Reads θ V W hr X bas idx (om (h, 1) f) ((((χW y : Circle) : ℂ)⁻¹ * (Real.sqrt ((((Λ₁ ⊓ Λ').toAddSubgroup.addSubgroupOf Λ₁.toAddSubgroup).index : ℝ) ^ r) : ℂ)) • projA X bas (H.w0 : D.host.E) (tens Λ₁ L) φ) x := by
  intro D ψ θ V W χV χW om hP r g hr X bas idx hX hs H hH ΛV ΛW ΛV₁ Λ' Λ₁ L hΛV hΛV₁ hΛW hΛ' hΛ₁ hL x s hx hxs f hf
    φ hφ e h y he hh hy hmove
  have hψ := hP.weil.std
  have hn := hP.even
  have hw0 : (H.w0 : D.host.E) + cc (H.w0 : D.host.E) = 1 := by
    have h1 : 2 * (H.w0 : D.host.E) = 1 + D.host.sqrtMinusD := by
      rw [← hH]; exact congrArg Subtype.val H.two_weight_eq_one_add_root
    have h2 := congrArg star h1
    rw [star_mul', star_add, star_one, star_ofNat, SplitIdem.star_eq_conj D D.host.sqrtMinusD,
      D.host.conj_sqrtMinusD] at h2
    change (H.w0 : D.host.E) + star (H.w0 : D.host.E) = 1
    linear_combination (1 / 2 : D.host.E) * h1 + (1 / 2 : D.host.E) * h2
  have hwi : IsIntegral ℤ (H.w0 : D.host.E) := H.w0.isIntegral_coe
  obtain ⟨cW, cV, -⟩ := FrameCplx.cplx_of_frame D ψ θ V W r g hr X bas idx hψ hP.inf hP.std hn hX hs x s hx hxs
  obtain ⟨l0, hSD, u0, f0⟩ :=
    LatOf.isLatOf_tens D ψ θ V W r g hr X bas idx hψ hP.inf hP.std hn hX hs ΛV ΛW Λ' L hΛV hΛW hΛ' hL
  obtain ⟨l1, -, u1, f1⟩ :=
    LatOf.isLatOf_tens D ψ θ V W r g hr X bas idx hψ hP.inf hP.std hn hX hs ΛV₁ ΛW Λ₁ L hΛV₁ hΛW hΛ₁ hL
  have lin := reads_linear_injective D ψ θ V W r g hr X bas idx hψ hP.inf hP.std hn hX hs x hx
  have hl := fun f f' φ φ' h h' => (lin f f' φ φ' h h').1
  have Heisenberg₂ := reads_heisO_finOf D ψ θ V W r g hr X bas idx hψ hP.inf hP.std hn hX hs x hx
  have eps0 := VacSign.isLatVac_iff_epsW D ψ θ V W r g hr X bas idx hψ hP.inf hP.std hn hX hs H hH ΛV ΛW hΛV hΛW
  have eps1 := VacSign.isLatVac_iff_epsW D ψ θ V W r g hr X bas idx hψ hP.inf hP.std hn hX hs H hH ΛV₁ ΛW hΛV₁ hΛW
  obtain ⟨a1, a2, a3, -⟩ := TensLat.tens_selfDual_semichar_index _ r X g bas idx _ hs hn _ hwi hw0 L hSD 1 _
    (VacProj.mem_vset ⟨Λ'⟩ u0 f0)
  obtain ⟨b1, b2, b3, -⟩ := TensLat.tens_selfDual_semichar_index _ r X g bas idx _ hs hn _ hwi hw0 L hSD 1 _
    (VacProj.mem_vset ⟨Λ₁⟩ u1 f1)
  have g0 : TensVac.Good X (H.w0 : D.host.E) (tens Λ' L) := ⟨a1, a2, a3⟩
  have g1 : TensVac.Good X (H.w0 : D.host.E) (tens Λ₁ L) := ⟨b1, b2, b3⟩
  obtain ⟨v, hv, hvu⟩ := g0.vac hs
  obtain ⟨v₁, hv₁, -⟩ := g1.vac hs
  have hfin : ∀ z, IsFinOf V W (rowsC hr (-z)) (LatVac.finTens 1 (rowsC hr (-z))) := fun z =>
    (VacSign.isFinOf_iff _ _).2 rfl
  have hrd : ∀ F φ', IsThetaFunO ψ V W F → Reads θ V W hr X bas idx F φ' x → ∀ z,
      Reads θ V W hr X bas idx (heisO ψ V W (LatVac.finTens 1 (rowsC hr (-z))) F) (heisG X bas z φ') x := by
    intro F φ' hF hr' z
    have := Heisenberg₂ F φ' hF hr' _ _ (hfin z)
    rwa [colsR_rowsC, neg_neg] at this
  obtain ⟨κ, rfl⟩ : ∃ κ : ℂ, φ = κ • v := by
    refine hvu φ hφ.1 fun z hz => ?_
    have h1 := (eps0 f hf.2.theta).1 hf.2.lat _ _ (hfin z)
      ((l0.rat _ _ (hfin z)).2 (by rw [colsR_rowsC]; exact neg_mem hz))
    rw [colsR_rowsC, epsW_neg] at h1
    rw [(lin _ _ _ _ (hrd f φ hf.2.theta hφ z) (reads_smul hl hφ _)).2.1 h1, smul_smul, ← sq, (a3 z hz).1, one_smul]
  have hidx : (tens Λ' L).relIndex (tens Λ₁ L) ≠ 0 := by
    intro h0
    have := g1.overlap idx hs hn g0 hv₁ hv
    rw [h0, Nat.cast_zero, zero_mul] at this
    exact zero_ne_one this
  haveI : ((tens Λ' L).addSubgroupOf (tens Λ₁ L)).FiniteIndex := ⟨hidx⟩
  haveI := Fintype.ofFinite (tens Λ₁ L ⧸ (tens Λ' L).addSubgroupOf (tens Λ₁ L))
  obtain ⟨R, hR, hRu⟩ := exists_reps (tens Λ' L) (fun z => z ∈ tens Λ₁ L) Finset.univ
    (fun q : tens Λ₁ L ⧸ (tens Λ' L).addSubgroupOf (tens Λ₁ L) => (q.out : Matrix (Fin V.rank) (Fin r) D.host.E))
    fun z hz => ⟨QuotientAddGroup.mk ⟨z, hz⟩, Finset.mem_univ _,
      AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq'
        (QuotientAddGroup.mk ⟨z, hz⟩ : tens Λ₁ L ⧸ (tens Λ' L).addSubgroupOf (tens Λ₁ L))).symm)⟩
  obtain ⟨c1, c2, c3, -⟩ := VacProj.projA_gphi_eq_sum _ r g _ X bas idx hs hn _ hwi hw0 L hSD ⟨Λ'⟩ ⟨Λ₁⟩ u0 u1 f0 f1
    v hv R hR hRu
  dsimp only at c1 c2 c3
  obtain ⟨z₀, ⟨hz₀, -⟩, -⟩ := hRu 0 (zero_mem _)
  have hc0 : (0 : ℝ) < R.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨z₀, hz₀⟩)
  have hc0' : (R.card : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hsq : (Real.sqrt (R.card : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hc0).ne'
  have hproj : projA X bas (H.w0 : D.host.E) (tens Λ₁ L) (κ • v) =
      κ • projA X bas (H.w0 : D.host.E) (tens Λ₁ L) v := by
    rw [(g1.proj idx hs hn hφ.1 hv₁).2, (g1.proj idx hs hn hv.1 hv₁).2, TensVac.ip_smul_left κ hv.1 hv₁.1, mul_smul]
  have hG := reads_sum hl hφ R (epsW X (H.w0 : D.host.E)) (hrd f _ hf.2.theta hφ)
  have hsum : ∑ z ∈ R, epsW X (H.w0 : D.host.E) z • heisG X bas z (κ • v) =
      (κ * (Real.sqrt (R.card : ℝ) : ℂ)) • (Real.sqrt (R.card : ℝ) : ℂ) •
        projA X bas (H.w0 : D.host.E) (tens Λ₁ L) v := by
    rw [c2, smul_smul, smul_smul, mul_assoc κ, ← Complex.ofReal_mul, Real.mul_self_sqrt hc0.le,
      Complex.ofReal_natCast, mul_inv_cancel_right₀ hc0', Finset.smul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [TensVac.heisG_smul, smul_comm]
  rw [hsum] at hG
  have hGth := FinTranslate.isTheta_sum_heisO_fin D ψ V W hψ.1 f hf.2.theta _ R
    (fun z => LatVac.finTens 1 (rowsC hr (-z))) (epsW X (H.w0 : D.host.E)) fun z _ => (hfin z).1
  have hmem : ∀ z ∈ R, (LatVac.finTens 1 (rowsC hr (-z)) : WO V W) ∈ latO V W (ΛV₁ : Set (Fin V.rank → D.host.E))
      (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True := fun z hz =>
    (l1.rat _ _ (hfin z)).2 (by rw [colsR_rowsC]; exact neg_mem (hR z hz))
  have hdiff : ∀ γ z, (LatVac.finTens 1 γ - LatVac.finTens 1 (rowsC hr (-z)) : WO V W) ∈
      (latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True) ↔
        -colsR hr γ - z ∈ tens Λ' L := by
    intro γ z
    rw [← finTens_sub, l0.rat _ _ ((VacSign.isFinOf_iff _ _).2 rfl), colsR_sub, colsR_rowsC, ← neg_mem_iff]
    congr! 1
    abel
  have hom := om_eq_smul_sum hP.weil hP.inf hP.sigV hP.sigW cV cW hΛV hΛV₁ hΛW he hh hy rfl rfl hmove hf R
    (fun z => LatVac.finTens 1 (rowsC hr (-z))) (epsW X (H.w0 : D.host.E)) hmem (fun z _ => norm_epsW X _ z)
    (fun u hu => by
      obtain ⟨γ, h1, h2⟩ := exists_rat_sub_mem l0.opn hu
      obtain ⟨z, ⟨hz, h3⟩, -⟩ := hRu _ (neg_mem ((l1.rat _ _ ((VacSign.isFinOf_iff _ _).2 rfl)).1 h1))
      refine ⟨z, hz, ?_⟩
      rw [← sub_add_sub_cancel]
      exact add_mem h2 ((hdiff γ z).2 h3))
    (fun z hz z' hz' hm => by
      rw [hdiff, colsR_rowsC, neg_neg] at hm
      exact (hRu z (hR z hz)).unique ⟨hz, by rw [sub_self]; exact zero_mem _⟩ ⟨hz', hm⟩)
    (fun F hF hFl z hz => by
      rw [(eps1 F hF).1 hFl _ _ (hfin z) (hmem z hz), colsR_rowsC, epsW_neg, smul_smul, ← sq, (b3 z (hR z hz)).1,
        one_smul])
    ((eps1 _ hGth).2 fun γ u hu hm => by
      have hz := neg_mem ((l1.rat _ _ hu).1 hm)
      have hth := FinTranslate.isTheta_sum_heisO_fin D ψ V W hψ.1 _ hGth Unit {()} (fun _ => u) (fun _ => 1)
        fun _ _ => hu.1
      rw [Finset.sum_singleton, one_smul] at hth
      have hth' := FinTranslate.isTheta_sum_heisO_fin D ψ V W hψ.1 _ hGth Unit {()} (fun _ => 0)
        (fun _ => epsW X (H.w0 : D.host.E) (colsR hr γ)) fun _ _ => Matrix.ext fun _ _ => (infPart D).map_zero
      rw [Finset.sum_singleton, heisO_zero] at hth'
      refine (lin _ _ _ _ (Heisenberg₂ _ _ hGth hG γ u hu) (reads_smul hl hG _)).2.2 hth hth' ?_
      rw [TensVac.heisG_smul, smul_comm (epsW X _ _), ← epsW_neg]
      congr 1
      conv_rhs => rw [← c3.2.2 _ hz]
      rw [smul_smul, ← sq, (b3 _ hz).1, one_smul])
  have := reads_smul hl hG (((χW y : Circle) : ℂ)⁻¹ * ((Real.sqrt (R.card : ℝ) : ℝ) : ℂ)⁻¹)
  rw [← hom, smul_smul, smul_smul] at this
  rw [hproj, smul_smul, ← Nat.cast_pow, ← c1]
  convert this using 2
  field_simp
