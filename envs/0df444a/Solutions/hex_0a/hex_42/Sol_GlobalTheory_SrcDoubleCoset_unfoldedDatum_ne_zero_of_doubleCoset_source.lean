-- Prove2me | solution 1 for GlobalTheory.SrcDoubleCoset.unfoldedDatum_ne_zero_of_doubleCoset_source
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:15:53.988727+00:00
-- url     : https://prove2.me/submissions/2ac89223-e130-42c4-86e9-dbb61afed248

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_71.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingNonvanishingIffEventuallyNonzero
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_5c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldedDatumNeZeroIffDoubleCoset
import Theorems.hex_6a.hex_08.Thm_P2M_GlobalTheory_SrcDoubleCoset_unfold_change__b7c417526197
import Theorems.hex_35.hex_d0.Thm_GlobalTheory_SrcDoubleCoset_mem_moved
import Theorems.hex_46.hex_16.Thm_GlobalTheory_SrcDoubleCoset_intAt_chArg_G
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f7.hex_27.Thm_Formalism_L2_Indef_IndefRows_D_pos
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_74.hex_e6.Thm_GlobalTheory_DatumLaw_phiAt_source
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_41.hex_74.Thm_GlobalTheory_LastSteps_isUnit_det_of_stab
import Theorems.hex_de.hex_5f.Thm_GlobalTheory_LastSteps_locChar_unit
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_e3.hex_03.Thm_GlobalTheory_Mem_Col2_IdxEx_charTo
import Theorems.hex_5d.hex_c5.Thm_GlobalTheory_Mem_Col2_IdxEx_psi_mul_neg
import Theorems.hex_84.hex_ed.Thm_GlobalTheory_Mem_LevFin_intAt_n1Arg_G
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_Proof_NormalFormAtPrime_qOf_ne_zero
import Theorems.hex_60.hex_d7.Thm_GlobalTheory_QNormal_exists_res
import Theorems.hex_18.hex_b4.Thm_GlobalTheory_QNormal_omPhi_eq
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero
import Theorems.hex_08.hex_d9.Thm_GlobalTheory_UnfoldLaw_jat_le
import Theorems.hex_96.hex_00.Thm_GlobalTheory_UnfoldLaw_movedHom_bdd
import Theorems.hex_60.hex_00.Thm_GlobalTheory_UnfoldLaw_phiAt_mod
import Theorems.hex_89.hex_1e.Thm_GlobalTheory_UnfoldTwoSided_chArg_right
import Theorems.hex_55.hex_4a.Thm_GlobalTheory_UnfoldTwoSided_degOne_bad
import Theorems.hex_aa.hex_db.Thm_GlobalTheory_UnfoldTwoSided_exists_move_right
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Classical GlobalTheory.QNormal GlobalTheory.UnfoldLaw
noncomputable section
open GlobalTheory GlobalTheory.SrcDoubleCoset
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ}
namespace GlobalTheory.SrcDoubleCoset
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hL : L.Ok Ch sel mu cst G m2) {i : ℕ} (hi : i < m2)
    (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs) {a₁ a₂ : AutY X R i} {h : AutY X R (i + 1)}
    (ha₁ : a₁ ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) i P.1)) (ha₂ : a₂ ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) i P.1))
    (hh : h ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) (i + 1) P.1)) {r κ : AutY X R i}
    (hr : r ∈ Loc.R1 X.E (R.N i) (cOf R i)) (hκ : κ ∈ Jat (Pr := Pr) cst.sharp i P.1) (e : a₂ = r * a₁ * κ)
    (H : FiniteSumNonzeroLargeDepth Ch sel mu cst i P a₂ h) : FiniteSumNonzeroLargeDepth Ch sel mu cst i P a₁ h := by
  have hm := hL.hm
  have hc : 1 ≤ cOf R (i + 1) := by unfold cOf; omega
  have hc' : cOf R i = cOf R (i + 1) + 1 := by unfold cOf; omega
  have hok := hL.cst_ok
  have hP1 := UnfoldTwoSided.degOne_bad hX hPr hsel P
  have hD1 := hL.depthG P hP
  have hκs : κ ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) i P.1) := jat_le _ _ _ hκ
  have hrs : r ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) i P.1) := by
    have e' : r = a₂ * κ⁻¹ * a₁⁻¹ := by rw [e]; group
    rw [e']
    exact mul_mem (mul_mem ha₂ (inv_mem hκs)) (inv_mem ha₁)
  subst e

  have hmu : ∀ {j : ℕ} {g : AutY X R j}, g ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) j P.1) →
      muAt Ch sel mu cst i P ((LinearEquiv.det g : X.Eˣ) : X.E) ≠ 0 := by
    intro j g hg
    have hu : IsUnit (redP P.1 ((LinearEquiv.det g : X.Eˣ) : X.E)) := by
      unfold lamYat at hg
      rw [if_pos hP] at hg
      exact LastSteps.isUnit_det_of_stab hg
    unfold muAt
    rw [LastSteps.locChar_unit _ _ hu]
    unfold LocE.unitV
    rw [dif_pos hu]
    exact Units.ne_zero _
  have hsq : cst.sq P ≠ 0 := by
    intro e0
    have := hok.sq_sq P
    rw [e0, zero_pow two_ne_zero] at this
    exact hP1.1.ne_zero (by exact_mod_cast this.symm)
  have hS₁ : omScal Ch sel mu cst i P a₁ h ≠ 0 := by
    unfold omScal
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hmu ha₁) (inv_ne_zero (hmu hh))) (zpow_ne_zero _ hsq)) (zpow_ne_zero _ hsq)
  have hb0 : omScal Ch sel mu cst i P a₁ h * muAt Ch sel mu cst i P ((LinearEquiv.det κ : X.Eˣ) : X.E) ≠ 0 :=
    mul_ne_zero hS₁ (hmu hκs)
  have hpd : cst.psi P (Loc.n1Arg r) ≠ 0 := by
    have hint : IntAt P.1 ((qOf P.1 : X.E) ^ cst.D P * Loc.n1Arg r) := by
      rw [hD1, pow_one]
      have hr' := hrs
      unfold lamYat at hr'
      rw [if_pos hP] at hr'
      exact Mem.LevFin.intAt_n1Arg_G (Proof.NormalFormAtPrime.qOf_ne_zero _) r hr'
    exact left_ne_zero_of_mul ((Mem.Col2.IdxEx.psi_mul_neg (Mem.Col2.IdxEx.charTo hok P) hint).trans_ne one_ne_zero)

  obtain ⟨m, hb, hb'⟩ : ∃ m : ℕ,
      (∀ z ∈ movedHom (lamYat (Pr := Pr) (R := R) i P.1) (lamYat (Pr := Pr) (R := R) (i + 1) P.1) (1 : AutY X R i) h,
        IntHom P.1 ((qOf P.1 : X.E) ^ m • z)) ∧ ∀ z, IntHom P.1 z → (qOf P.1 : X.E) ^ m • z ∈
          movedHom (lamYat (Pr := Pr) (R := R) i P.1) (lamYat (Pr := Pr) (R := R) (i + 1) P.1) (1 : AutY X R i) h :=
    movedHom_bdd _ _ 1 h
  obtain ⟨hs, hinv⟩ := phiAt_mod Ch mu cst.sharp (i := i) (by omega) P.1
  have supp : ∀ {a : AutY X R i}, a ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) i P.1) → ∀ y, omPhi Ch sel mu cst i P a h y ≠ 0 →
      y ∈ movedHom (lamYat (Pr := Pr) (R := R) i P.1) (lamYat (Pr := Pr) (R := R) (i + 1) P.1) (1 : AutY X R i) h := by
    intro a ha y hy
    rw [mem_moved hh]
    intro v hv
    rw [omPhi_eq] at hy
    have h1 := hs _ (right_ne_zero_of_mul hy) (a⁻¹ v) ((inv_mem ha v).2 hv)
    change h.symm (y (a (a⁻¹ v))) ∈ _ at h1
    rw [show a (a⁻¹ v) = v from LinearEquiv.apply_symm_apply a v] at h1
    have h2 := (hh _).2 h1
    rwa [LinearEquiv.apply_symm_apply] at h2
  refine ⟨max H.choose m, max H.choose_spec.choose (m + cst.D P), fun A B hA hB => ?_⟩
  obtain ⟨xj, hx⟩ := Function.ne_iff.1 (H.choose_spec.choose_spec A B (le_of_max_le_left hA) (le_of_max_le_left hB))
  obtain ⟨g, hg⟩ := exists_res hr
  obtain ⟨T, hT⟩ := UnfoldTwoSided.exists_move_right hc hc' hr hg xj
  have key := unfold_change₂ (K := X.K) hP1 (n' := R.N i) (c' := cOf R i) (n := R.N (i + 1)) (c := cOf R (i + 1))
    (hok.D_pos P) (Mem.Col2.IdxEx.charTo hok P)
    (movedHom (lamYat (Pr := Pr) (R := R) i P.1) (lamYat (Pr := Pr) (R := R) (i + 1) P.1) (1 : AutY X R i) h)
    (fun z hz => by
      rw [mem_moved hh] at hz ⊢
      intro v hv
      rw [LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
      exact nsmul_mem (hz v hv) _)
    hb hb'
    (fun z hz => by
      rw [hD1, pow_one]
      exact intAt_chArg_G (by omega) hP z ((mem_moved hh z).1 hz))
    (Psi₁ := omPhi Ch sel mu cst i P a₁ h) (Psi₂ := omPhi Ch sel mu cst i P (r * a₁ * κ) h)
    (supp ha₁) (supp ha₂)
    (fun y z hz => by
      rw [omPhi_eq, omPhi_eq, ← hinv (h.symm.toLinearMap ∘ₗ y ∘ₗ a₁.toLinearMap) (h.symm.toLinearMap ∘ₗ z ∘ₗ a₁.toLinearMap)
        (fun v hv => (inv_mem hh _).2 ((mem_moved hh z).1 hz (a₁ v) ((ha₁ v).2 hv))),
        LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul])
    (LinearMap.lcomp X.E _ r.toLinearMap)
    (fun z => by
      rw [mem_moved hh, mem_moved hh]
      constructor
      · intro hz v hv
        have := hz (r⁻¹ v) ((inv_mem hrs v).2 hv)
        change z (r (r⁻¹ v)) ∈ _ at this
        rwa [show r (r⁻¹ v) = v from LinearEquiv.apply_symm_apply r v] at this
      · intro hz v hv
        exact hz (r v) ((hrs v).2 hv))
    (a := omScal Ch sel mu cst i P (r * a₁ * κ) h * lamRow Ch mu cst.sharp i P.1 κ.toLinearMap)
    (b := omScal Ch sel mu cst i P a₁ h * muAt Ch sel mu cst i P ((LinearEquiv.det κ : X.Eˣ) : X.E))
    (fun y => by
      have := DatumLaw.phiAt_source Ch sel mu cst cst.sharp (by omega) P hκ
        (h.symm.toLinearMap ∘ₗ (LinearMap.lcomp X.E _ r.toLinearMap y) ∘ₗ a₁.toLinearMap)
      have e2 : h.symm.toLinearMap ∘ₗ y ∘ₗ (r * a₁ * κ).toLinearMap =
          (h.symm.toLinearMap ∘ₗ (LinearMap.lcomp X.E _ r.toLinearMap y) ∘ₗ a₁.toLinearMap) ∘ₗ κ.toLinearMap :=
        LinearMap.ext fun v => rfl
      rw [omPhi_eq, omPhi_eq, e2]
      linear_combination (-(omScal Ch sel mu cst i P a₁ h * omScal Ch sel mu cst i P (r * a₁ * κ) h)) * this)
    T hT (d := Loc.n1Arg r) (fun t => UnfoldTwoSided.chArg_right hc hc' hr.1 xj t)
    (A := A) (B := B) (le_of_max_le_right hA) (le_of_max_le_right hB) (((qOf P.1 : X.K) ^ B)⁻¹)
  refine Function.ne_iff.2 ⟨xj ∘ₗ g.toLinearMap, fun h0 => hx ?_⟩
  have h0' : Loc.E1 (cst.psi P) (LocE.valsQ X.E (qOf P.1) A B) (((qOf P.1 : X.K) ^ B)⁻¹) (omPhi Ch sel mu cst i P a₁ h)
      (xj ∘ₗ g.toLinearMap) = 0 := h0
  rw [h0', zero_mul] at key
  have := (mul_eq_zero.1 key.symm).resolve_left (mul_ne_zero (inv_ne_zero hpd) hb0)
  exact this
end GlobalTheory.SrcDoubleCoset
