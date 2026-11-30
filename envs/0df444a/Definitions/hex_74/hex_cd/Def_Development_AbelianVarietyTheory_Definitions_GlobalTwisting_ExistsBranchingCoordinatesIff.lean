-- Prove2me | Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsBranchingCoordinatesIff
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsBranchingCoordinatesIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:17:27.851056+00:00
-- url     : https://prove2.me/theorems/74cd906a-b83f-5e17-8f4d-3a0365f5e91d
-- title:
--   Exists Branching Coordinates Iff
-- statement:
--   Definitions and structural lemmas for Exists Branching Coordinates Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsBranchingCoordinatesIff.lean

import Mathlib
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b2.hex_52.Thm_Formalism_MainNotions_product_first_zeroth_parts_blk_ten
import Theorems.hex_33.hex_d6.Thm_Formalism_MainNotions_product_first_zeroth_parts_extremal_wSh
import Theorems.hex_b2.hex_bd.Thm_Formalism_MainNotions_product_first_zeroth_parts_natW_wSh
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
namespace GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word}
structure Pend (X : Ch D u) where

  br : D.what₂.Tau → (MvPolynomial (Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ →ₗ[ℂ]
    MvPolynomial (Fin (D.R.N D.R.m - 1) × Fin (D.R.N D.R.m - 1)) ℂ)

  coM : D.what₂.places.Pl → X.fm.clsP → ((X.C.Y D.R.m → ℂ) →ₗ[ℂ]
    MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ)

  coP : D.what₂.places.Pl → (X.P.Wrow →ₗ[ℂ] (X.fm.clsP →
    MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m - 1) × Fin (D.R.N D.R.m - 1)) ℂ))

  coM_mem : ∀ w c, ∀ φ ∈ X.fm.Fi D.R.m, coM w c (φ (X.fm.til c)) ∈ CSpan (X.fm.lam D.R.m)

  coM_inj : ∀ w c, ∀ φ ∈ X.fm.Fi D.R.m, coM w c (φ (X.fm.til c)) = 0 → φ (X.fm.til c) = 0

  coP_mem : ∀ w, ∀ z ∈ X.fm.ptC, ∀ c, coP w z c ∈ CSpan X.fm.sg

  coP_inj : ∀ w, ∀ z ∈ X.fm.ptC, coP w z = 0 → z = 0

  Pt_eq : ∀ w, ∀ φ ∈ X.fm.Fi D.R.m, ∀ c,
    coP w (Pt X φ) c = blk (fun τ => br τ) (coM w c (φ (X.fm.til c)))

  lat_co : ∀ w, ∀ x ∈ X.fm.S D.R.m w, ∀ c,
    coM w c (X.fm.emb D.R.m x (X.fm.til c)) ∈ IntSpan D w (X.fm.lam D.R.m)

  pt_co : ∀ w, ∀ z ∈ X.fm.ptC, (∃ y ∈ X.fm.SP w, X.fm.ptEmb y = z) ↔ ∀ c, coP w z c ∈ IntSpan D w X.fm.sg

  gP : D.what₂.places.Pl → X.fm.clsP → D.what₂.Tau → GL (Fin (D.R.N D.R.m - 1)) ℂ

  ipV_co : ∀ w c, ∀ φ ∈ X.fm.Fi D.R.m, (X.fm.ipV D.R.m (X.fm.til c) (φ (X.fm.til c)) (φ (X.fm.til c))).re =
    (nfAll (X.fm.lam D.R.m)
      (blk (fun τ => sqAct ℂ _ (lamTr X τ) (gFull X (gP w c τ))) (coM w c (φ (X.fm.til c))))
      (blk (fun τ => sqAct ℂ _ (lamTr X τ) (gFull X (gP w c τ))) (coM w c (φ (X.fm.til c))))).re

  re_petersson_self_eq_sum_coord : ∀ w, ∀ z ∈ X.fm.ptC, (X.fm.ipP z z).re = ∑ c, ((Nat.card (X.fm.stabilizer₂ c) : ℝ))⁻¹ *
    (nfAll X.fm.sg (blk (fun τ => sqAct ℂ _ (sgTr X τ) (gP w c τ)) (coP w z c))
      (blk (fun τ => sqAct ℂ _ (sgTr X τ) (gP w c τ)) (coP w z c))).re

  beOn_eq : ∀ τ, X.fm.beOn τ = opNorm X τ (br τ)

  interlace : X.fm.SgInterlace
variable {X : Ch D u}
def ArchimedeanSignatureMatching (P : Pend X) : Prop :=
  ∀ τ, Formalism.MainNotions.PrimeDegreeVariant.IsBr (Nm_succ D.R) (lamTr X τ) (sgTr X τ) (P.br τ)
def Pend.ofRecord (P : Formalism.MainNotions.product_first_zeroth_parts.Pend D u) : Pend (own D u) :=
  ⟨P.br, P.coM, P.coP, P.coM_mem, P.coM_inj, P.coP_mem, P.coP_inj, P.Pt_eq, P.lat_co, P.pt_co, P.gP, P.ipV_co,
    P.re_petersson_self_eq_sum_coord, P.beOn_eq, P.interlace⟩
def Pend.toRecord (P : Pend (own D u)) : Formalism.MainNotions.product_first_zeroth_parts.Pend D u :=
  ⟨P.br, P.coM, P.coP, P.coM_mem, P.coM_inj, P.coP_mem, P.coP_inj, P.Pt_eq, P.lat_co, P.pt_co, P.gP, P.ipV_co,
    P.re_petersson_self_eq_sum_coord, P.beOn_eq, P.interlace⟩
def Pend.equivRecord (D : D7) (u : D.what₂.Word) : Formalism.MainNotions.product_first_zeroth_parts.Pend D u ≃ Pend (own D u) :=
  ⟨Pend.ofRecord, Pend.toRecord, fun _ => rfl, fun _ => rfl⟩
theorem delSq_lamTr (X : Ch D u) (R : Type) [CommRing R] (τ : D.what₂.Tau) :
    delSq R _ (lamTr X τ) = delSq R _ (X.fm.lam D.R.m τ) := by
  unfold lamTr delSq
  rw [Formalism.MainNotions.product_first_zeroth_parts.natW_wSh]
theorem normFock_wSh {n : ℕ} (l : DomWeight n) (c : ℤ) : normFock (wSh l c) = normFock l := by
  funext f g
  unfold normFock
  rw [Formalism.MainNotions.product_first_zeroth_parts.extremal_wSh]
theorem degZ_tr (X : Ch D u) (τ : D.what₂.Tau) : Formalism.MainNotions.PrimeDegreeVariant.degZ (lamTr X τ) (sgTr X τ) = X.fm.deg τ := by
  unfold Formalism.MainNotions.PrimeDegreeVariant.degZ lamTr sgTr
  unfold Formalism.BasicNotions.MemberForms.deg
  unfold Formalism.MainNotions.PrimeDegreeVariant.wsum wSh cTw
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN := Nm_succ D.R
  have hc : ((D.R.N D.R.m - 1 : ℕ) : ℤ) = (D.R.N D.R.m : ℤ) - 1 := by omega
  rw [hc]
  ring
theorem fockF_self_eq {σ : Type} (f : MvPolynomial σ ℂ) : Formalism.REAL.fockF f f =
    ((∑ m ∈ f.support, Complex.normSq (f.coeff m) * ((∏ k ∈ m.support, (m k).factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
  unfold Formalism.REAL.fockF
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hc : f.coeff m * star (f.coeff m) = ((Complex.normSq (f.coeff m) : ℝ) : ℂ) := Complex.mul_conj _
  rw [hc, Complex.ofReal_mul, Complex.ofReal_natCast]
theorem fockF_self_pos {σ : Type} {f : MvPolynomial σ ℂ} (hf : f ≠ 0) : 0 < (Formalism.REAL.fockF f f).re := by
  rw [fockF_self_eq, Complex.ofReal_re]
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hf
  refine Finset.sum_pos (fun n hn => ?_) ⟨m, MvPolynomial.mem_support_iff.mpr hm⟩
  have h1 : f.coeff n ≠ 0 := MvPolynomial.mem_support_iff.mp hn
  have h2 : 0 < Complex.normSq (f.coeff n) := Complex.normSq_pos.mpr h1
  have h3 : (0 : ℝ) < ((∏ k ∈ n.support, (n k).factorial : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun k _ => Nat.factorial_pos _)
  exact mul_pos h2 h3
lemma extremal_ne_zero_global_twisting {n : ℕ} (l : DomWeight n) : extremal ℂ n l ≠ 0 := by
  intro h
  have h1 : MvPolynomial.eval (fun p : Fin n × Fin n => if p.1 = p.2 then (1 : ℂ) else 0) (extremal ℂ n l) = 1 := by
    unfold extremal Formalism.GradedWeylDivisibility.hw Formalism.GradedWeylDivisibility.lpMinor
    rw [map_prod]
    refine Finset.prod_eq_one fun s _ => ?_
    rw [map_pow, RingHom.map_det]
    have hI : ∀ M : Matrix (Fin (s.val + 1)) (Fin (s.val + 1)) ℂ, M = 1 → M.det = 1 := fun M hM => hM ▸ Matrix.det_one
    rw [hI _ (by ext p q; simp [Matrix.one_apply, Fin.castLE_inj]), one_pow]
  rw [h, map_zero] at h1
  exact zero_ne_one h1
theorem normFock_self_pos {n : ℕ} (l : DomWeight n) {f : MvPolynomial (Fin n × Fin n) ℂ} (hf : f ≠ 0) :
    0 < (normFock l f f).re := by
  have h1 := fockF_self_pos hf
  have h2 := fockF_self_pos (extremal_ne_zero_global_twisting l)
  rw [fockF_self_eq, Complex.ofReal_re] at h1
  rw [fockF_self_eq, Complex.ofReal_re] at h2
  unfold normFock
  rw [fockF_self_eq f, fockF_self_eq (extremal ℂ n l), ← Complex.ofReal_div, Complex.ofReal_re]
  exact div_pos h1 h2
theorem ArchimedeanSignatureMatching.quot_le {P : Pend X} (h : ArchimedeanSignatureMatching P) (τ : D.what₂.Tau)
    {f : MvPolynomial (Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ} (hf : f ∈ delSq ℂ _ (X.fm.lam D.R.m τ)) (h0 : f ≠ 0) :
    Real.sqrt ((normFock (X.fm.sg τ) (P.br τ f) (P.br τ f)).re / (normFock (X.fm.lam D.R.m τ) f f).re) ≤
      Formalism.MainNotions.PrimeDegreeVariant.brBd (Nm_succ D.R) (lamTr X τ) (sgTr X τ) := by
  have hb := normFock_self_pos (X.fm.lam D.R.m τ) h0
  have hf' : f ∈ delSq ℂ _ (lamTr X τ) := by rw [delSq_lamTr]; exact hf
  obtain ⟨-, -, -, -, -, hN⟩ := h τ
  have hB := hN f hf'
  have hB0 : 0 ≤ Formalism.MainNotions.PrimeDegreeVariant.brBd (Nm_succ D.R) (lamTr X τ) (sgTr X τ) := by
    unfold Formalism.MainNotions.PrimeDegreeVariant.brBd Formalism.MainNotions.PrimeDegreeVariant.cBd
    refine mul_nonneg (Real.rpow_nonneg ?_ _) (Real.sqrt_nonneg _)
    have hs : 0 ≤ DomWeight.spread (lamTr X τ) := by
      unfold DomWeight.spread
      split_ifs with hN
      · have hw := (lamTr X τ).anti
          (show (⟨0, hN⟩ : Fin (D.R.N D.R.m)) ≤ ⟨D.R.N D.R.m - 1, by omega⟩ from Fin.mk_le_mk.mpr (Nat.zero_le _))
        omega
      · exact le_rfl
    have h2 : (0 : ℤ) ≤ 2 * DomWeight.spread (lamTr X τ) := by omega
    exact_mod_cast h2
  simp only [lamTr, sgTr, normFock_wSh] at hB
  rw [Real.sqrt_le_iff]
  refine ⟨hB0, ?_⟩
  rw [div_le_iff₀ hb]
  exact hB
theorem ArchimedeanSignatureMatching.bddAbove {P : Pend X} (h : ArchimedeanSignatureMatching P) (τ : D.what₂.Tau) :
    BddAbove ((fun f => Real.sqrt ((normFock (X.fm.sg τ) (P.br τ f) (P.br τ f)).re /
      (normFock (X.fm.lam D.R.m τ) f f).re)) '' {f | f ∈ delSq ℂ _ (X.fm.lam D.R.m τ) ∧ f ≠ 0}) := by
  refine ⟨Formalism.MainNotions.PrimeDegreeVariant.brBd (Nm_succ D.R) (lamTr X τ) (sgTr X τ), ?_⟩
  rintro _ ⟨f, ⟨hf, h0⟩, rfl⟩
  exact h.quot_le τ hf h0
theorem ArchimedeanSignatureMatching.beOn_pos {P : Pend X} (h : ArchimedeanSignatureMatching P) (τ : D.what₂.Tau) : 0 < X.fm.beOn τ := by
  obtain ⟨-, -, ⟨f, hf, hne⟩, -⟩ := h τ
  have hf' : f ∈ delSq ℂ _ (X.fm.lam D.R.m τ) := by rw [← delSq_lamTr X ℂ τ]; exact hf
  have h0 : f ≠ 0 := by
    rintro rfl
    exact hne (map_zero _)
  have ha := normFock_self_pos (X.fm.sg τ) hne
  have hb := normFock_self_pos (X.fm.lam D.R.m τ) h0
  rw [P.beOn_eq τ]
  unfold opNorm
  exact lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos ha hb)) (le_csSup (h.bddAbove τ) ⟨f, ⟨hf', h0⟩, rfl⟩)
example (P : Pend X) (w) (c) (φ) (hφ : φ ∈ X.fm.Fi D.R.m) (f) (hf : P.coM w c (φ (X.fm.til c)) = ten f) :
    P.coP w (Pt X φ) c = ten fun τ => P.br τ (f τ) := by
  rw [P.Pt_eq w φ hφ c, hf, Formalism.MainNotions.product_first_zeroth_parts.blk_ten]
example (P : Pend X) (τ : D.what₂.Tau) (h : P.br τ = 0) : ¬ ArchimedeanSignatureMatching P := fun H => by
  obtain ⟨f, -, hf⟩ := (H τ).2.2.1
  exact hf (by rw [h]; rfl)
example (τ : D.what₂.Tau) (h : X.fm.beOn τ = 0) : ¬ ∃ P : Pend X, ArchimedeanSignatureMatching P := fun ⟨_, H⟩ => (H.beOn_pos τ).ne' h
example (P : Pend X) (h : ArchimedeanSignatureMatching P) (τ : D.what₂.Tau) (f) (hf : f ∈ delSq ℂ _ (X.fm.lam D.R.m τ)) :
    ((sqrtT X : ℂˣ) : ℂ) ^ 2 = X.A.T ∧
    P.br τ (sqAct ℂ _ (lamTr X τ) (Formalism.MainNotions.PrimeDegreeVariant.lastGL ℂ _ (sqrtT X)) f) =
      ((sqrtT X ^ X.fm.deg τ : ℂˣ) : ℂ) • P.br τ f := by
  refine ⟨?_, ?_⟩
  · show ((Real.sqrt (X.A.T : ℝ) : ℝ) : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  · rw [← degZ_tr]
    exact (h τ).2.2.2.2.1 _ f (by rw [delSq_lamTr]; exact hf)
end GlobalTheory.LvT


