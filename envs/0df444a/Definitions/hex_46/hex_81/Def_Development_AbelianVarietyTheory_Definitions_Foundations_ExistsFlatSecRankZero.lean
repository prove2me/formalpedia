-- Prove2me | Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:00:16.152974+00:00
-- url     : https://prove2.me/theorems/46819269-216b-5546-a9b1-3b3c5935c110
-- title:
--   Exists Flat Sec Rank Zero
-- statement:
--   Definitions and structural lemmas for Exists Flat Sec Rank Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsFlatSecRankZero.lean

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_c6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BeSumStatementIffDefectSumBound
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f0.hex_53.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_evR
import Theorems.hex_64.hex_03.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_evR_zero
import Theorems.hex_07.hex_71.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_eq_of
import Theorems.hex_af.hex_3a.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_idem
import Theorems.hex_b0.hex_31.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_spec
import Theorems.hex_8f.hex_64.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_isClopen
import Theorems.hex_60.hex_90.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_rule_bor
import Theorems.hex_77.hex_ca.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_rule_natural
import Theorems.hex_af.hex_4a.Thm_Formalism_L2_Pj_CompSplitPfD_cspD_comp_disj
import Theorems.hex_21.hex_37.Thm_Formalism_L2_Pj_QAt_BeSumPf_vla_ne_zero_iff
import Theorems.hex_90.hex_f3.Thm_Formalism_L2_Pj_finitePlace_eq_zpow
import Theorems.hex_e5.hex_a9.Thm_Formalism_L2_Pj_isVal_valSet
import Theorems.hex_65.hex_eb.Thm_Formalism_L2_Pj_norm_goodOf
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_50.hex_ec.Thm_Formalism_L2_Pj_one_lt_absNorm_real
import Theorems.hex_b8.hex_95.Thm_Formalism_L2_Pj_pnorm_smul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_5c.Thm_GlobalTheory_AllWt_even_wtOf
import Theorems.hex_56.hex_e1.Thm_GlobalTheory_AllWt_exOf_add
import Theorems.hex_d8.hex_ae.Thm_GlobalTheory_AllWt_homN_mul
import Theorems.hex_11.hex_78.Thm_GlobalTheory_AllWt_mul_mem_secZ
import Theorems.hex_68.hex_7f.Thm_GlobalTheory_AllWt_wtOf_add
import Theorems.hex_c4.hex_2e.Thm_GlobalTheory_AllWt_wtOf_zero
import Theorems.hex_d3.hex_42.Thm_GlobalTheory_DefectSumCompare_ord_vw_eq_vla
import Theorems.hex_e8.hex_35.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DifferentConjugateDefects_conjDifferent_ne_bot
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_mul
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
namespace GlobalTheory.FlatLine
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects
section Line
variable {K : Type} [Field K] [NumberField K]
def lineDeg (r : (K →+* ℂ) → ℝ) (ρ : HeightOneSpectrum (𝓞 K) → ℝ) : ℝ :=
  (∑ᶠ la, ρ la * lw K la) - (∑ σ, Real.log (r σ)) / (finrank ℚ K : ℝ)
omit [NumberField K] in

theorem fin_mul {ρ : HeightOneSpectrum (𝓞 K) → ℝ} (h : (Function.support ρ).Finite)
    (g : HeightOneSpectrum (𝓞 K) → ℝ) : (Function.support fun la => ρ la * g la).Finite :=
  h.subset (Function.support_mul_subset_left _ _)
theorem lineDeg_mul {r r' : (K →+* ℂ) → ℝ} {ρ ρ' : HeightOneSpectrum (𝓞 K) → ℝ} (hr : ∀ σ, 0 < r σ)
    (hr' : ∀ σ, 0 < r' σ) (h : (Function.support ρ).Finite) (h' : (Function.support ρ').Finite) :
    lineDeg (r * r') (ρ + ρ') = lineDeg r ρ + lineDeg r' ρ' := by
  simp only [lineDeg, Pi.add_apply, Pi.mul_apply, add_mul, Real.log_mul (hr _).ne' (hr' _).ne',
    Finset.sum_add_distrib]
  rw [finsum_add_distrib (fin_mul h _) (fin_mul h' _)]
  ring
theorem lineDeg_one : lineDeg (K := K) 1 0 = 0 := by simp [lineDeg]
theorem finite_vAdd {a : K} (ha : a ≠ 0) :
    (Function.support fun la : HeightOneSpectrum (𝓞 K) => (vAdd la a : ℝ)).Finite := by
  have h := (FinitePlace.hasFiniteMulSupport ha).preimage
    (f := FinitePlace.equivHeightOneSpectrum.symm) (Equiv.injective _).injOn
  refine h.subset fun la hla h1 => hla ?_
  have h2 : FinitePlace.mk la a = 1 := h1
  rw [finitePlace_eq_zpow la ha, zpow_eq_one_iff_right₀ (by positivity) (one_lt_absNorm_real la).ne'] at h2
  have : vAdd la a = 0 := neg_eq_zero.1 h2
  simp [this]
variable {E : Type} [Field E] [NumberField E]
theorem finite_ord (σ : E →+* K) :
    (Function.support fun la : HeightOneSpectrum (𝓞 K) => (ord_vw la (conjDifferent σ) : ℝ)).Finite :=
  (Ideal.finite_factors (conjDifferent_ne_bot σ)).subset fun la h => by
    refine (QAt.BeSumPf.vla_ne_zero_iff la (conjDifferent_ne_bot σ)).1 fun h0 => h ?_
    simp [DefectSumCompare.ord_vw_eq_vla la (conjDifferent_ne_bot σ), h0]
end Line
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
  Formalism.L2.Pj.CompSplitPfB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
def parWt (Dw : Datum H) (w : Psi H → ℤ) : Weight Dw := fun τ _ => w τ
open Classical in

def flatWt (Dw : Datum H) (τ : Psi H) : Weight Dw := parWt Dw fun τ' => if τ' = τ then -1 else 0
theorem parWt_eq_sum (w : Psi H → ℤ) : parWt Dw w = ∑ τ, (-w τ) • flatWt Dw τ := by
  classical
  funext τ i
  simp [parWt, flatWt, Finset.sum_apply]
example (τ : Psi H) (i : Fin (Dw.mult τ.1)) (j : Fin (Dw.mult (conjEmb τ.1))) (hi : (i : ℕ) < Dw.p)
    (hj : (j : ℕ) < Dw.q) : exOf Dw (flatWt Dw τ) 0 (some ⟨τ.1, i⟩) = -1 ∧
      exOf Dw (flatWt Dw τ) 0 (some ⟨conjEmb τ.1, j⟩) = 1 ∧ exOf Dw (flatWt Dw τ) 0 none = 0 := by
  refine ⟨(wtOf_big _ 0 τ i hi).trans ?_, (wtOf_small _ 0 τ j hj).trans ?_, rfl⟩ <;> simp [flatWt, parWt]
def different_vp (E : Type) [Field E] [NumberField E] (ℓ : ℕ) : ℚ :=
  (padicValNat ℓ (discr E).natAbs : ℚ) / (finrank ℚ E : ℚ)
def flDefect_vp (Dw : Datum H) (ℓ : ℕ) : ℚ := Dw.q * (different_vp E ℓ - if ℓ = H.d then 1 else 0)
def flDefect_vw (Dw : Datum H) (c : Coeff l) (τ : Psi H) (la : HeightOneSpectrum (𝓞 c.F)) : ℝ :=
  Dw.q * ((ord_vw la (conjDifferent (embF c τ.1)) : ℝ) - (vAdd la (H.d : c.F) : ℝ))
variable {c : Coeff l}
theorem finite_flDefect_vw (τ : Psi H) : (Function.support (flDefect_vw Dw c τ)).Finite :=
  ((finite_ord (embF c τ.1)).union (finite_vAdd (K := c.F) (Nat.cast_ne_zero.2 H.d_prime.ne_zero))).subset
    fun la h => by
      by_contra hn
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
      exact h (by rw [flDefect_vw, hn.1, hn.2]; simp)
variable {Xo : Moduli Dw l}
def idem (Z : Comp Xo c) : Rul Xo c := cspB_rule Xo c Z (cspB_isClopen (CompSplitPfD.cspD_comp_disj Xo c) Z)
abbrev Tested {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) : Prop :=
  FromTest (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) y
theorem idem_mul_idem (Z : Comp Xo c) : idem Z * idem Z = idem Z :=
  funext fun _ => funext fun y =>
    (cspB_idem_idem _ (cspB_isClopen (CompSplitPfD.cspD_comp_disj Xo c) Z) y.x y.x_over).eq
theorem idem_mem_secZ (Z : Comp Xo c) : idem Z ∈ secZ Xo c 0 :=
  ⟨cspB_rule_natural _ _, fun p t y y' h => by simp [idem, cspB_rule_bor _ _ p t y y' h]⟩
theorem evR_idem {Z : Comp Xo c} {S : Type} [CommRing S] [Algebra c.F S] {y : FrPt Xo c S} (h : LiesOn Z y)
    (ht : Tested y) : evR Xo c (idem Z) y = 1 := by
  rw [idem, cspB_evR _ _ y ht]
  refine cspB_idem_eq_of (cspB_idem_idem _ _ _ _) IsIdempotentElem.one fun q => ?_
  rw [cspB_idem_spec]
  exact iff_of_true (h q) ((Ideal.ne_top_iff_one _).1 q.isPrime.ne_top)
def algOn (Z : Comp Xo c) (T : CDVR) (ι : c.F →+* T.Fr) (y : IntFr Xo c T ι) : Prop :=
  algCls Xo c T ι y ∧ (letI := ι.toAlgebra; LiesOn Z y.1)
def valOn (Z : Comp Xo c) (la : HeightOneSpectrum (𝓞 c.F)) : Set (Rul Xo c → EReal) := valSet Xo c (algOn Z) la
theorem isVal_valOn {Z : Comp Xo c} {la : HeightOneSpectrum (𝓞 c.F)} {v : Rul Xo c → EReal} (hv : v ∈ valOn Z la) :
    IsVal la v := isVal_valSet la v hv
theorem val_idem {Z : Comp Xo c} {la : HeightOneSpectrum (𝓞 c.F)} {v : Rul Xo c → EReal} (hv : v ∈ valOn Z la) :
    v (idem Z) = 0 := by
  obtain ⟨⟨q, T, io, e, ho, y, hy, η, hη, rfl⟩, rfl⟩ := hv
  letI := io.toAlgebra
  show nval T.V e (evR Xo c (idem Z) y.1) = 0
  rw [evR_idem hy.2 y.2.1, nval_of_ne one_ne_zero]
  simp [vV]
section Horiz
variable {r : ℕ}
def horizGen {Ψ : Finset (E →+* ℂ)} (τ : Ψ) (x : Frame Ψ r) : ℂ := (mat x τ).det⁻¹
open Classical in

def modelFlat {Ψ : Finset (E →+* ℂ)} (r : ℕ) (τ : Ψ) : Wt Ψ r := fun τ' _ => if τ' = τ then -1 else 0
def IsHorizontal {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (Z : Comp Xo c) (τ : Psi H) (f : Rul Xo c) : Prop :=
  ∀ k, ∃ (hτ : relab c σ τ.1 ∈ (U.X k).Ψ) (a : ℂ), ∀ y, (⟨k, y⟩ : Σ k, Frame (U.X k).Ψ r) ∈ framesOn U Z →
    rdU U f k y = a * horizGen ⟨_, hτ⟩ y
end Horiz
section Norm
variable {r : ℕ} {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (x : ℝ)
theorem homN_zero (f : Rul Xo c) (z : Σ k, Frame (U.X k).Ψ r) : homN U x 0 f z = ‖rdU U f z.1 z.2‖ := by
  simp [homN, lieFacZ, ptN, Data.pnorm, modelWt]
theorem homN_smul (G : WTZ E) (a : c.F) (f : Rul Xo c) (z : Σ k, Frame (U.X k).Ψ r) :
    homN U x G (a • f) z = ‖σ a‖ * homN U x G f z := by
  unfold homN ptN
  rw [map_smulₛₗ]
  exact (congrArg _ (pnorm_smul _ _ (σ a) _ _)).trans (by ring)
theorem tested_of_homN_ne {G : WTZ E} {f : Rul Xo c} {z : Σ k, Frame (U.X k).Ψ r} (hz : z.2 ∈ (U.X z.1).dom)
    (h : homN U x G f z ≠ 0) : Tested (U.un z.1 ⟨z.2, hz⟩) := by
  by_contra ht
  apply h
  have : rdU U f z.1 z.2 = 0 := by
    simp only [rdU, LinearMap.coe_mk, AddHom.coe_mk, hz, dif_pos]
    exact cspB_evR_zero _ ht f
  simp [homN, ptN, Data.pnorm, this]
theorem homN_idem {Z : Comp Xo c} {z : Σ k, Frame (U.X k).Ψ r} (hz : z.2 ∈ (U.X z.1).dom)
    (h : LiesOn Z (U.un z.1 ⟨z.2, hz⟩)) (ht : Tested (U.un z.1 ⟨z.2, hz⟩)) : homN U x 0 (idem Z) z = 1 := by
  have : rdU U (idem Z) z.1 z.2 = 1 := by
    simp only [rdU, LinearMap.coe_mk, AddHom.coe_mk, hz, dif_pos]
    exact evR_idem (S := CAt σ) h ht
  rw [homN_zero, this, norm_one]
end Norm
theorem image_eq_singleton_iff {α β : Type*} {f : α → β} {s : Set α} {a : β} :
    f '' s = {a} ↔ s.Nonempty ∧ ∀ z ∈ s, f z = a := by
  rw [Set.eq_singleton_iff_nonempty_unique_mem, Set.image_nonempty, Set.forall_mem_image]
theorem smul_mul_inv_smul {K R : Type} [Field K] [CommRing R] [Algebra K R] {a : K} (ha : a ≠ 0) (f g : R) :
    a • f * a⁻¹ • g = f * g := by
  rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_smul]
theorem wtOf_add' (la la' : Weight Dw) : wtOf Dw (la + la') 0 = wtOf Dw la 0 + wtOf Dw la' 0 := wtOf_add la la' 0 0
theorem exOf_add' (la la' : Weight Dw) : exOf Dw (la + la') 0 = exOf Dw la 0 + exOf Dw la' 0 := exOf_add la la' 0 0
theorem exOf_zero : exOf Dw 0 0 = 0 := by
  funext i; rw [exOf, wtOf_zero]; cases i <;> rfl
theorem exOf_neg (la : Weight Dw) : exOf Dw (-la) 0 = -exOf Dw la 0 :=
  eq_neg_of_add_eq_zero_left (by rw [← exOf_add', neg_add_cancel, exOf_zero])
variable {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ)
def HasPts (Z : Comp Xo c) : Prop :=
  (∀ σ, (framesOn (U (goodOf c σ)) Z).Nonempty ∧ ∀ z ∈ framesOn (U (goodOf c σ)) Z,
    ∀ hz : z.2 ∈ ((U (goodOf c σ)).X z.1).dom, Tested ((U (goodOf c σ)).un z.1 ⟨z.2, hz⟩)) ∧
  ∀ w, (valOn Z w).Nonempty
structure ConstSec (Z : Comp Xo c) (la : Weight Dw) (δ : HeightOneSpectrum (𝓞 c.F) → ℝ) : Type where

  sig : Rul Xo c

  inv : Rul Xo c
  sig_mem : sig ∈ secZ Xo c (exOf Dw la 0)
  inv_mem : inv ∈ secZ Xo c (-exOf Dw la 0)
  idem_sig : idem Z * sig = sig
  idem_inv : idem Z * inv = inv
  mul_inv : sig * inv = idem Z

  cInf : (c.F →+* ℂ) → ℝ
  cInf_pos : ∀ σ, 0 < cInf σ
  norm_inf : ∀ σ, homN (U (goodOf c σ)) x (wtOf Dw la 0) sig '' framesOn (U (goodOf c σ)) Z = {cInf σ}

  rho_vw : HeightOneSpectrum (𝓞 c.F) → ℝ
  val_fin : ∀ w, (fun v : Rul Xo c → EReal => v sig) '' valOn Z w = {((δ w + rho_vw w : ℝ) : EReal)}
  finite_rho : (Function.support rho_vw).Finite
namespace ConstSec
variable {U x} {Z : Comp Xo c} {la la' : Weight Dw} {δ δ' : HeightOneSpectrum (𝓞 c.F) → ℝ}
section Basic
variable (s : ConstSec U x Z la δ)
theorem homN_eq {σ : c.F →+* ℂ} {z} (hz : z ∈ framesOn (U (goodOf c σ)) Z) :
    homN (U (goodOf c σ)) x (wtOf Dw la 0) s.sig z = s.cInf σ := (image_eq_singleton_iff.1 (s.norm_inf σ)).2 z hz
theorem val_eq {w} {v : Rul Xo c → EReal} (hv : v ∈ valOn Z w) : v s.sig = ((δ w + s.rho_vw w : ℝ) : EReal) :=
  (image_eq_singleton_iff.1 (s.val_fin w)).2 v hv
include s in

theorem hasPts : HasPts U Z :=
  ⟨fun σ => ⟨(image_eq_singleton_iff.1 (s.norm_inf σ)).1, fun _ hz hd =>
    tested_of_homN_ne _ x hd ((s.homN_eq hz).symm ▸ (s.cInf_pos σ).ne')⟩,
   fun w => (image_eq_singleton_iff.1 (s.val_fin w)).1⟩
theorem homN_mul_sig {G : WTZ E} (hG : Even G.2) (f : Rul Xo c) {σ : c.F →+* ℂ} {z}
    (hz : z ∈ framesOn (U (goodOf c σ)) Z) :
    homN (U (goodOf c σ)) x (G + wtOf Dw la 0) (f * s.sig) z = homN (U (goodOf c σ)) x G f z * s.cInf σ := by
  rw [homN_mul _ x hG (even_wtOf _ _) _ _ _ hz.1, s.homN_eq hz]
theorem val_mul_sig (f : Rul Xo c) {w} {v : Rul Xo c → EReal} (hv : v ∈ valOn Z w) :
    v (f * s.sig) = v f + ((δ w + s.rho_vw w : ℝ) : EReal) := by
  rw [(isVal_valOn hv).mul, s.val_eq hv]
def cFin (w : HeightOneSpectrum (𝓞 c.F)) : ℝ := (Ideal.absNorm w.asIdeal : ℝ) ^ (-s.rho_vw w)
def deg : ℝ := lineDeg s.cInf s.rho_vw
end Basic
def copy (s : ConstSec U x Z la δ) (h : la = la') (h' : δ = δ') : ConstSec U x Z la' δ' :=
  { s with
    sig_mem := h ▸ s.sig_mem, inv_mem := h ▸ s.inv_mem, norm_inf := h ▸ s.norm_inf, val_fin := h' ▸ s.val_fin }
variable (x) in

def one (h : HasPts U Z) : ConstSec U x Z 0 0 where
  sig := idem Z
  inv := idem Z
  sig_mem := exOf_zero (Dw := Dw) ▸ idem_mem_secZ Z
  inv_mem := by rw [exOf_zero, neg_zero]; exact idem_mem_secZ Z
  idem_sig := idem_mul_idem Z
  idem_inv := idem_mul_idem Z
  mul_inv := idem_mul_idem Z
  cInf := 1
  cInf_pos _ := one_pos
  norm_inf σ := image_eq_singleton_iff.2 ⟨(h.1 σ).1, fun z hz => by
    rw [wtOf_zero]; exact homN_idem _ x hz.1 hz.2 ((h.1 σ).2 z hz _)⟩
  rho_vw := 0
  val_fin w := image_eq_singleton_iff.2 ⟨h.2 w, fun v hv => by simp [val_idem hv]⟩
  finite_rho := by simp
def smul (a : c.F) (ha : a ≠ 0) (s : ConstSec U x Z la δ) : ConstSec U x Z la δ where
  sig := a • s.sig
  inv := a⁻¹ • s.inv
  sig_mem := Submodule.smul_mem _ _ s.sig_mem
  inv_mem := Submodule.smul_mem _ _ s.inv_mem
  idem_sig := by rw [mul_smul_comm, s.idem_sig]
  idem_inv := by rw [mul_smul_comm, s.idem_inv]
  mul_inv := (smul_mul_inv_smul ha _ _).trans s.mul_inv
  cInf := (fun σ => ‖σ a‖) * s.cInf
  cInf_pos σ := mul_pos (norm_pos_iff.2 ((map_ne_zero σ).2 ha)) (s.cInf_pos σ)
  norm_inf σ := image_eq_singleton_iff.2 ⟨(s.hasPts.1 σ).1, fun z hz => by
    rw [homN_smul, s.homN_eq hz, norm_goodOf]; rfl⟩
  rho_vw := (fun w => (vAdd w a : ℝ)) + s.rho_vw
  val_fin w := image_eq_singleton_iff.2 ⟨s.hasPts.2 w, fun v hv => by
    rw [(isVal_valOn hv).smul _ _ ha, s.val_eq hv, ← EReal.coe_add, add_left_comm]; rfl⟩
  finite_rho := ((finite_vAdd ha).union s.finite_rho).subset (Function.support_add _ _)
def mul (s : ConstSec U x Z la δ) (t : ConstSec U x Z la' δ') : ConstSec U x Z (la + la') (δ + δ') where
  sig := s.sig * t.sig
  inv := s.inv * t.inv
  sig_mem := exOf_add' la la' ▸ mul_mem_secZ s.sig_mem t.sig_mem
  inv_mem := by rw [exOf_add', neg_add]; exact mul_mem_secZ s.inv_mem t.inv_mem
  idem_sig := by rw [← mul_assoc, s.idem_sig]
  idem_inv := by rw [← mul_assoc, s.idem_inv]
  mul_inv := by rw [mul_mul_mul_comm, s.mul_inv, t.mul_inv, idem_mul_idem]
  cInf := s.cInf * t.cInf
  cInf_pos σ := mul_pos (s.cInf_pos σ) (t.cInf_pos σ)
  norm_inf σ := image_eq_singleton_iff.2 ⟨(s.hasPts.1 σ).1, fun z hz => by
    rw [wtOf_add', t.homN_mul_sig (even_wtOf _ _) _ hz, s.homN_eq hz]; rfl⟩
  rho_vw := s.rho_vw + t.rho_vw
  val_fin w := image_eq_singleton_iff.2 ⟨s.hasPts.2 w, fun v hv => by
    rw [t.val_mul_sig _ hv, s.val_eq hv, ← EReal.coe_add, add_add_add_comm]; rfl⟩
  finite_rho := (s.finite_rho.union t.finite_rho).subset (Function.support_add _ _)
def symm (s : ConstSec U x Z la δ) : ConstSec U x Z (-la) (-δ) where
  sig := s.inv
  inv := s.sig
  sig_mem := exOf_neg la ▸ s.inv_mem
  inv_mem := by rw [exOf_neg, neg_neg]; exact s.sig_mem
  idem_sig := s.idem_inv
  idem_inv := s.idem_sig
  mul_inv := by rw [mul_comm, s.mul_inv]
  cInf := s.cInf⁻¹
  cInf_pos σ := inv_pos.2 (s.cInf_pos σ)
  norm_inf σ := image_eq_singleton_iff.2 ⟨(s.hasPts.1 σ).1, fun z hz => by
    have h := s.homN_mul_sig (even_wtOf (-la) 0) s.inv hz
    rw [← wtOf_add', neg_add_cancel, wtOf_zero, mul_comm s.inv, s.mul_inv,
      homN_idem _ x hz.1 hz.2 ((s.hasPts.1 σ).2 z hz _)] at h
    exact eq_inv_of_mul_eq_one_left h.symm⟩
  rho_vw := -s.rho_vw
  val_fin w := image_eq_singleton_iff.2 ⟨s.hasPts.2 w, fun v hv => by
    have h := s.val_mul_sig s.inv hv
    rw [mul_comm s.inv, s.mul_inv, val_idem hv] at h
    have hb := (isVal_valOn hv).ne_bot s.inv
    have ht : v s.inv ≠ ⊤ := fun h' => by rw [h', EReal.top_add_coe] at h; exact EReal.zero_ne_top h
    show v s.inv = _
    lift v s.inv to ℝ using ⟨ht, hb⟩ with b
    rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h
    rw [EReal.coe_eq_coe_iff, Pi.neg_apply, Pi.neg_apply]
    linarith⟩
  finite_rho := by simpa using s.finite_rho
def relat (s : ConstSec U x Z la δ) (δ' : HeightOneSpectrum (𝓞 c.F) → ℝ) (h : (Function.support (δ - δ')).Finite) :
    ConstSec U x Z la δ' :=
  { s with
    rho_vw := (δ - δ') + s.rho_vw
    val_fin := fun w => (s.val_fin w).trans (by simp only [Pi.add_apply, Pi.sub_apply]; congr 2; ring)
    finite_rho := (h.union s.finite_rho).subset (Function.support_add _ _) }
theorem deg_one (h : HasPts U Z) : (one x h).deg = 0 := lineDeg_one
theorem deg_mul (s : ConstSec U x Z la δ) (t : ConstSec U x Z la' δ') : (s.mul t).deg = s.deg + t.deg :=
  lineDeg_mul s.cInf_pos t.cInf_pos s.finite_rho t.finite_rho
theorem deg_relat (s : ConstSec U x Z la δ) (δ' : HeightOneSpectrum (𝓞 c.F) → ℝ)
    (h : (Function.support (δ - δ')).Finite) : (s.relat δ' h).deg = s.deg + ∑ᶠ w, (δ w - δ' w) * lw c.F w := by
  have := lineDeg_mul (r := 1) (fun _ => one_pos) s.cInf_pos h s.finite_rho
  rw [one_mul] at this
  refine this.trans ?_
  simp [lineDeg, deg, add_comm]
section Prod
variable {ι : Type} {lb : ι → Weight Dw} {ε : ι → HeightOneSpectrum (𝓞 c.F) → ℝ}
theorem exists_prod (h : HasPts U Z) (T : Finset ι) (s : ∀ i, ConstSec U x Z (lb i) (ε i)) :
    ∃ t : ConstSec U x Z (∑ i ∈ T, lb i) (∑ i ∈ T, ε i), t.sig = idem Z * ∏ i ∈ T, (s i).sig ∧
      t.inv = idem Z * ∏ i ∈ T, (s i).inv ∧ t.cInf = ∏ i ∈ T, (s i).cInf ∧ t.rho_vw = ∑ i ∈ T, (s i).rho_vw ∧
      t.deg = ∑ i ∈ T, (s i).deg := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨one x h, by simp [one], by simp [one], rfl, rfl, deg_one h⟩
  | cons i T hi ih =>
    obtain ⟨t, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨((s i).mul t).copy (Finset.sum_cons hi).symm (Finset.sum_cons hi).symm, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.prod_cons, mul_left_comm, ← h1]; rfl
    · rw [Finset.prod_cons, mul_left_comm, ← h2]; rfl
    · rw [Finset.prod_cons, ← h3]; rfl
    · exact (congrArg ((s i).rho_vw + ·) h4).trans (Finset.sum_cons (f := fun i => (s i).rho_vw) hi).symm
    · exact (deg_mul _ _).trans ((congrArg ((s i).deg + ·) h5).trans
        (Finset.sum_cons (f := fun i => (s i).deg) hi).symm)
def prod (h : HasPts U Z) (T : Finset ι) (s : ∀ i, ConstSec U x Z (lb i) (ε i)) :
    ConstSec U x Z (∑ i ∈ T, lb i) (∑ i ∈ T, ε i) := (exists_prod h T s).choose
end Prod
theorem sum_range_toNat {A : Type} [AddCommGroup A] (a : A) (n : ℤ) :
    ∑ _i ∈ Finset.range n.toNat, a + ∑ _i ∈ Finset.range (-n).toNat, -a = n • a := by
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range, smul_neg, ← sub_eq_add_neg,
    ← natCast_zsmul, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]
def zpow (s : ConstSec U x Z la δ) (n : ℤ) : ConstSec U x Z (n • la) (n • δ) :=
  ((prod s.hasPts (Finset.range n.toNat) fun _ => s).mul
    (prod s.hasPts (Finset.range (-n).toNat) fun _ => s.symm)).copy (sum_range_toNat la n) (sum_range_toNat δ n)
end ConstSec
abbrev FlatSec (Z : Comp Xo c) (τ : Psi H) : Type := ConstSec U x Z (flatWt Dw τ) (flDefect_vw Dw c τ)
namespace FlatSec
variable {U x} {Z : Comp Xo c}
def toFrame {τ : Psi H} (s : FlatSec U x Z τ) : ConstSec U x Z (flatWt Dw τ) 0 :=
  s.relat 0 (by simpa using finite_flDefect_vw τ)
def shift (h : HasPts U Z) (s : ∀ τ, FlatSec U x Z τ) (w : Psi H → ℤ) :
    ConstSec U x Z (parWt Dw w) (∑ τ, (-w τ) • flDefect_vw Dw c τ) :=
  (ConstSec.prod h Finset.univ fun τ => (s τ).zpow (-w τ)).copy (parWt_eq_sum w).symm rfl
end FlatSec
open Classical in

def degFlat (Z : Comp Xo c) (τ : Psi H) : ℝ := if h : Nonempty (FlatSec U x Z τ) then h.some.deg else 0
def c1 (τ : Psi H) : ℝ := -(∑ᶠ Z : Comp Xo c, degFlat U x Z τ) / (Nat.card (Comp Xo c) : ℝ)
def FlatExistsAt (a : ℝ) : Prop :=
  ∀ (Z : Comp Xo c) (τ : Psi H), Nonempty (FlatSec U x Z τ) ∧ ∀ s : FlatSec U x Z τ, s.deg = -a
def FlatExists : Prop := ∃ a, FlatExistsAt U x a
def flatDegVal (Dw : Datum H) (logOm : ℝ) : ℝ :=
  ((Dw.p : ℝ) - Dw.q) / 2 * logOm + Dw.q * (Real.log H.d - lrd E)
def FlatDegree (logOm : ℝ) : Prop := FlatExistsAt U x (-flatDegVal Dw logOm)
variable {U x}
example (hq : Dw.q = 0) (τ : Psi H) : flDefect_vw Dw c τ = 0 := by
  funext w; simp [flDefect_vw, hq]
example {Z : Comp Xo c} {la : Weight Dw} (s : ConstSec U x Z la 0) (w : HeightOneSpectrum (𝓞 c.F))
    (h : (Function.support (0 - fun v => open Classical in if v = w then (1 : ℝ) else 0)).Finite) :
    (s.relat _ h).deg = s.deg - lw c.F w := by
  rw [ConstSec.deg_relat, finsum_eq_single _ w fun v hv => by simp [hv]]
  simp [sub_eq_add_neg]
end GlobalTheory.FlatLine


