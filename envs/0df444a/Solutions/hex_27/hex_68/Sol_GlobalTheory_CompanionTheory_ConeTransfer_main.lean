-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeTransfer.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:30:47.939694+00:00
-- url     : https://prove2.me/submissions/94327250-9c9c-459b-a64b-1aa82be51d0f

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_04.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartRestrictPullBijective
import Definitions.hex_e5.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningFiltrationIsFil
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentativeRestrict
import Definitions.hex_b9.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCupListRepresentative
import Definitions.hex_9d.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitLogRepresentativeCompat
import Definitions.hex_a8.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCochainExtendOfSurjective
import Definitions.hex_1f.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopRepresentativeAdd
import Definitions.hex_2a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueTopGradedRep
import Definitions.hex_96.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopGradedRepRestrict
import Definitions.hex_b8.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopGradedRepDerivationCompat
import Definitions.hex_a4.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopGradedRepOpenCompat
import Definitions.hex_75.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectiveChartAffineCoords
import Theorems.hex_df.hex_9e.Thm_GlobalTheory_CompanionTheory_ConeTransfer_resKS_eq
import Theorems.hex_f1.hex_95.Thm_GlobalTheory_CompanionTheory_ConeTransfer_isUnit_of_mk
import Theorems.hex_38.hex_3b.Thm_GlobalTheory_CompanionTheory_ConeTransfer_dlog_cocycle
import Theorems.hex_9c.hex_9b.Thm_GlobalTheory_CompanionTheory_ConeTransfer_dlog_mem
import Theorems.hex_bc.hex_fa.Thm_GlobalTheory_CompanionTheory_ConeTransfer_rep_uniqueU
import Theorems.hex_a0.hex_47.Thm_GlobalTheory_CompanionTheory_ConeTransfer_glue
import Theorems.hex_58.hex_d4.Thm_GlobalTheory_CompanionTheory_ConeTransfer_glue_res
import Theorems.hex_47.hex_e4.Thm_P2M_GlobalTheory_CompanionTheory_ConeTransfer_rep_add__168970a65c25
import Theorems.hex_e7.hex_a6.Thm_GlobalTheory_CompanionTheory_ConeTransfer_rep_sum
import Theorems.hex_32.hex_78.Thm_GlobalTheory_CompanionTheory_ConeTransfer_rep_zero_xdt
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_f4.hex_11.Thm_CrystallineSemistableComparison_Pb_capS_univ_le
import Theorems.hex_59.hex_ef.Thm_CrystallineSemistableComparison_Pb_ks_in
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d
import Theorems.hex_81.hex_87.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_unique
import Theorems.hex_23.hex_ee.Thm_GlobalTheory_CompanionTheory_ConeLRestr_main
import Theorems.hex_66.hex_7a.Thm_GlobalTheory_CompanionTheory_ConeLdlog_main
import Theorems.hex_ef.hex_95.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_rep_sum
import Theorems.hex_e8.hex_af.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemLoc_main
import Theorems.hex_fb.hex_76.Thm_GlobalTheory_CompanionTheory_ConeLocal_DerivExt_main
import Theorems.hex_c1.hex_c4.Thm_GlobalTheory_CompanionTheory_ConeLocal_DlogApprox_main
import Theorems.hex_c3.hex_eb.Thm_GlobalTheory_CompanionTheory_ConeLocal_LExact_main
import Theorems.hex_ab.hex_1e.Thm_GlobalTheory_CompanionTheory_ConeLocal_XdtAdd_mk_liftV
import Theorems.hex_33.hex_35.Thm_GlobalTheory_CompanionTheory_ConeLocal_cup_resQ
import Theorems.hex_00.hex_72.Thm_GlobalTheory_CompanionTheory_ConeLocal_main
import Theorems.hex_43.hex_52.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_exists
import Theorems.hex_35.hex_db.Thm_GlobalTheory_CompanionTheory_ConeRepCup_exists_rep
import Theorems.hex_80.hex_35.Thm_GlobalTheory_CompanionTheory_ConeRepExact_Rp_unique
import Theorems.hex_63.hex_6f.Thm_GlobalTheory_CompanionTheory_ConeRepExact_exact_lift
import Theorems.hex_bc.hex_71.Thm_GlobalTheory_CompanionTheory_ConeRep_rep_resB
import Theorems.hex_f1.hex_1e.Thm_GlobalTheory_CompanionTheory_ConeTopChart_mk_liftV
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_CompanionTheory_ConeTopChart_top_chart
import Theorems.hex_e8.hex_41.Thm_GlobalTheory_CompanionTheory_ConeZarCap_main
import Theorems.hex_74.hex_f2.Thm_GlobalTheory_CompanionTheory_ConeZcls_main
import Theorems.hex_b3.hex_fd.Thm_GlobalTheory_CompanionTheory_CoordRes_main
import Theorems.hex_04.hex_db.Thm_GlobalTheory_CompanionTheory_DPFil_isFil_sFil
import Theorems.hex_0e.hex_e1.Thm_GlobalTheory_CompanionTheory_DPFil_isFil_thFil
import Theorems.hex_38.hex_07.Thm_GlobalTheory_CompanionTheory_LocGrStep_main
import Theorems.hex_f4.hex_86.Thm_GlobalTheory_CompanionTheory_LocGrStep_rep_sum
import Theorems.hex_0a.hex_75.Thm_GlobalTheory_CompanionTheory_RepLifts_lift_compat
import Theorems.hex_9c.hex_bc.Thm_GlobalTheory_CompanionTheory_RepLifts_main
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Published_GrothendieckMessing_LiftHom_unique
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeTransfer
set_option maxHeartbeats 1600000
namespace GlobalTheory.CompanionTheory.ConeTransfer
theorem _root_.solution : KH.LocGr → KH.PolyTf → KH.GrAff →
    ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (n : ℕ)
    [SmoothOfRelativeDimension (n + 1) q] {N : ℕ} (i : X ⟶ PSpace K N) (y : Fin (n + 2) → MvPolynomial (Fin (N + 1)) K),
    (∀ S : Finset (Fin (n + 2)), S.Nonempty → IsAffineOpen (⨅ k ∈ S, uy i y k)) →
    ∀ (V : X.Opens) (hV : ∀ S : Finset (Fin (n + 2)), V ≤ ⨅ k ∈ S, uy i y k) (c : Coord q V (n + 1)),
    letI := (strV q V).toAlgebra
    ∀ (D : Fin (n + 1) → Derivation K Γ(X, V) Γ(X, V)), (∀ k j, D k (c.t j) = if k = j then 1 else 0) →
    ∀ (g : Fin (n + 1) → Γ(X, ⨅ k ∈ Finset.univ, uy i y k)), (∀ k, IsUnit (g k)) →
    ∀ (ĝ : Fin (n + 1) → ∀ T : (capS (wK q i y (n + 2)) Finset.univ).FullSubcategory, T.obj.B),
    (∀ k T (h : InU (⨅ k ∈ Finset.univ, uy i y k) T.obj), Ideal.Quotient.mk _ (ĝ k T) = ev T.obj h (g k)) →
    ∀ (c0 : HU (gr (Φ := thP (smFun X q)) (thFil (smFun X q)) ((n : ℤ) + 1)) (capS (wK q i y (n + 2)) Finset.univ) (n + 1)),
    Rep ((thFil (smFun X q) ((n : ℤ) + 1)).res (capS (wK q i y (n + 2)) Finset.univ).ι)
      ((thFil (smFun X q) ((n : ℤ) + 1 + 1)).res (capS (wK q i y (n + 2)) Finset.univ).ι)
      (cupListC ((capS (wK q i y (n + 2)) Finset.univ).ι ⋙ thA (smFun X q)) fun k =>
        dlogC (capS (wK q i y (n + 2)) Finset.univ) (n + 2) (ĝ k)) c0 →
    ∀ (ω : ∀ j, HU (gr (Φ := thP (smFun X q)) (thFil (smFun X q)) ((n : ℤ) + 1))
        (capS (wK q i y (n + 2)) (Finset.univ.erase j)) (n + 1))
      (f : CH.Cn (CH.modF ((capS (wK q i y (n + 2)) Finset.univ).ι ⋙ thA (smFun X q))) n),
    (∀ σ, f σ ∈ (thFil (smFun X q) n).S _) → (∀ σ, CH.d _ n f σ ∈ (thFil (smFun X q) ((n : ℤ) + 1)).S _) →
    Rep ((thFil (smFun X q) ((n : ℤ) + 1)).res (capS (wK q i y (n + 2)) Finset.univ).ι)
      ((thFil (smFun X q) ((n : ℤ) + 1 + 1)).res (capS (wK q i y (n + 2)) Finset.univ).ι) (CH.d _ n f)
      (c0 - ∑ j, ((resU (gr (Φ := thP (smFun X q)) (thFil (smFun X q)) ((n : ℤ) + 1))
        (capS_univ_le (wK q i y (n + 2)) (Finset.univ.erase j))).pull (n + 1)) (ω j)) →
    ∃ (x : Fin (n + 2) → Γ(X, V)) (η : Fin (n + 1) → Γ(X, V)),
      (∀ j, x j ∈ jacSpan (hV (Finset.univ.erase j)) (RingHom.id _) (fun k => D k) id) ∧
      (∀ k, η k ∈ jacSpan (hV Finset.univ) (RingHom.id _) (fun k => D k) (Fin.succAbove k)) ∧
      (Ring.inverse (∏ k, rs (hV Finset.univ) (g k)) * (Matrix.of fun k l => D k (rs (hV Finset.univ) (g l))).det =
          ∑ j, x j + ∑ k : Fin (n + 1), (-1 : Γ(X, V)) ^ (k : ℕ) * D k (η k) ∨
        -(Ring.inverse (∏ k, rs (hV Finset.univ) (g k)) * (Matrix.of fun k l => D k (rs (hV Finset.univ) (g l))).det) =
          ∑ j, x j + ∑ k : Fin (n + 1), (-1 : Γ(X, V)) ^ (k : ℕ) * D k (η k)) := by
  intro hLG hPT hGA K _ _ X q n _ N i y haff V hV c D hD g hg ĝ hĝ c0 hc0 ω f hf hdf hrep
  have hun : (Finset.univ : Finset (Fin (n + 2))).Nonempty := Finset.univ_nonempty
  have her : ∀ j : Fin (n + 2), (Finset.univ.erase j).Nonempty := fun j => by
    refine ⟨if j = 0 then 1 else 0, ?_⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    split_ifs with h
    · subst h; exact (Fin.zero_ne_one).symm
    · exact fun e => h e.symm
  obtain ⟨h1, hb1⟩ := GlobalTheory.CompanionTheory.ConeZarCap.main q i y (n + 2) Finset.univ hun ((n : ℤ) + 1) ((n : ℤ) + 1 + 1) (n + 1)
  obtain ⟨h1', hb0⟩ := GlobalTheory.CompanionTheory.ConeZarCap.main q i y (n + 2) Finset.univ hun (n : ℤ) ((n : ℤ) + 1) n
  have hj := fun j : Fin (n + 2) => GlobalTheory.CompanionTheory.ConeZarCap.main q i y (n + 2) (Finset.univ.erase j) (her j) ((n : ℤ) + 1) ((n : ℤ) + 1 + 1) (n + 1)
  choose hjl hjb using hj
  have hle : ∀ j : Fin (n + 2), (⨅ k ∈ Finset.univ, uy i y k) ≤ (⨅ k ∈ Finset.univ.erase j, uy i y k) :=
    fun j => le_iInf₂ fun k _ => iInf₂_le k (Finset.mem_univ k)

  have hlift : ∀ k (T : (KS q (n + 2) {⨅ k ∈ Finset.univ, uy i y k}).FullSubcategory),
      Ideal.Quotient.mk T.obj.J (liftV T.obj (ks_in q (n + 2) _ T.obj T.property) (g k)) = ev T.obj (ks_in q (n + 2) _ T.obj T.property) (g k) :=
    fun k T => GlobalTheory.CompanionTheory.ConeLocal.XdtAdd.mk_liftV T.obj _ (g k)
  have hunit : ∀ k (T : (KS q (n + 2) {⨅ k ∈ Finset.univ, uy i y k}).FullSubcategory),
      IsUnit (liftV T.obj (ks_in q (n + 2) _ T.obj T.property) (g k)) := fun k T =>
    isUnit_of_mk T.obj _ ((hlift k T).symm ▸ (hg k).map (ev T.obj (ks_in q (n + 2) _ T.obj T.property)))
  have hcomp := fun k => GlobalTheory.CompanionTheory.RepLifts.lift_compat (Q := KS q (n + 2) {⨅ k ∈ Finset.univ, uy i y k})
    (ks_in q (n + 2) _) (g k) (fun T => liftV T.obj (ks_in q (n + 2) _ T.obj T.property) (g k)) (hlift k)
  obtain ⟨c', hc'⟩ : ∃ c' : HQ (KS q (n + 2) {(⨅ k ∈ Finset.univ, uy i y k)}) ((n : ℤ) + 1) ((n : ℤ) + 1 + 1) (n + 1), Rep (sFil (KS q (n + 2) {(⨅ k ∈ Finset.univ, uy i y k)}) ((n : ℤ) + 1)) (sFil (KS q (n + 2) {(⨅ k ∈ Finset.univ, uy i y k)}) ((n : ℤ) + 1 + 1))
      (cupListC (sP (KS q (n + 2) {(⨅ k ∈ Finset.univ, uy i y k)})).A fun k => dlogC _ (n + 2) fun T => liftV T.obj (ks_in q (n + 2) _ T.obj T.property) (g k)) c' := GlobalTheory.CompanionTheory.ConeRepCup.exists_rep (sP (KS q (n + 2) {⨅ k ∈ Finset.univ, uy i y k}))
    (sFil (KS q (n + 2) {⨅ k ∈ Finset.univ, uy i y k})) (GlobalTheory.CompanionTheory.DPFil.isFil_sFil _) (m := n + 1)
    (fun k => dlogC _ (n + 2) fun T => liftV T.obj (ks_in q (n + 2) _ T.obj T.property) (g k))
    (fun k => dlog_cocycle (n + 2) (fun T => T.property.1.1) _ (hunit k) (hcomp k))
    (fun k σ => dlog_mem (n + 2) _ (hunit k) (hcomp k) σ)
  have r1 := GlobalTheory.CompanionTheory.ConeRep.rep_resB (thA (smFun X q)) (thFil (smFun X q) ((n : ℤ) + 1)) (thFil (smFun X q) ((n : ℤ) + 1 + 1)) h1 _ c' hc'
  let ĝ2 : Fin (n + 1) → ∀ T : (capS (wK q i y (n + 2)) Finset.univ).FullSubcategory, T.obj.B :=
    fun k T => liftV T.obj (ks_in q (n + 2) _ T.obj (h1 _ T.property)) (g k)
  have e1 : resB (thA (smFun X q)) h1 (cupListC (sP (KS q (n + 2) {(⨅ k ∈ Finset.univ, uy i y k)})).A fun k => dlogC _ (n + 2) fun T => liftV T.obj (ks_in q (n + 2) _ T.obj T.property) (g k)) =
      cupListC (sP (capS (wK q i y (n + 2)) Finset.univ)).A fun k => dlogC (capS (wK q i y (n + 2)) Finset.univ) (n + 2) (ĝ2 k) :=
    GlobalTheory.CompanionTheory.ConeLocal.cup_resQ h1 _
  rw [e1] at r1
  have hρ : Rep (sFil (capS (wK q i y (n + 2)) Finset.univ) ((n : ℤ) + 1)) (sFil (capS (wK q i y (n + 2)) Finset.univ) ((n : ℤ) + 1 + 1)) (cupListC (sP (capS (wK q i y (n + 2)) Finset.univ)).A fun k => dlogC (capS (wK q i y (n + 2)) Finset.univ) (n + 2) (ĝ2 k)) c0 := GlobalTheory.CompanionTheory.RepLifts.main (capS (wK q i y (n + 2)) Finset.univ) (n + 2) (fun T hT => (h1 T hT).1.1) ĝ ĝ2
    (fun k T => isUnit_of_mk T.obj _ ((hĝ k T (ks_in q (n + 2) _ T.obj (h1 _ T.property))).symm ▸
      (hg k).map (ev T.obj (ks_in q (n + 2) _ T.obj (h1 _ T.property)))))
    (fun k => GlobalTheory.CompanionTheory.RepLifts.lift_compat (Q := (capS (wK q i y (n + 2)) Finset.univ)) (fun T hT => ks_in q (n + 2) _ T (h1 _ hT)) (g k) (ĝ k)
      (fun T => hĝ k T _))
    (fun k T => Ideal.Quotient.eq.1 ((hĝ k T (ks_in q (n + 2) _ T.obj (h1 _ T.property))).trans
      (GlobalTheory.CompanionTheory.ConeLocal.XdtAdd.mk_liftV T.obj _ (g k)).symm))
    c0 hc0
  have e0 : c0 = (resU (sq (thFil (smFun X q) ((n : ℤ) + 1)) (thFil (smFun X q) ((n : ℤ) + 1 + 1))) h1).pull (n + 1) c' := rep_uniqueU (thA (smFun X q)) (thFil (smFun X q) ((n : ℤ) + 1)) (thFil (smFun X q) ((n : ℤ) + 1 + 1)) (capS (wK q i y (n + 2)) Finset.univ) _ _ _ hρ r1

  have hω : ∀ j, ∃ w, (resU (sq (thFil (smFun X q) ((n : ℤ) + 1)) (thFil (smFun X q) ((n : ℤ) + 1 + 1))) (hjl j)).pull (n + 1) w = ω j := fun j => (hjb j).2 (ω j)
  choose ω' hω' using hω
  obtain ⟨f', hf'1, hf'2, hf'3⟩ := GlobalTheory.CompanionTheory.ConeRepExact.exact_lift (thP (smFun X q)) (thFil (smFun X q)) (GlobalTheory.CompanionTheory.DPFil.isFil_thFil _) h1 n hb0.2 f hf hdf
  obtain ⟨xf, hxf⟩ := GlobalTheory.CompanionTheory.ConeLocal.rep_exists (a := sFil (KS q (n + 2) {(⨅ k ∈ Finset.univ, uy i y k)}) ((n : ℤ) + 1)) (b := sFil (KS q (n + 2) {(⨅ k ∈ Finset.univ, uy i y k)}) ((n : ℤ) + 1 + 1))
    (CH.d _ n f') hf'2 (fun σ => by rw [CH.d_d]; exact zero_mem _)
  have e2 := hf'3 _ xf hrep hxf

  have t1 : Function.Injective ((resU (gr (Φ := thP (smFun X q)) (thFil (smFun X q)) ((n : ℤ) + 1)) h1).pull (n + 1)) := hb1.1
  have t2 : ∀ j, (resU (gr (Φ := thP (smFun X q)) (thFil (smFun X q)) ((n : ℤ) + 1)) (hjl j)).pull (n + 1) (ω' j) = ω j := hω'
  have t3 : c0 = (resU (gr (Φ := thP (smFun X q)) (thFil (smFun X q)) ((n : ℤ) + 1)) h1).pull (n + 1) c' := e0
  have t4 : c0 - ∑ j, (resU (gr (Φ := thP (smFun X q)) (thFil (smFun X q)) ((n : ℤ) + 1)) (capS_univ_le (wK q i y (n + 2)) (Finset.univ.erase j))).pull (n + 1) (ω j) = (resU (gr (Φ := thP (smFun X q)) (thFil (smFun X q)) ((n : ℤ) + 1)) h1).pull (n + 1) xf := e2
  have e3 := glue (gr (Φ := thP (smFun X q)) (thFil (smFun X q)) ((n : ℤ) + 1)) (fun j : Fin (n + 2) => KS q (n + 2) {⨅ k ∈ Finset.univ.erase j, uy i y k})
    (fun j : Fin (n + 2) => capS (wK q i y (n + 2)) (Finset.univ.erase j)) h1 (fun j => ks_le q (n + 2) (hle j)) hjl
    (fun j => capS_univ_le (wK q i y (n + 2)) (Finset.univ.erase j)) (n + 1) t1 c0 c' xf ω' ω t2 t3 t4

  have hUaff := haff _ hun
  have hd := GlobalTheory.CompanionTheory.ConeLdlog.main hLG hPT hGA q n (n + 2) (by omega) V _ (hV Finset.univ) hUaff c D hD g hg
    (fun k T => liftV T.obj (ks_in q (n + 2) _ T.obj T.property) (g k)) hlift c' hc'
  have hr := fun j : Fin (n + 2) => GlobalTheory.CompanionTheory.ConeLRestr.main hLG hPT hGA q n (n + 2) (by omega) V _ (hV (Finset.univ.erase j)) (haff _ (her j)) c D hD (ω' j)
  choose x hx hxr using hr
  obtain ⟨η, hη, hηr⟩ := GlobalTheory.CompanionTheory.ConeLocal.LExact.main hLG hPT hGA q n (n + 2) (by omega) V _ (hV Finset.univ) hUaff c D hD f' hf'1 hf'2 xf hxf
  have e4 : resKS q (n + 2) (hV Finset.univ) _ _ _ c' =
      ∑ j, resKS q (n + 2) (hV (Finset.univ.erase j)) _ _ _ (ω' j) + resKS q (n + 2) (hV Finset.univ) _ _ _ xf := by
    rw [resKS_eq, resKS_eq, Finset.sum_congr rfl fun j _ => resKS_eq q (n + 2) (hV (Finset.univ.erase j)) _ _ _ (ω' j)]
    exact glue_res (sq (thFil (smFun X q) ((n : ℤ) + 1)) (thFil (smFun X q) ((n : ℤ) + 1 + 1))) (fun j : Fin (n + 2) => KS q (n + 2) {⨅ k ∈ Finset.univ.erase j, uy i y k}) (ks_le q (n + 2) (hV Finset.univ))
      (fun j => ks_le q (n + 2) (hle j)) (fun j => ks_le q (n + 2) (hV (Finset.univ.erase j))) (n + 1) c' xf ω' e3
  have hsum := rep_add' (n + 2) n V c.t _ _ _ _
    (rep_sum (n + 2) n V c.t (rep_zero_xdt hLG hPT hGA q n (n + 2) (by omega) V c) Finset.univ x _ hxr) hηr
  rw [← e4] at hsum
  refine ⟨x, η, hx, hη, ?_⟩
  rcases hd with hd | hd
  · exact Or.inl ((GlobalTheory.CompanionTheory.ConeTopChart.top_chart hLG hPT hGA q n (n + 2) (by omega) V c _).unique hd hsum)
  · exact Or.inr ((GlobalTheory.CompanionTheory.ConeTopChart.top_chart hLG hPT hGA q n (n + 2) (by omega) V c _).unique hd hsum)
end GlobalTheory.CompanionTheory.ConeTransfer
