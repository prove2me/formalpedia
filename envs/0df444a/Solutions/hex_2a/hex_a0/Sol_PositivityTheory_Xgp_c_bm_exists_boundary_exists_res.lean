-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_boundary.exists_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:39:02.093144+00:00
-- url     : https://prove2.me/submissions/fc94d648-e264-4fac-bc1d-a341efc33d1d

import Mathlib
import Definitions.hex_00.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncModelEmbeddedLogResolution
import Definitions.hex_95.hex_12.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlkDegLeTotalDegree
import Definitions.hex_f5.hex_22.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_HoloOnLocMono
import Definitions.hex_f1.hex_34.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_EvalFam
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ac.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_ChartInv_isOpen_alt_bis
import Theorems.hex_7f.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Top_isOpen_alt_bis
import Theorems.hex_97.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_eval_lift
import Theorems.hex_78.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_isUnit_algebraMap_locRing
import Theorems.hex_5e.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_not_mem_conePts_top
import Theorems.hex_de.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_sameOrbit_trans
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_f0.hex_98.Thm_GlobalTheory_T_snc_resolution_boundary_normal_crossing
import Theorems.hex_43.hex_46.Thm_GlobalTheory_T_snc_resolution_compact_embedded
import Theorems.hex_25.hex_25.Thm_GlobalTheory_T_snc_resolution_cover_and_cone
import Theorems.hex_55.hex_a7.Thm_GlobalTheory_T_snc_resolution_local_chart_polynomial
import Theorems.hex_b3.hex_f5.Thm_GlobalTheory_T_snc_resolution_regular_local_ring
import Theorems.hex_57.hex_93.Thm_GlobalTheory_T_snc_resolution_transition_polynomial
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_78.hex_33.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_exists_homogenize
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_8e.hex_6d.Thm_ReciprocityTheory_AnForm_R_AlgRes_coord_mem_zero
import Theorems.hex_43.hex_eb.Thm_ReciprocityTheory_AnForm_R_AlgRes_exists_atlas
import Theorems.hex_01.hex_64.Thm_ReciprocityTheory_AnForm_R_AlgRes_fderiv_affCoord_ker_eq_bot
import Theorems.hex_a7.hex_f3.Thm_ReciprocityTheory_AnForm_R_AlgRes_isOpen_nonvan
import Theorems.hex_de.hex_cd.Thm_ReciprocityTheory_AnForm_R_AlgRes_isSNC_pullback
import Theorems.hex_dd.hex_3d.Thm_ReciprocityTheory_AnForm_R_eval_bind_one
import Theorems.hex_2d.hex_70.Thm_ReciprocityTheory_AnForm_R_eval_eq_zero_of_smul
import Theorems.hex_2e.hex_80.Thm_ReciprocityTheory_AnForm_R_prod_reindex_option
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_pC
import Theorems.hex_90.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_iff_conePts_pC
import Theorems.hex_0b.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_pcContract
import Theorems.hex_f8.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sameOrbit_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.SncRes
set_option maxHeartbeats 1000000
namespace PositivityTheory.Xgp.c_bm_exists_boundary
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
    (x : (Σ k, ι k) → Ω) (e : ℕ) (J : Ideal (MRing ι)) (hP : IsArithVar (mCoordIdeal x) (e + 1))
    (hJ : IsMultiHomogIdeal J) (hJP : ¬ J ≤ mCoordIdeal x) (hsnc : IsSncModel x e J) :
    ∃ (Rb : AnLogRes (mCoordIdeal x) ⊤ e) (nb : ℕ) (W : Fin nb → Set Rb.X), ∀ x₀ : Rb.X,
      ∃ (ψ : OpenPartialHomeomorph Rb.X (Fin e → ℂ)) (σ : Fin nb → Option (Fin e)),
      IsCompatChart Rb.A ψ ∧ x₀ ∈ ψ.source ∧ ψ.source ⊆ Rb.U x₀ ∧
      (∀ k k' i, σ k = some i → σ k' = some i → k = k') ∧
      (∀ k, W k ∩ ψ.source = {y ∈ ψ.source | ∃ i, σ k = some i ∧ ψ y i = 0}) ∧
      (∀ y ∈ ψ.source, Rb.lift x₀ y ∈ mcPts (mCoordIdeal x) ∩ mcPts J ↔ locMono ψ σ y = 0) ∧
      (∀ (G : MvPolynomial (Σ k, ι k) ℂ) (a : K → ℕ), IsMultiHomog G a →
        (∀ z ∈ mcPts (mCoordIdeal x) ∩ mcPts J, MvPolynomial.eval z G = 0) →
        ∃ v : Rb.X → ℂ, Rb.A.HoloOn ψ.source v ∧ ∀ y ∈ ψ.source,
          MvPolynomial.eval (Rb.lift x₀ y) G = v y * locMono ψ σ y) ∧
      ∃ (G : MvPolynomial (Σ k, ι k) ℂ) (a : K → ℕ) (v : Rb.X → ℂ), IsMultiHomog G a ∧
        (∀ z ∈ mcPts (mCoordIdeal x) ∩ mcPts J, MvPolynomial.eval z G = 0) ∧ Rb.A.HoloOn ψ.source v ∧
        v x₀ ≠ 0 ∧ ∀ y ∈ ψ.source, MvPolynomial.eval (Rb.lift x₀ y) G = v y * locMono ψ σ y := by
  classical
  have hPh : ReciprocityTheory.AnForm.R.IsMultiHomogIdeal (pC (mCoordIdeal x)) := isMultiHomogIdeal_pC hP.2.1.2.1
  have hDh : ReciprocityTheory.AnForm.R.IsMultiHomogIdeal (pC J) := isMultiHomogIdeal_pC hJ
  obtain ⟨hcpt, hsrc⟩ := GlobalTheory.T.snc_resolution_compact_embedded K ι _ hPh
  obtain ⟨himage, htrans⟩ := GlobalTheory.T.snc_resolution_transition_polynomial K ι _ hPh
  obtain ⟨hcover, hliftmem, hcompat, hsurj, hinj, hzero⟩ := GlobalTheory.T.snc_resolution_cover_and_cone K ι _ _ hPh hDh
  have hinv := GlobalTheory.T.snc_resolution_local_chart_polynomial K ι _ hPh
  have hreg := GlobalTheory.T.snc_resolution_regular_local_ring K ι Ω x e J hP hsnc
  have hsc := GlobalTheory.T.snc_resolution_boundary_normal_crossing K ι Ω x e J hP hJ hJP hsnc
  let E := Fintype.equivFin ((k : K) → ι k)
  let R : ReciprocityTheory.AnForm.R.AlgRes ι (pC (mCoordIdeal x)) (pC J) e :=
    { M := Pts (pC (mCoordIdeal x))
      compact := hcpt
      n := Fintype.card ((k : K) → ι k)
      amb := fun _ => Fintype.card (Σ k, ι k)
      ideal := fun i => ideal _ (E.symm i)
      src := fun i => src _ (E.symm i)
      isOpen_alt_bis := fun i => (hsrc _).1
      cover := fun y => by
        obtain ⟨p, hp⟩ := hcover y
        obtain ⟨i, rfl⟩ := E.symm.surjective p
        exact ⟨i, hp⟩
      coord := fun i => coord _ (E.symm i)
      isEmbedding := fun i => (hsrc _).2
      image := fun i => himage _
      trans := fun i j => htrans _ _
      regular := fun i y hy => (hreg _ y hy).1
      dim := fun i y hy => (hreg _ y hy).2
      lift := fun i => lift (E.symm i)
      lift_one := fun i => ⟨E.symm i, fun k => by simp [lift]⟩
      lift_mem := fun i => hliftmem _
      compat := fun i j => hcompat _ _
      surj := fun z hz _ => by
        obtain ⟨p, y, hy, h⟩ := hsurj z hz
        obtain ⟨i, rfl⟩ := E.symm.surjective p
        exact ⟨i, y, hy, h⟩
      inj := fun i j y hy y' hy' _ h => hinj _ _ y hy y' hy' h
      inv := fun i y hy _ p' hp' => hinv _ y hy p' hp'
      bd := fun i => bd _ (pC J) (E.symm i)
      le_bd := fun i => le_trans (Ideal.map_mono (sup_le_sup_right le_sup_left _)) Ideal.le_radical
      zero_bd := fun i => hzero _
      rc := rc _ (pC J)
      comp := comp _ (pC J)
      sncAt := fun i y hy => (hsc _ y hy).choose
      comp_eq := fun i y hy => (hsc _ y hy).choose_spec.1
      mult := fun f a hf hfP hz => ⟨fun k => ordAlong (compIdeal _ (pC J) k) _ f,
        fun i y hy => (hsc _ y hy).choose_spec.2 f a hf hfP hz⟩ }
  have hsurj' : ∀ z ∈ ReciprocityTheory.AnForm.R.conePts (pC (mCoordIdeal x)), ∃ i, ∃ y ∈ R.src i,
      ReciprocityTheory.AnForm.R.SameOrbit (fun q => eval (R.coord i y) (R.lift i q)) z := by
    intro z hz
    obtain ⟨p, y, hy, h⟩ := hsurj z hz
    obtain ⟨i, rfl⟩ := E.symm.surjective p
    exact ⟨i, y, hy, h⟩
  have hinj' : ∀ i j, ∀ y ∈ R.src i, ∀ y' ∈ R.src j,
      ReciprocityTheory.AnForm.R.SameOrbit (fun q => eval (R.coord i y) (R.lift i q))
        (fun q => eval (R.coord j y') (R.lift j q)) → y = y' :=
    fun i j y hy y' hy' h => hinj _ _ y hy y' hy' h
  let R0 : ReciprocityTheory.AnForm.R.AlgRes ι (pC (mCoordIdeal x)) ⊤ e :=
    { M := R.M
      n := R.n
      amb := R.amb
      ideal := R.ideal
      src := R.src
      isOpen_alt_bis := R.isOpen_alt_bis
      cover := R.cover
      coord := R.coord
      isEmbedding := R.isEmbedding
      image := R.image
      trans := R.trans
      regular := R.regular
      dim := R.dim
      lift := R.lift
      lift_one := R.lift_one
      lift_mem := R.lift_mem
      compat := R.compat
      surj := fun z hz _ => hsurj' z hz
      inj := fun i j y hy y' hy' _ h => hinj' i j y hy y' hy' h
      inv := fun i y hy _ p hp => hinv _ y hy p hp
      bd := fun _ => ⊤
      le_bd := fun _ => le_top
      zero_bd := fun i y hy =>
        ⟨fun h => absurd (h 1 Submodule.mem_top) (by simp), fun h => absurd h (not_mem_conePts_top _)⟩
      rc := 0
      comp := Fin.elim0
      sncAt := fun i y hy =>
        { r := (R.sncAt i y hy).r
          J := ∅
          h := 1
          σ := fun _ => none
          σ_injOn := by simp
          σ_eq_none := by simp
          span_eq := (R.sncAt i y hy).span_eq
          eval_h := by simp
          mem_bd := Submodule.mem_top
          le_span := fun g _ => by simp }
      comp_eq := fun i y hy => ⟨R.src i, R.isOpen_alt_bis i, hy, subset_rfl, fun k => k.elim0⟩
      mult := fun f a hf hfP hz => ⟨Fin.elim0, fun i y hy =>
        ⟨_, isUnit_algebraMap_locRing _ _ _ (by
          rw [ReciprocityTheory.AnForm.R.eval_bind_one]
          intro h
          exact not_mem_conePts_top _ (hz _ (R.lift_mem i y hy) h)), by simp⟩⟩ }
  obtain ⟨A, hA⟩ := R0.exists_atlas
  have hA' : R.IsGoodAtlas A := hA
  choose idx hidx using R.cover
  have htop : IsMultiHomogIdeal (⊤ : Ideal (MRing ι)) := by
    refine ⟨{1}, fun f hf => ⟨0, ?_⟩, (Ideal.span_singleton_one).symm⟩
    rw [Set.mem_singleton_iff.1 hf]
    intro m hm k
    rw [MvPolynomial.support_one, Finset.mem_singleton] at hm
    simp [hm]
  let Rb : AnLogRes (mCoordIdeal x) ⊤ e :=
    { homog := htop
      nondeg := fun h => hP.2.1.1.ne_top (top_le_iff.1 h)
      X := R.M
      A := A
      U := fun y => R.src (idx y)
      isOpen_U := fun y => R.isOpen_alt_bis (idx y)
      mem_U := hidx
      lift := fun y y' q => eval (R.coord (idx y) y') (R.lift (idx y) q)
      holo := fun y q => hA'.1 (idx y) (R.lift (idx y) q)
      mem := fun y y' hy' => by
        rw [mem_mcPts_iff_conePts_pC]
        exact R.lift_mem (idx y) y' hy'
      compat := fun y y' t ht => R.compat (idx y) (idx y') t ht
      surj := fun z hz _ => by
        rw [mem_mcPts_iff_conePts_pC] at hz
        obtain ⟨i, y, hy, hyz⟩ := hsurj' z hz
        exact ⟨y, ReciprocityTheory.ChartRestriction.G.Geo.sameOrbit_trans (R.compat (idx y) i y ⟨hidx y, hy⟩) hyz⟩
      inj := fun y y' _ hyy => hinj' (idx y) (idx y') y (hidx y) y' (hidx y') hyy
      immersion := fun y _ p hp j hj =>
        R0.fderiv_affCoord_ker_eq_bot A hA (idx y) y (hidx y) (not_mem_conePts_top _) p hp j hj
      snc := fun f a hfP hf hz => by
        have hf' : ReciprocityTheory.AnForm.R.IsMultiHomog (map (Int.castRingHom ℂ) f) a :=
          fun m hm k => hf m (support_map_subset _ _ hm) k
        have hfP' : map (Int.castRingHom ℂ) f ∉ pC (mCoordIdeal x) := fun h => hfP (pcContract K ι _ e hP f h)
        have hz' : ∀ z ∈ ReciprocityTheory.AnForm.R.conePts (pC (mCoordIdeal x)), eval z (map (Int.castRingHom ℂ) f) = 0 →
            z ∈ ReciprocityTheory.AnForm.R.conePts (⊤ : Ideal (MvPolynomial (Σ k, ι k) ℂ)) := by
          intro z hz1 hz2
          have h3 : z ∈ mcPts (⊤ : Ideal (MRing ι)) := hz z ((mem_mcPts_iff_conePts_pC _ z).2 hz1) hz2
          exact absurd h3 (fun h => by simpa using h.2 1 trivial)
        obtain ⟨m, hm⟩ := R0.isSNC_pullback A hA idx hidx (fun _ _ => 0) _ a hf' hfP' hz'
        exact ⟨R0.rc, m, R0.comp, hm⟩
      null := fun j => by
        refine MeasureTheory.measure_mono_null (fun t ht => ?_) MeasureTheory.measure_empty
        have h3 := ht.2
        simp only [Set.mem_preimage, Set.mem_setOf_eq] at h3
        exact absurd h3 (fun h => by simpa using h.2 1 trivial) }
  refine ⟨Rb, R.rc, R.comp, fun x₀ => ?_⟩
  have hx : x₀ ∈ R.src (idx x₀) := hidx x₀
  obtain ⟨O, hOo, hxO, -, hOc⟩ := R.comp_eq (idx x₀) x₀ hx
  have hO' : IsOpen (O ∩ {y | y ∈ R.src (idx x₀) ∧ eval (R.coord (idx x₀) y) (R.sncAt (idx x₀) x₀ hx).h ≠ 0}) :=
    hOo.inter (R.isOpen_nonvan _ _)
  obtain ⟨ψ, hψc, hxψ, hψs, hψe⟩ := hA'.2 (idx x₀) x₀ hx (R.sncAt (idx x₀) x₀ hx).r
    (R.sncAt (idx x₀) x₀ hx).span_eq _ hO' ⟨hxO, hx, (R.sncAt (idx x₀) x₀ hx).eval_h⟩
  set d := R.sncAt (idx x₀) x₀ hx with hd
  have hJ' : ∀ l k, d.σ l = some k → l ∈ d.J := by
    intro l k hl; by_contra hJ; rw [(d.σ_eq_none l).2 hJ] at hl; cases hl
  let σ' : Fin R.rc → Option (Fin e) := fun k =>
    if h : ∃ l, d.σ l = some k then some (Classical.choose h) else none
  have hσ' : ∀ k l, σ' k = some l ↔ d.σ l = some k := by
    intro k l
    by_cases h : ∃ l, d.σ l = some k
    · have hc0 := Classical.choose_spec h
      simp only [σ', dif_pos h, Option.some.injEq]
      constructor
      · rintro rfl; exact hc0
      · intro hl
        exact d.σ_injOn (hJ' _ _ hc0) (hJ' _ _ hl) (by rw [hc0, hl])
    · simp only [σ', dif_neg h]
      constructor
      · intro h'; cases h'
      · intro hl; exact absurd ⟨l, hl⟩ h
  have hmono : ∀ y ∈ ψ.source, locMono ψ σ' y = eval (R.coord (idx x₀) y) (∏ l ∈ d.J, d.r l) := by
    intro y hy
    rw [map_prod]
    have h1 := ReciprocityTheory.AnForm.R.prod_reindex_option d.J d.σ d.σ_eq_none σ' hσ' (fun _ => 1)
      (fun l => eval (R.coord (idx x₀) y) (d.r l))
    have h2 : ∏ l ∈ d.J, eval (R.coord (idx x₀) y) (d.r l) ^ (d.σ l).elim 0 (fun _ => 1) =
        ∏ l ∈ d.J, eval (R.coord (idx x₀) y) (d.r l) := Finset.prod_congr rfl fun l hl => by
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (fun h => (d.σ_eq_none l).1 h hl)
      rw [hk]; simp
    rw [← h2, h1]
    unfold locMono
    refine Finset.prod_congr rfl fun k _ => ?_
    rcases σ' k with _ | l
    · rfl
    · simp [hψe y hy, ReciprocityTheory.AnForm.R.evalFam]
  refine ⟨ψ, σ', hψc, hxψ, fun y hy => (hψs hy).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro k k' l h1 h2
    rw [hσ'] at h1 h2
    rw [h1] at h2
    exact Option.some.inj h2
  · intro k
    ext y
    constructor
    · rintro ⟨hyk, hyψ⟩
      have hyO : y ∈ R.comp k ∩ O := ⟨hyk, (hψs hyψ).1.1⟩
      rw [hOc k] at hyO
      obtain ⟨-, l, hl, h0⟩ := hyO
      refine ⟨hyψ, l, (hσ' k l).2 hl, ?_⟩
      rw [hψe y hyψ]; exact h0
    · rintro ⟨hyψ, l, hl, h0⟩
      refine ⟨?_, hyψ⟩
      have hyO : y ∈ {y ∈ O | ∃ l, d.σ l = some k ∧ eval (R.coord (idx x₀) y) (d.r l) = 0} := by
        refine ⟨(hψs hyψ).1.1, l, (hσ' k l).1 hl, ?_⟩
        rw [hψe y hyψ] at h0; exact h0
      rw [← hOc k] at hyO
      exact hyO.1
  · intro y hy
    have hys : y ∈ R.src (idx x₀) := (hψs hy).2
    have hh : eval (R.coord (idx x₀) y) d.h ≠ 0 := (hψs hy).1.2.2
    rw [hmono y hy]
    show (fun q => eval (R.coord (idx x₀) y) (R.lift (idx x₀) q)) ∈ _ ↔ _
    rw [Set.mem_inter_iff, mem_mcPts_iff_conePts_pC, mem_mcPts_iff_conePts_pC, ← R.zero_bd (idx x₀) y hys]
    constructor
    · rintro ⟨-, h0⟩
      have := h0 _ d.mem_bd
      rw [map_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hh
    · intro h0
      refine ⟨R.lift_mem (idx x₀) y hys, fun g hg => ?_⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (d.le_span g hg)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      have hb0 := R.coord_mem_zero (idx x₀) hys b hb
      have := congrArg (eval (R.coord (idx x₀) y)) hab
      rw [map_add, map_mul, h0, mul_zero, zero_add, hb0, map_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hh
  · intro G a _ hG
    have hmem : bind₁ (R.lift (idx x₀)) G ∈ R.bd (idx x₀) := by
      have hrad : (R.bd (idx x₀)).radical = R.bd (idx x₀) := Ideal.radical_idem _
      rw [← hrad, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), MvPolynomial.mem_vanishingIdeal_iff]
      intro t ht
      rw [MvPolynomial.mem_zeroLocus_iff] at ht
      have ht2 : ∀ h ∈ R.bd (idx x₀), eval t h = 0 := ht
      change eval t _ = 0
      have ht' : t ∈ R.coord (idx x₀) '' R.src (idx x₀) := by
        rw [R.image (idx x₀)]; exact fun h hh => ht2 h (R.le_bd (idx x₀) hh)
      obtain ⟨y, hy, rfl⟩ := ht'
      rw [ReciprocityTheory.AnForm.R.eval_bind_one]
      exact hG _ ⟨(mem_mcPts_iff_conePts_pC _ _).2 (R.lift_mem (idx x₀) y hy),
        (mem_mcPts_iff_conePts_pC _ _).2 ((R.zero_bd (idx x₀) y hy).1 fun h hh => ht2 h hh)⟩
    obtain ⟨a', ha', b, hb, hab⟩ := Submodule.mem_sup.1 (d.le_span _ hmem)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha'
    refine ⟨fun y => eval (R.coord (idx x₀) y) c / eval (R.coord (idx x₀) y) d.h, ?_, fun y hy => ?_⟩
    · intro j z hz
      have hz' : z ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' R.src (idx x₀) := ⟨hz.1, (hψs hz.2).2⟩
      exact (hA'.1 (idx x₀) c j z hz').div (hA'.1 (idx x₀) d.h j z hz') (hψs hz.2).1.2.2
    · have hys : y ∈ R.src (idx x₀) := (hψs hy).2
      have hh : eval (R.coord (idx x₀) y) d.h ≠ 0 := (hψs hy).1.2.2
      have hb0 := R.coord_mem_zero (idx x₀) hys b hb
      have := congrArg (eval (R.coord (idx x₀) y)) hab
      rw [map_add, map_mul, hb0, add_zero, map_mul] at this
      show eval (fun q => eval (R.coord (idx x₀) y) (R.lift (idx x₀) q)) G = _
      rw [← ReciprocityTheory.AnForm.R.eval_bind_one, hmono y hy, div_mul_eq_mul_div, eq_div_iff hh]
      linear_combination (-1 : ℂ) * this
  · obtain ⟨G, T, hGh, hG1, hG0⟩ := exists_homogenize (E.symm (idx x₀)) (d.h * ∏ l ∈ d.J, d.r l)
    refine ⟨G, fun _ => T, fun y => eval (R.coord (idx x₀) y) d.h, hGh, ?_, ?_, d.eval_h, fun y hy => ?_⟩
    · intro z hz
      by_cases h0 : ∃ k, z ⟨k, E.symm (idx x₀) k⟩ = 0
      · exact hG0 z h0
      push_neg at h0
      rw [hG1 z h0]
      refine mul_eq_zero_of_right _ ?_
      obtain ⟨N, hN⟩ := d.mem_bd
      obtain ⟨f, hf, hfe⟩ := (Ideal.mem_map_of_equiv _ _).1 hN
      have hw : ReciprocityTheory.AnForm.R.affCoord (E.symm (idx x₀)) z =
          fun q => (z ⟨q.1, E.symm (idx x₀) q.1⟩)⁻¹ * z q := funext fun q => by
        simp [ReciprocityTheory.AnForm.R.affCoord, div_eq_inv_mul]
      have hz1 := (mem_mcPts_iff_conePts_pC _ z).1 hz.1
      have hz2 := (mem_mcPts_iff_conePts_pC _ z).1 hz.2
      have hker : ReciprocityTheory.AnForm.R.chartIdeal (pC (mCoordIdeal x) ⊔ pC J) (E.symm (idx x₀)) ≤
          RingHom.ker (eval (ReciprocityTheory.AnForm.R.affCoord (E.symm (idx x₀)) z)) := by
        unfold ReciprocityTheory.AnForm.R.chartIdeal
        apply sup_le
        apply sup_le
        · intro g hg
          rw [RingHom.mem_ker, hw]
          exact ReciprocityTheory.AnForm.R.eval_eq_zero_of_smul hPh (fun k => (z ⟨k, E.symm (idx x₀) k⟩)⁻¹) z hz1.2 g hg
        · intro g hg
          rw [RingHom.mem_ker, hw]
          exact ReciprocityTheory.AnForm.R.eval_eq_zero_of_smul hDh (fun k => (z ⟨k, E.symm (idx x₀) k⟩)⁻¹) z hz2.2 g hg
        · rw [Ideal.span_le]
          rintro _ ⟨k, rfl⟩
          simp [ReciprocityTheory.AnForm.R.affCoord, div_self (h0 k)]
      have h4 := hker hf
      rw [RingHom.mem_ker] at h4
      have h5 : eval (ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord (E.symm (idx x₀)) z))
          ((d.h * ∏ l ∈ d.J, d.r l) ^ N) = 0 := by
        rw [← hfe]
        exact (ReciprocityTheory.AnForm.R.eval_renC _ f).trans h4
      rw [map_pow] at h5
      by_contra hne
      exact pow_ne_zero N hne h5
    · intro j z hz
      exact hA'.1 (idx x₀) d.h j z ⟨hz.1, (hψs hz.2).2⟩
    · have hys : y ∈ src _ (E.symm (idx x₀)) := (hψs hy).2
      have hl : (fun q => eval (R.coord (idx x₀) y) (R.lift (idx x₀) q)) =
          ReciprocityTheory.AnForm.R.affCoord (E.symm (idx x₀)) (rep y) :=
        funext fun q => eval_lift (E.symm (idx x₀)) y hys q
      have h1 : ∀ k, ReciprocityTheory.AnForm.R.affCoord (E.symm (idx x₀)) (rep y) ⟨k, E.symm (idx x₀) k⟩ = 1 :=
        fun k => div_self (hys k)
      show eval (fun q => eval (R.coord (idx x₀) y) (R.lift (idx x₀) q)) G = _
      rw [hl, hG1 _ (fun k => by rw [h1]; exact one_ne_zero)]
      simp only [h1, one_pow, Finset.prod_const_one, one_mul]
      have h2 : ReciprocityTheory.AnForm.R.affCoord (E.symm (idx x₀)) (ReciprocityTheory.AnForm.R.affCoord (E.symm (idx x₀)) (rep y)) =
          ReciprocityTheory.AnForm.R.affCoord (E.symm (idx x₀)) (rep y) :=
        funext fun q => by rw [ReciprocityTheory.AnForm.R.affCoord, h1, div_one]
      rw [h2]
      show eval (R.coord (idx x₀) y) (d.h * ∏ l ∈ d.J, d.r l) = _
      rw [map_mul, hmono y hy]
end PositivityTheory.Xgp.c_bm_exists_boundary
