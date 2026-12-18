-- Prove2me | solution 1 for LevelTowerAlt.height_comparison_global_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T02:21:35.103482+00:00
-- url     : https://prove2.me/submissions/3d16a3b5-e4b1-4f99-b9cd-7e060db7bac9

import Definitions.hex_36.hex_33.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FlatSat
import Definitions.hex_fb.hex_80.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemOfEig
import Definitions.hex_bb.hex_f6.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsAction
import Definitions.hex_30.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBounds
import Definitions.hex_38.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartIntegralPointStatement
import Definitions.hex_63.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFamilyExistsOnEigenspaceStatement
import Definitions.hex_97.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LabelledDegreeCommensurableBoundStatement
import Definitions.hex_0f.hex_68.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogPrimeDivPredLeLogStatement
import Definitions.hex_30.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LabelledDegreeEqLogIndexStatement
import Definitions.hex_7c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamilyStatement
import Definitions.hex_b9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompactDatumIntersectionStatement
import Definitions.hex_2a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspCorrespondenceBoundStatement
import Definitions.hex_ef.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLieSignatureStatement
import Definitions.hex_7f.hex_72.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HeightComparisonGlobalModel
import Theorems.hex_b5.hex_ab.Thm_LevelTowerAlt_phiDeg_le_parts
import Theorems.hex_0d.hex_44.Thm_LevelTowerAlt_small_blocks_numbers
import Theorems.hex_6f.hex_4e.Thm_CoverDenseAlt_mul_left
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_15.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_HT_ModelTest_side
import Theorems.hex_75.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_Top_HostNumbers_host_numbers
import Theorems.hex_19.hex_d4.Thm_GlobalTheory_CompanionTheory_Relay_abelian_part_integral_point
import Theorems.hex_46.hex_3e.Thm_GlobalTheory_CompanionTheory_Relay_adapted_family_exists_on_eigenspace
import Theorems.hex_be.hex_d8.Thm_GlobalTheory_CompanionTheory_Relay_compact_datum_intersection
import Theorems.hex_a1.hex_63.Thm_GlobalTheory_CompanionTheory_Relay_sum_log_prime_div_pred_le_log
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_6c.hex_b4.Thm_GlobalTheory_LieEigen_exists_action
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_fe.hex_74.Thm_GlobalTheory_PerfectPairing_Val_mul_left
import Theorems.hex_ef.hex_10.Thm_GlobalTheory_PerfectPairing_Val_mul_right
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f4.hex_df.Thm_GlobalTheory_T_abelian_part_integral_point
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_T_abelian_part_lie_signature
import Theorems.hex_fc.hex_03.Thm_GlobalTheory_T_adapted_family_exists_on_eigenspace
import Theorems.hex_bf.hex_83.Thm_GlobalTheory_T_compact_datum_intersection
import Theorems.hex_75.hex_9a.Thm_GlobalTheory_T_cusp_correspondence_bound
import Theorems.hex_ee.hex_9f.Thm_GlobalTheory_T_sum_log_prime_div_pred_le_log
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_UU_CubWeil_mul_left
import Theorems.hex_65.hex_1f.Thm_GlobalTheory_UU_PackageDescent_exists_action
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ba.hex_86.Thm_LevelTowerAlt_Sub_trans
import Theorems.hex_18.hex_48.Thm_LevelTowerAlt_abel_abstract
import Theorems.hex_ae.hex_aa.Thm_LevelTowerAlt_eig_facts
import Theorems.hex_43.hex_2e.Thm_LevelTowerAlt_exists_action
import Theorems.hex_e6.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_ClearsDen_mul_left_c2d720598446
import Theorems.hex_cd.hex_93.Thm_P2M_LevelTowerAlt_finrank_eig__39ebb63da47b
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open LevelTowerAlt
namespace LevelTowerAlt
theorem _root_.solution : (Top.Given → Fl.FlatDegree → FlatSat) → Top.Given → Fl.FlatDegree → ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H) (Xo : ∀ l : Tor.Level H, Moduli D l) (l : Tor.Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) (II : IntersectionSystem) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : CMType H → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (Dc : ComponentData II (CMType H) K J Ω W) (Hd : HodgeData Dc) (S₀ : Finset ℕ) (Or : CptOrigin Y S₀ Dc Hd) (B₁ B : ℕ) (L : Type) [Field L] [NumberField L] (z : Sp (𝓞 L) ⟶ Or.𝔐.X) (P : AbPart Or.𝔐.t (spMap (algebraMap (𝓞 L) L) ≫ z)) (V : Type) [AddCommGroup V] [Module L V] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (MV : LieModel P.tK.G (𝟙 (Sp L)) V) (A : LinPt E L (CMType H) V) (r k : ℕ) (v : Fin r → V) (q : CMType H → Fin k → A.Λ), admitted Xo l c Y Or B₁ → 4 * Dc.f * Dc.N ^ 2 ≤ B → Or.𝔐.IsLinPtOf z P MV A → Module.finrank (𝓞 L) A.Bq.carrier ≤ Fintype.card (CMType H) * (D.p + D.q) → r + k = Dc.j' → IsOFamily A.ρ A.I v → (∀ τ, A.IsAdapted (Or.sm τ) v (q τ) ∧ ∀ i, (q τ i : V) ∈ A.eig (Or.sm τ)) → A.phiDeg Or.sm (fun τ => Or.𝔐.FibLat (Or.𝔐.VS (S₀ ∪ Dc.SB B) (Or.sm τ)) z P MV) v q ≤ C * Dc.f * Dc.j' * abelian₂ B (hostRd E) (hostLval H) := by
  intro hFS hG hF
  obtain ⟨Cf, hCf0, hflat⟩ := hFS hG hF
  obtain ⟨C1, hC10, hprimes⟩ := GlobalTheory.T.sum_log_prime_div_pred_le_log
  have hG' := hG
  obtain ⟨-, -, -, -, -, -, -, -, ⟨Cs, hCs0, hslope⟩, -⟩ := hG'
  have hC₀ : 0 ≤ Cs + Cf * (2 + C1) := by positivity
  obtain ⟨Ca, hCa0, habel⟩ := abel_abstract (Cs + Cf * (2 + C1)) hC₀
  refine ⟨2 * C1 + 2 + Ca + 1, by positivity, ?_⟩
  intro E _ _ _ _ H D Xo l c Y II K _ J _ Ω _ _ W _ _ Dc Hd S₀ Or B₁ B L _ _ z P V _ _ _ _ MV A r k v q hAdm hB hLin hfin
    hrk hO hq
  obtain ⟨hglob, hgood, hS₀, hcard, -, -, hjj⟩ := hAdm
  obtain ⟨hrd2, hne, hf2⟩ := GlobalTheory.CompanionTheory.Ar.Top.HostNumbers.host_numbers E H
  have hf1 : 1 ≤ Dc.f := Fintype.card_pos_iff.2 hne
  have hN2 := Dc.two_le_N
  have hj1 := Dc.one_le_j
  have hjl := Dc.j_le
  have hj' : Dc.j' = Dc.N - Dc.j := rfl
  have hNeq := Or.N_eq
  have hj'1 : 1 ≤ Dc.j' := by omega
  have hpq : 1 ≤ D.p ∧ 1 ≤ D.q := by
    rcases Or.side with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> omega
  have hN4 : 4 ≤ Dc.N ^ 2 := by nlinarith
  have hB16 : 16 ≤ B := by nlinarith
  have hfNB : Dc.f * Dc.N ≤ B := by nlinarith [Nat.le_self_pow (n := 2) (by norm_num) Dc.N]
  have hS₀B : S₀.card ≤ B := hcard.trans hB
  obtain ⟨hp, hR, ht, hvb⟩ := GlobalTheory.T.compact_datum_intersection E H D Xo l c Y II K J Ω W Dc Hd S₀ Or B
  have hHT : ∀ p ∈ S₀ ∪ Dc.SB B, HT.HTFree (Or.𝔐.withS (S₀ ∪ Dc.SB B) hp hR ht hvb) p := by
    intro p hp'
    rcases Finset.mem_union.1 hp' with h | h
    · exact hgood.1 p h
    · exact hgood.2 p (Finset.mem_filter.1 h).1
  have hLin' : (Or.𝔐.withS (S₀ ∪ Dc.SB B) hp hR ht hvb).IsLinPtOf z P MV A := hLin
  have hSr : ∀ r' : ℕ, r'.Prime → (r' : ℤ) ∣ 2 * discr E * l.M' → r' ∈ S₀ ∪ Dc.SB B := fun r' h1 h2 =>
    Finset.mem_union_left _ ((hS₀ r').2 ⟨h1, h2⟩)
  have hSd : ∀ r' : ℕ, r'.Prime → (r' : ℤ) ∣ discr E → r' ∈ S₀ ∪ Dc.SB B := fun r' h1 h2 =>
    hSr r' h1 (Dvd.dvd.mul_right (Dvd.dvd.mul_left h2 2) _)
  have hsumP : ∑ p ∈ S₀ ∪ Dc.SB B, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ C1 * Real.log B := by
    refine hprimes (S₀ ∪ Dc.SB B) S₀ B (by omega) (fun p hp' => ⟨hp p hp', ?_⟩) hS₀B
    rcases Finset.mem_union.1 hp' with h | h
    · exact _root_.Or.inr h
    · exact _root_.Or.inl (Finset.mem_filter.1 h).2
  have hrd0 : 0 < hostRd E := by linarith
  have hlrd : 0 ≤ Real.log (hostRd E) := Real.log_nonneg (by linarith)
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hB16' : (16 : ℝ) ≤ B := by exact_mod_cast hB16
  have hLam : abelian₂ B (hostRd E) (hostLval H) = Real.log B + Real.log (hostRd E) + |hostLval H| := by
    unfold GroundTheory.Heights₂.Heights.LowerBoundFree.abelian₂
    rw [Real.log_mul hB0.ne' hrd0.ne']
  have hlogB : 1 ≤ Real.log B := by
    rw [Real.le_log_iff_exp_le hB0]
    have := Real.exp_one_lt_d9
    linarith
  have hLa1 : 1 ≤ abelian₂ B (hostRd E) (hostLval H) := by
    rw [hLam]
    linarith [abs_nonneg (hostLval H)]
  have hBLa : Real.log B ≤ abelian₂ B (hostRd E) (hostLval H) := by
    rw [hLam]
    linarith [abs_nonneg (hostLval H)]
  have hl4 : Real.log (4 * Real.pi) ≤ abelian₂ B (hostRd E) (hostLval H) := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hBLa
    linarith [Real.pi_le_four]
  have hexp : ((Fintype.card (CMType H) * (D.p + D.q) : ℕ) : ℝ) ≤ Real.exp (abelian₂ B (hostRd E) (hostLval H)) := by
    have h1 : ((Fintype.card (CMType H) * (D.p + D.q) : ℕ) : ℝ) ≤ B := by
      rw [← hNeq]
      exact_mod_cast hfNB
    have h2 : (B : ℝ) ≤ Real.exp (abelian₂ B (hostRd E) (hostLval H)) := by
      rw [← Real.log_le_iff_le_exp hB0]
      exact hBLa
    exact h1.trans h2
  have hrank : ∀ τ, A.Bq.rank (A.img (Or.sm τ)) ≤ Dc.j' := by
    intro τ
    obtain ⟨k', q', -, -, hk', hrk', -⟩ := (GlobalTheory.T.adapted_family_exists_on_eigenspace E L (CMType H) V A hf2).2 r v hO (Or.sm τ)
    have h1 : Module.finrank L (eigSp A.ρ (A.σ (Or.sm τ))) = r + k := by
      rw [← (hq τ).1.2, finrank_span_eq_card (hq τ).1.1, Fintype.card_fin]
    omega
  have hsl : A.Bq.slopeMax ≤ (((Cs + Cf * (2 + C1)) *
      Real.log (2 + Module.finrank (𝓞 L) A.Bq.carrier + max (-A.Bq.normDegree ⊤) 0) : ℝ) : EReal) := by
    obtain ⟨-, -, -, -, hprinc, t', m', MB, hfib, -⟩ := hLin
    refine (hslope E H L t' P.tB m' hprinc A.Bq MB hfib).trans (EReal.coe_le_coe_iff.2 ?_)
    refine mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hCf0 (by linarith : (0 : ℝ) ≤ 2 + C1)]) ?_
    refine Real.log_nonneg ?_
    have h1 : (0 : ℝ) ≤ Module.finrank (𝓞 L) A.Bq.carrier := by positivity
    have h2 : (0 : ℝ) ≤ max (-A.Bq.normDegree ⊤) 0 := le_max_right _ _
    linarith
  obtain ⟨t', m', MB, ρM, hfib, hact, hρ⟩ := exists_action Or.𝔐 hLin
  obtain ⟨e1, e2, e3⟩ := eig_facts A ρM hf2 hρ
  obtain ⟨σ₀, -, hσu, -, -, -, hσc⟩ := GlobalTheory.T.cusp_correspondence_bound E H D l (Xo l) c Y S₀ Ω K J Dc.y Or.𝔐 L
    (spMap (algebraMap (𝓞 L) L) ≫ z)
  have hσ : A.σ = σ₀ := hσu A.σ hLin.2.1
  have hrk2 : ∀ s, A.Bq.rank (eigSp ρM (intLift (A.σ s))) ≤ labelRk D s := by
    intro s
    obtain ⟨k', q', -, -, hk', hrk', -⟩ := (GlobalTheory.T.adapted_family_exists_on_eigenspace E L (CMType H) V A hf2).2 r v hO s
    rw [finrank_eig' Or.𝔐 hLin] at hk'
    rw [e1]
    omega
  have hfl0 : ∀ τ, |A.Bq.normDegree (eigSp ρM (intLift (A.σ (.inl τ)))) -
      A.Bq.normDegree (eigSp ρM (intLift (A.σ (.inr τ))))| ≤
      (Cs + Cf * (2 + C1)) * ((D.p + D.q : ℕ) : ℝ) * abelian₂ B (hostRd E) (hostLval H) := by
    intro τ
    have h0 := hflat E H L t' P.tB m' A.Bq MB ρM (intLift (A.σ (.inl τ))) (intLift (A.σ (.inr τ))) hLin.2.2.2.2.1 hfib hact
      (GlobalTheory.T.abelian_part_lie_signature E H D l (Xo l) c Y S₀ Ω K J Dc.y Or.𝔐 L _ P)
      (fun a b hab => A.σ_inj (.inl τ) (congrArg (algebraMap (𝓞 L) L) hab))
      (fun e a => by
        have := DFunLike.congr_fun ((hσc e).2.2 τ) a
        rw [← hσ] at this
        exact this)
    refine h0.trans ?_
    have h2 : 1 + Real.log (hostRd E) + |hostLval H| ≤ (2 + C1) * abelian₂ B (hostRd E) (hostLval H) := by
      have h3 : 0 ≤ C1 * abelian₂ B (hostRd E) (hostLval H) := mul_nonneg hC10 (by linarith)
      have h4 : Real.log (hostRd E) + |hostLval H| ≤ abelian₂ B (hostRd E) (hostLval H) := by
        rw [hLam]
        linarith
      linarith
    have hn : (0 : ℝ) ≤ (D.p : ℝ) + D.q := by positivity
    have hLa0 : 0 ≤ abelian₂ B (hostRd E) (hostLval H) := by linarith
    have h5 : (A.Bq.rank (eigSp ρM (intLift (A.σ (.inl τ)))) : ℝ) + A.Bq.rank (eigSp ρM (intLift (A.σ (.inr τ)))) ≤
        (D.p : ℝ) + D.q := by
      have a1 : A.Bq.rank (eigSp ρM (intLift (A.σ (.inl τ)))) ≤ D.p := hrk2 (.inl τ)
      have a2 : A.Bq.rank (eigSp ρM (intLift (A.σ (.inr τ)))) ≤ D.q := hrk2 (.inr τ)
      exact_mod_cast add_le_add a1 a2
    have h6 : 0 ≤ 1 + Real.log (hostRd E) + |hostLval H| := by positivity
    push_cast
    calc _ ≤ Cf * ((D.p : ℝ) + D.q) * (1 + Real.log (hostRd E) + |hostLval H|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hCf0) h6
      _ ≤ Cf * ((D.p : ℝ) + D.q) * ((2 + C1) * abelian₂ B (hostRd E) (hostLval H)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Cf * (2 + C1) * ((D.p : ℝ) + D.q) * abelian₂ B (hostRd E) (hostLval H) := by ring
      _ ≤ (Cs + Cf * (2 + C1)) * ((D.p : ℝ) + D.q) * abelian₂ B (hostRd E) (hostLval H) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hn) hLa0
          linarith
  rw [Fintype.sum_sum_type] at e3
  have hab0 := habel L (CMType H) A.Bq (fun τ => eigSp ρM (intLift (A.σ (Or.sm τ))))
    (fun τ => eigSp ρM (intLift (A.σ (Or.bg τ)))) Dc.j' (D.p + D.q) (abelian₂ B (hostRd E) (hostLval H))
    (Nat.mul_pos hf1 hj'1) hLa1 hexp hfin (fun τ => (e1 _).trans_le (hrank τ)) hsl
    (by
      rcases Or.side with ⟨hb, hs, -⟩ | ⟨hb, hs, -⟩
      · rw [hb, hs]
        linarith
      · rw [hb, hs]
        exact e3)
    (fun τ => by
      rcases Or.side with ⟨hb, hs, -⟩ | ⟨hb, hs, -⟩
      · rw [hb, hs, abs_sub_comm]
        exact hfl0 τ
      · rw [hb, hs]
        exact hfl0 τ)
  have hab := (Finset.sum_le_sum (s := Finset.univ) fun τ _ => e2 (Or.sm τ)).trans hab0
  have hm := GlobalTheory.T.abelian_part_integral_point hG E H D l (Xo l) c Y (S₀ ∪ Dc.SB B) Ω K J Dc.y (Or.𝔐.withS (S₀ ∪ Dc.SB B) hp hR ht hvb) L z P V MV A
    (by omega) hSd hHT hLin'
  have hparts := phiDeg_le_parts A Or.sm (fun τ => Or.𝔐.FibLat (Or.𝔐.VS (S₀ ∪ Dc.SB B) (Or.sm τ)) z P MV) v q
    (2 * (∑ p ∈ S₀ ∪ Dc.SB B, Real.log (p : ℝ) / ((p : ℝ) - 1)) + 2 * Real.log (hostRd E)) hf2 hO hq
    fun τ => hm (Or.sm τ)
  have hjr : ((r : ℝ) + k) = Dc.j' := by exact_mod_cast hrk
  have hrj : (r : ℝ) ≤ Dc.j' := by
    rw [← hjr]
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  rw [hjr] at hparts
  refine hparts.trans ?_
  refine small_blocks_numbers (f := Dc.f) (by positivity) (by positivity) (by positivity) hrj (by linarith) hlrd hl4 ?_ hab
  have h3 : C1 * Real.log B ≤ C1 * abelian₂ B (hostRd E) (hostLval H) := mul_le_mul_of_nonneg_left hBLa hC10
  have h4 : Real.log (hostRd E) ≤ abelian₂ B (hostRd E) (hostLval H) := by
    rw [hLam]
    linarith [abs_nonneg (hostLval H)]
  linarith
end LevelTowerAlt
