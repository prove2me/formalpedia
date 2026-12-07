-- Prove2me | solution 1 for GlobalTheory.HolRead.card_le_finrank_cusp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:57:35.362557+00:00
-- url     : https://prove2.me/submissions/3a378509-f867-4b73-8da0-b1db3022cb51

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicLinearIndependent
import Definitions.hex_3d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnfoldingConstantTermsAgreeAtGoodEmbeddings
import Definitions.hex_1d.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GamAtOfLawsJ
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecCuspCongr
import Definitions.hex_dc.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CuspFDOfCuspFiniteClaim
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_13.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDictionaryExistsGoodEmbeddingStatement
import Definitions.hex_58.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterExpansionWeightCompatStatement
import Definitions.hex_90.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanCharacterDetPowerStatement
import Definitions.hex_05.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterTrivialOnSubgroupStatement
import Definitions.hex_68.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastWeightPositiveStatement
import Definitions.hex_bf.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterTrivialOnLevelStatement
import Definitions.hex_30.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLabelAtUnfoldingStatement
import Definitions.hex_1a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicExtremalNegativeFirstStatement
import Definitions.hex_a7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiholomorphicExtremalNegativeFirstStatement
import Definitions.hex_76.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodEmbeddingLabelIffStatement
import Definitions.hex_e4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsIndependentAndSpan
import Theorems.hex_1a.hex_bf.Thm_GlobalTheory_Dict_holSub0_le_span_cusp
import Theorems.hex_b2.hex_27.Thm_GlobalTheory_DomCongr_bddSec_cusp_congr
import Theorems.hex_9c.hex_ab.Thm_GlobalTheory_HolRead_card_le_finrank_of_semilinear
import Theorems.hex_e4.hex_30.Thm_GlobalTheory_PinNum_numerics_of_pins
import Theorems.hex_a5.hex_27.Thm_GlobalTheory_RunIn_gamAt_of_lawsJ
import Theorems.hex_3a.hex_a2.Thm_GlobalTheory_T_archimedean_character_det_power
import Theorems.hex_16.hex_8c.Thm_GlobalTheory_T_base_dictionary_exists_good_embedding
import Theorems.hex_db.hex_9d.Thm_GlobalTheory_T_character_expansion_weight_compat
import Theorems.hex_75.hex_18.Thm_GlobalTheory_chartIndependence_unconditional
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolRead
set_option maxHeartbeats 1000000
theorem adel_mem_span {D : D7} (T : CoreJ D) (h : LawsJ T) (j : ℕ) (hj : InR D j) (σ : T.Q.c.F →+* ℂ)
    (hσ : GoodEmb T.Q.c σ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hD : Dom a n) (hL : LastPos (T.Q.Dw j) a)
    (hn : 8 * D.R.f * D.R.r + 4 ≤ n) (P : FDSec (T.U j σ).X) (hP : IsHolCusp (T.U j σ).X (laU (T.U j σ) a n) P) :
    adel (T.V j σ) (T.dict j σ) (T.mu j σ) P ∈ Submodule.span ℂ
      (Set.range ((adel (T.V j σ) (T.dict j σ) (T.mu j σ)).comp (rdC (T.U j) σ a n))) := by
  obtain ⟨-, hA, -, -, -, hdeg, hnum⟩ := GlobalTheory.PinNum.numerics_of_pins D T.Q h.pins
  have hr1 : 1 ≤ D.R.r := (hnum j hj).2.1
  obtain ⟨hrk, hW⟩ := h.modelW j hj σ hσ
  obtain ⟨th, hrk', -, hdict⟩ := h.dictU j hj σ hσ
  have hG := GlobalTheory.RunIn.gamAt_of_lawsJ D T h
  have hle := GlobalTheory.Dict.holSub0_le_span_cusp GlobalTheory.chartIndependence_unconditional D.host.E T.Q.H (T.Q.Dw j) T.Q.l (T.Q.Xo j) T.Q.c D.R.r
    (fun σ => Formalism.L2.PjFree.Unf.ofPj (T.U j σ)) hr1 hA (fun σ hσ => h.unf j hj σ hσ) σ hσ
    (fun k k' => ⟨(hW k).1.trans (hW k').1.symm, (hW k).2.trans (hW k').2.symm⟩)
    (by
      intro k ga hga hv
      refine hG j hj σ hσ k ga hga fun x hx => ?_
      obtain ⟨u, hu, he⟩ := hv x hx
      refine ⟨u, hu, ?_⟩
      rw [he, Nat.cast_smul_eq_nsmul]
      exact add_sub_cancel_left _ _)
    a n hD hL
    (by
      rw [hdeg]
      calc 4 * (2 * D.R.f * D.R.r) + 4 = 8 * D.R.f * D.R.r + 4 := by ring
        _ ≤ n := hn)
    (fun k => h.chiTriv j hj σ hσ a n hD k)
  have hle' : GlobalTheory.Dict.holSub0 (T.U j σ).X (laU (T.U j σ) a n) ≤ Submodule.span ℂ (Set.range (rdC (T.U j) σ a n)) := by
    refine le_trans hle (Submodule.span_mono ?_)
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  have hmem : (fun k => ((T.U j σ).X k).dom.indicator (P k)) ∈ GlobalTheory.Dict.holSub0 (T.U j σ).X (laU (T.U j σ) a n) := by
    refine ⟨Submodule.subset_span fun k => ?_, fun k x hx => Set.indicator_of_notMem hx _⟩
    exact (GlobalTheory.DomCongr.bddSec_cusp_congr _ _ ((T.U j σ).X k) _ (P k) _
      (fun x hx => (Set.indicator_of_mem hx _).symm)).2 (hP k)
  have he : adel (T.V j σ) (T.dict j σ) (T.mu j σ) (fun k => ((T.U j σ).X k).dom.indicator (P k)) =
      adel (T.V j σ) (T.dict j σ) (T.mu j σ) P := by
    funext g
    show T.mu j σ g * ((T.U j σ).X (T.dict j σ g).1).dom.indicator (P (T.dict j σ g).1) (T.dict j σ g).2 =
      T.mu j σ g * P (T.dict j σ g).1 (T.dict j σ g).2
    rw [Set.indicator_of_mem (hdict.2.2.2.1 g)]
  rw [← he]
  have h2 := Submodule.mem_map_of_mem (f := adel (T.V j σ) (T.dict j σ) (T.mu j σ)) (hle' hmem)
  rw [Submodule.map_span, ← Set.range_comp] at h2
  exact h2
end GlobalTheory.HolRead
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead
set_option maxHeartbeats 1000000
theorem solution {D : D7} (T : CoreJ D) (h : LawsJ T) (j : ℕ) (hj : InR D j) (σ : T.Q.c.F →+* ℂ)
    (hσ : GoodEmb T.Q.c σ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hD : Dom a n) (hL : LastPos (T.Q.Dw j) a)
    (hn : 8 * D.R.f * D.R.r + 4 ≤ n) (θ : InfFam D) (hθ : IsInfFam θ) (w : D.what₂.Tau → ℕ → ℤ) (e : D.what₂.Tau → ℤ)
    (hmu : ∀ k ∈ T.Kf j σ, T.mu j σ k = 1) (hinf : ∀ ρ, HasInfExp D (T.chiW j σ) ρ (-(e ρ : ℚ)))
    (hw : ∀ k (ρ : D.what₂.Tau) (τ : ((T.U j σ).X k).Ψ), τ.1 = tauE D ρ → ∀ c : Fin D.R.r,
      laU (T.U j σ) a n k τ c = w ρ c + e ρ)
    {W : HSp D} (hV : T.V j σ = W) (x : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ)
    (hx : NegFirst W (D.R.sigW j).2 x) {m : ℕ} (φ : Fin m → GA D W → ℂ) (hφ : LinearIndependent ℂ φ)
    (hh : ∀ k, IsHolFor θ W x (fun ρ c => w ρ c) (φ k)) (hl : ∀ k, ∀ γ ∈ GQ W, ∀ g, φ k (γ * g) = φ k g)
    (hk : ∀ Kf, IsLevelK W (D.host.g 0 * D.host.g 1) Kf → ∀ k, ∀ κ ∈ Kf, ∀ g, φ k (g * κ) = φ k g)
    (hb : ∀ k, ∃ C : ℝ, ∀ g, ‖φ k g‖ ≤ C) : m ≤ Module.finrank T.Q.c.F (T.cuspA j a n) := by
  subst hV
  obtain ⟨hr, x₀, hB⟩ := GlobalTheory.T.base_dictionary_exists_good_embedding D T h j hj σ hσ θ hθ
  have hK := h.levelK j hj σ hσ
  have hM := h.muUnit j hj σ hσ
  have hq : ∀ k, ((T.U j σ).X k).p0 = (D.R.sigW j).2 := fun k =>
    ((h.unf j hj σ hσ).2.1 k).1.trans (h.pins.2.2.2 j hj).2.1
  obtain ⟨u, hu⟩ := GlobalTheory.T.character_expansion_weight_compat D θ _ _ hr _ _ _ _ x₀ (laU (T.U j σ) a n) x _ (fun ρ c => w ρ c) e (T.mu j σ) hθ hB
    (fun k hk => ((hK k).1 hk).1) hq hx hM.1 hM.2.1 hM.2.2.1 hmu
    (GlobalTheory.T.archimedean_character_det_power D θ _ _ _ e hθ (h.muVal j hj σ hσ) hinf) (fun k ρ τ hτ c => hw k ρ τ hτ _)
    (h.chiTriv j hj σ hσ a n hD) (fun k τ c d hc hd => by
      rw [← hq k] at hc hd
      simp only [laU, if_pos hd, if_neg (not_le.2 hc)]
      omega)
  have : FiniteDimensional T.Q.c.F (T.cuspA j a n) := h.cuspFD j hj a n hD
  refine card_le_finrank_of_semilinear ((adel (T.V j σ) (T.dict j σ) (T.mu j σ)).comp (rdC (T.U j) σ a n))
    (fun k g => φ k (g * u)) ?_ fun k => ?_
  · rw [Fintype.linearIndependent_iff] at hφ ⊢
    intro c hc
    refine hφ c (funext fun g => ?_)
    have := congrFun hc (g * u⁻¹)
    simpa [Finset.sum_apply] using this
  · obtain ⟨P, hP, hPe⟩ := hu (φ k) (hh k) (hl k) (hk _ hK k) (hb k)
    rw [show (fun g => φ k (g * u)) = adel (T.V j σ) (T.dict j σ) (T.mu j σ) P from funext hPe]
    exact adel_mem_span T h j hj σ hσ a n hD hL hn P hP
