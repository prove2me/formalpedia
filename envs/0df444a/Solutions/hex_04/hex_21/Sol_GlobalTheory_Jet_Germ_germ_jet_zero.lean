-- Prove2me | solution 1 for GlobalTheory.Jet.Germ.germ_jet_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:57:45.00824+00:00
-- url     : https://prove2.me/submissions/888996c1-ef93-46ba-b96e-3a8c8e88e77c

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Definitions.hex_f9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JetUniquenessAlgebraicStatement
import Definitions.hex_fc.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightGapBound
import Theorems.hex_47.hex_6e.Thm_GlobalTheory_Jet_Germ_eword_local
import Theorems.hex_ef.hex_87.Thm_GlobalTheory_Jet_Germ_eword_append
import Theorems.hex_6d.hex_19.Thm_GlobalTheory_Jet_Germ_eword_left
import Theorems.hex_6d.hex_83.Thm_GlobalTheory_Jet_Germ_eword_gl
import Theorems.hex_35.hex_20.Thm_GlobalTheory_Jet_Germ_jets_vanish
import Theorems.hex_bf.hex_f6.Thm_GlobalTheory_Jet_Germ_eab_compact
import Theorems.hex_43.hex_c4.Thm_GlobalTheory_Jet_Germ_exists_clm
import Theorems.hex_6c.hex_f2.Thm_GlobalTheory_Jet_Germ_exists_jet
import Theorems.hex_ea.hex_df.Thm_GlobalTheory_Jet_Germ_exists_open
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_60.hex_27.Thm_Formalism_REAL_compactSpan_isCompactInvariant
import Theorems.hex_c0.hex_2c.Thm_GlobalTheory_Jet_Coef_kStable_iff
import Theorems.hex_04.hex_41.Thm_GlobalTheory_Jet_Coef_rep_one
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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


section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.Jet.Germ
section Words
variable {n : ℕ} {ε : Fin n → Bool}
end Words
section Alg
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}
end Alg
section Main
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
private theorem smoothOnG_sum_and_Eword_sum {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (φ : ι → Matrix (Fin n) (Fin n) ℂ → ℂ) (hφ : ∀ i, SmoothOnG ε (φ i)) (w : List (Fin n × Fin n)) :
    SmoothOnG ε (fun x => ∑ i ∈ s, c i * φ i x) ∧
      Eword ε w (fun x => ∑ i ∈ s, c i * φ i x) 1 = ∑ i ∈ s, c i * Eword ε w (φ i) 1 := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    exact ⟨smooth_zero, by rw [eword_zero]⟩
  · intro j s hj ih
    have e : (fun x => ∑ i ∈ insert j s, c i * φ i x) = fun x => (∑ i ∈ s, c i * φ i x) + c j * φ j x := by
      funext x; rw [Finset.sum_insert hj, add_comm]
    rw [e, Finset.sum_insert hj]
    refine ⟨smooth_comb _ ih.1 (hφ j), ?_⟩
    rw [eword_comb ih.1 (hφ j) _ w 1 inUJ_one, ih.2, add_comm]
end Main
end GlobalTheory.Jet.Germ
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Germ
namespace GlobalTheory.Jet.Germ
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (V : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ V) (lam : Fin n → ℝ) (g₀ : ℝ) (u : V), IsURepOn (UJset ε) σ → IsDer ε σ V E → KHighest ε E (LamOf ε lam) u → FiniteDimensional ℂ (kSpan ε E u) → (∀ a b : Fin n, a < b → ε a ≠ ε b → g₀ ≤ lam a - lam b) → 2 * (n : ℝ) < g₀ → ∀ F : Matrix (Fin n) (Fin n) ℂ → (H →ₗ[ℂ] H), (∀ g ∈ UJset ε, ∀ x ∈ (kSpan ε E u).map V.subtype, F g x ∈ (kSpan ε E u).map V.subtype ∧ ∀ k₁ ∈ Kset ε, ∀ k₂ ∈ Kset ε, F (k₁ * g * k₂) x = σ k₁ (F g (σ k₂ x))) → (∀ x ∈ (kSpan ε E u).map V.subtype, ∀ y : H, SmoothOnG ε (fun g => ⟪y, F g x⟫_ℂ)) → (∀ G ∈ Vminus ε E (LamOf ε lam) u, ∀ y : H, ∀ᶠ g : UJ ε in nhds 1, ∑ a, ∑ b, Eab ε a b (fun z => ⟪y, F z (at1 G a b : V)⟫_ℂ) (umat g) = 0) → (∀ x ∈ (kSpan ε E u).map V.subtype, F 1 x = 0) → ∀ (w : List (Fin n × Fin n)), ∀ x ∈ (kSpan ε E u).map V.subtype, ∀ y : H, Eword ε w (fun g => ⟪y, F g x⟫_ℂ) 1 = 0 := by
  intro n ε H _ _ _ σ V E lam g₀ u hσ hD hK hfd hgap hg F hF hs hmin h1
  haveI : FiniteDimensional ℂ (kSpan ε E u) := hfd
  have hK1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Kset ε := by
    show (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ 1 * Jm ε = Jm ε * 1
    exact ⟨one_mem _, by simp⟩
  have hmemS : ∀ x : kSpan ε E u, ((x : V) : H) ∈ (kSpan ε E u).map V.subtype :=
    fun x => Submodule.mem_map_of_mem x.2
  have hFW : ∀ g, inUJ ε g → ∀ x ∈ (kSpan ε E u).map V.subtype, F g x ∈ (kSpan ε E u).map V.subtype :=
    fun g hg x hx => (hF g hg x hx).1
  obtain ⟨J, hJ⟩ := GlobalTheory.Jet.Germ.exists_jet (kSpan ε E u) F hFW hs
  have hrep : ∀ (x : kSpan ε E u) w (y : H),
      ⟪y, ((J x w : V) : H)⟫_ℂ = Eword ε w (fun g => ⟪y, F g ((x : V) : H)⟫_ℂ) 1 :=
    fun x w y => (hJ x w).2 y
  have hext : ∀ v v' : V, (∀ y : H, ⟪y, (v : H)⟫_ℂ = ⟪y, (v' : H)⟫_ℂ) → v = v' :=
    fun v v' h => Subtype.ext (ext_inner_left ℂ h)
  have hsm : ∀ (y : H) (x : kSpan ε E u), SmoothOnG ε (fun g => ⟪y, F g ((x : V) : H)⟫_ℂ) :=
    fun y x => hs _ (hmemS x) y
  have hKst := (Coef.kStable_iff hσ hD (kSpan ε E u)).1 (compactSpan_isCompactInvariant ε E u)
  have hB : ∀ (x : kSpan ε E u) w c d, ε c = ε d → J x ((c, d) :: w) = E c d (J x w) := by
    intro x w c d h
    apply hext; intro y
    rw [hrep]
    show Eab ε c d (Eword ε w (fun g => ⟪y, F g ((x : V) : H)⟫_ℂ)) 1 = _
    refine (eab_compact hD h (innerSL ℂ y) (J x w) (Eword ε w (fun g => ⟪y, F g ((x : V) : H)⟫_ℂ)) 1
      ?_).trans (by rfl)
    intro k hk
    have e := congrFun (eword_left (ε := ε) w (fun g => ⟪y, F g ((x : V) : H)⟫_ℂ) k) 1
    simp only [mul_one] at e
    suffices hloc : ∀ z, inUJ ε z → ⟪y, F (k * z) ((x : V) : H)⟫_ℂ = ⟪(σ k).adjoint y, F z ((x : V) : H)⟫_ℂ by
      rw [one_mul, ← e, eword_local isOpen_univ (fun z _ hz => hloc z hz) w 1 trivial inUJ_one, ← hrep,
        ContinuousLinearMap.adjoint_inner_left] <;> rfl
    intro z hz
    have := (hF z hz _ (hmemS x)).2 k hk 1 hK1
    rw [mul_one, Coef.rep_one hσ] at this
    rw [this, ContinuousLinearMap.adjoint_inner_left]
  have hC : ∀ (x : kSpan ε E u) w w' a b c d,
      J x (w ++ (a, b) :: (c, d) :: w') - J x (w ++ (c, d) :: (a, b) :: w') =
        (if b = c then J x (w ++ (a, d) :: w') else 0) - (if d = a then J x (w ++ (c, b) :: w') else 0) := by
    intro x w w' a b c d
    apply hext; intro y
    have := eword_gl (hsm y x) w w' a b c d
    split_ifs at this ⊢ <;>
      simp only [Submodule.coe_sub, ZeroMemClass.coe_zero, inner_sub_right, inner_zero_right, hrep] <;>
      exact this
  have hz := jets_vanish hD.1 hD.2.1 hK hfd hgap hg J
    (fun x => ⟨fun w => (hJ x w).1, fun w c d h => hB x w c d h, fun w w' a b c d => hC x w w' a b c d⟩)
    (by
      intro c d h x w
      apply hext; intro y
      rw [hrep, hrep, eword_append]
      show Eword ε w (fun g => ⟪y, F g ((E c d x : V) : H)⟫_ℂ) 1 =
        Eword ε w (Eab ε c d (fun g => ⟪y, F g ((x : V) : H)⟫_ℂ)) 1
      suffices hloc : ∀ z, inUJ ε z →
          Eab ε c d (fun g => ⟪y, F g ((x : V) : H)⟫_ℂ) z = ⟪y, F z ((E c d x : V) : H)⟫_ℂ by
        exact (eword_local isOpen_univ (fun z _ hz => hloc z hz) w 1 trivial inUJ_one).symm
      intro z hz
      obtain ⟨L, hL⟩ := exists_clm ((kSpan ε E u).map V.subtype) ((innerSL ℂ y).toLinearMap ∘ₗ F z)
      rw [eab_compact hD h L (x : V) _ z (fun k hk => ?_)]
      · simpa using hL _ (Submodule.mem_map_of_mem (compactSpan_isCompactInvariant ε E u c d h x x.2))
      · have := (hF z hz _ (hmemS x)).2 1 hK1 k hk
        rw [one_mul, Coef.rep_one hσ] at this
        rw [hL _ (hKst k hk _ (hmemS x))]
        simp [this])
    (by
      intro G hG w
      apply hext; intro y
      have hsm' : ∀ p : Fin n × Fin n,
          SmoothOnG ε (Eab ε p.1 p.2 (fun g => ⟪y, F g ((at1 G p.1 p.2 : V) : H)⟫_ℂ)) :=
        fun p => eab_smooth (hsm y ⟨at1 G p.1 p.2, vminus_mem hG p.1 p.2⟩) p.1 p.2
      have hsum := (smoothOnG_sum_and_Eword_sum Finset.univ (fun _ => (1 : ℂ))
        (fun p : Fin n × Fin n => Eab ε p.1 p.2 (fun g => ⟪y, F g ((at1 G p.1 p.2 : V) : H)⟫_ℂ)) hsm' w).2
      simp only [one_mul] at hsum
      obtain ⟨U, hU, h1U, hUp⟩ := exists_open (ε := ε)
        (p := fun x => ∑ a, ∑ b, Eab ε a b (fun z => ⟪y, F z ((at1 G a b : V) : H)⟫_ℂ) x = 0) (hmin G hG y)
      simp only [Submodule.coe_sum, inner_sum, ZeroMemClass.coe_zero, inner_zero_right, hrep, eword_append]
      show ∑ a, ∑ b, Eword ε w (Eab ε a b (fun g => ⟪y, F g ((at1 G a b : V) : H)⟫_ℂ)) 1 = 0
      rw [← Fintype.sum_prod_type', ← hsum,
        eword_local hU (f' := fun _ => 0) (fun z hz hzJ => by
          have := hUp z hz hzJ
          rw [← Fintype.sum_prod_type'] at this
          exact this) w 1 h1U inUJ_one, eword_zero])
    (by
      intro x
      apply hext; intro y
      rw [hrep]
      show ⟪y, F 1 ((x : V) : H)⟫_ℂ = _
      rw [h1 _ (hmemS x)]
      simp)
  intro w x hx y
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
  have := hrep ⟨v, hv⟩ w y
  rw [hz, ZeroMemClass.coe_zero, inner_zero_right] at this
  exact this.symm
end GlobalTheory.Jet.Germ
