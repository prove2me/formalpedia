-- Prove2me | solution 1 for GlobalTheory.LoopV.Cover.cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:11:08.211617+00:00
-- url     : https://prove2.me/submissions/e038c877-11e3-4f36-b11d-80eb365b1eab

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_93.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroup
import Theorems.hex_d4.hex_7c.Thm_GlobalTheory_LoopV_Cover_span_eq_top
import Theorems.hex_b6.hex_a6.Thm_GlobalTheory_LoopV_Cover_exists_cover
import Theorems.hex_e6.hex_4a.Thm_GlobalTheory_LoopV_Cover_rational
import Theorems.hex_93.hex_8c.Thm_GlobalTheory_LoopV_Cover_Deep_of_succ
import Theorems.hex_b3.hex_61.Thm_GlobalTheory_LoopV_Cover_Deep_lt
import Theorems.hex_c5.hex_87.Thm_GlobalTheory_LoopV_Cover_deepSub_mul
import Theorems.hex_04.hex_bf.Thm_GlobalTheory_LoopV_Cover_deepSub_gen
import Theorems.hex_8b.hex_ed.Thm_GlobalTheory_LoopV_Cover_expT_sub_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open MeasureTheory Set
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cover
namespace GlobalTheory.LoopV.Cover
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (N : ℕ) (R : Finset (Fin N × Fin N)) (Λ : Submodule ℤ (ι → R → ℂ)) (Ω₀ : Set (ι → R → ℂ)), (∀ q ∈ R, q.1 < q.2) → (∀ a b c : Fin N, (a, b) ∈ R → (b, c) ∈ R → (a, c) ∈ R) → MeasurableSet Ω₀ → MeasureTheory.IsAddFundamentalDomain Λ Ω₀ MeasureTheory.volume → MeasureTheory.volume Ω₀ ≠ ⊤ → DiscreteTopology Λ → (∀ x ∈ Λ, ∀ y ∈ Λ, ∃ z ∈ Λ, ∀ v, expT (ofRoots R (x v) - 1) * expT (ofRoots R (y v) - 1) = expT (ofRoots R (z v) - 1)) → ∃ Ω : Set (ι → R → ℂ), MeasurableSet Ω ∧ MeasureTheory.volume Ω = MeasureTheory.volume Ω₀ ∧ ∀ c : ι → R → ℂ, ∃ x ∈ Λ, (fun v (q : R) => (expT (ofRoots R (x v) - 1) * ofRoots R (c v) : Matrix (Fin N) (Fin N) ℂ) q.1.1 q.1.2) ∈ Ω := by
  intro ι _ N R Λ Ω₀ hl ht _ hfd hfin hdisc hgr
  have hanti : Antitone (deepSub R ι) := antitone_nat_of_succ_le fun k x hx v a c h =>
    hx v a c fun h' => h (Deep.of_succ ht k a c h')
  have hn : deepSub R ι N = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    ext v a c
    refine hx v a c fun h => ?_
    have := Deep.lt hl _ _ _ h
    omega
  set L := rootMat R ι with hL
  let π : (ι → Matrix (Fin N) (Fin N) ℂ) → (ι → R → ℂ) := fun a v q => a v q.1.1 q.1.2
  let e : (ι → Matrix (Fin N) (Fin N) ℂ) → (ι → Matrix (Fin N) (Fin N) ℂ) := fun a v => expT (a v)
  have hLof : ∀ x v, ofRoots R (x v) = 1 + L x v := fun x v => by
    ext i j
    by_cases h : (i, j) ∈ R
    · have : i ≠ j := (hl _ h).ne
      simp [ofRoots, hL, rootMat, h, this]
    · simp [ofRoots, hL, rootMat, h, Matrix.one_apply]
  have hL0 : ∀ x, L x ∈ deepSub R ι 0 := fun x v a c h => by
    have : (a, c) ∉ R := h
    simp [hL, rootMat, this]
  have hπL : ∀ x, π (L x) = x := fun x => by ext v q; simp [π, hL, rootMat]
  have hLπ : ∀ a ∈ deepSub R ι 0, L (π (1 + a)) = a := fun a ha => by
    ext v i j
    by_cases h : (i, j) ∈ R
    · have : i ≠ j := (hl _ h).ne
      simp [π, hL, rootMat, h, this]
    · simp [hL, rootMat, h, ha v i j h]
  have hinj : Function.Injective L := Function.LeftInverse.injective hπL
  have he0 : e 0 = 1 := by
    ext v : 1
    rcases N with _ | N
    · exact Subsingleton.elim _ _
    · simp [e, expT, Finset.sum_range_succ']
  have he : ∀ j x y, x ∈ deepSub R ι 0 → y ∈ deepSub R ι 0 → x - y ∈ deepSub R ι j →
      e x - e y - (x - y) ∈ deepSub R ι (j + 1) := expT_sub_mem hl hanti
  have : (volume : Measure (R → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (ι → R → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have he1 : ∀ j x, x ∈ deepSub R ι j → e x - 1 - x ∈ deepSub R ι (j + 1) := fun j x hx => by
    have := he j x 0 (hanti (Nat.zero_le _) hx) (Submodule.zero_mem _) (by simpa using hx)
    rwa [he0, sub_zero] at this
  have hgr' : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ z ∈ Λ, e (L x) * e (L y) = e (L z) := fun x hx y hy => by
    obtain ⟨z, hz, h⟩ := hgr x hx y hy
    exact ⟨z, hz, funext fun v => by simpa [hLof] using h v⟩
  have hspan := span_eq_top volume Λ Ω₀ hfd hfin
  have hrat := rational (deepSub R ι) hanti deepSub_mul N hn (deepSub_gen hl) e he0 he
    (Λ.map (L.restrictScalars ℤ)) (by rintro _ ⟨x, -, rfl⟩; exact hL0 x)
    (fun a ha => by
      rw [← hLπ a ha]
      exact Submodule.apply_mem_span_image_of_mem_span L (s := (Λ : Set (ι → R → ℂ))) (hspan ▸ Submodule.mem_top))
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, h⟩ := hgr' x hx y hy
      exact ⟨_, ⟨z, hz, rfl⟩, h⟩)
  have hLφ : ∀ x c, L (π (e (L x) * (1 + L c))) = e (L x) * (1 + L c) - 1 := fun x c => by
    have h1 : e (L x) - 1 ∈ deepSub R ι 0 := by
      simpa using (deepSub R ι 0).add_mem (hanti (Nat.zero_le _) (he1 0 _ (hL0 x))) (hL0 x)
    have h2 : e (L x) * (1 + L c) - 1 ∈ deepSub R ι 0 := by
      have : e (L x) * (1 + L c) - 1 = (e (L x) - 1) + (e (L x) - 1) * L c + L c := by noncomm_ring
      rw [this]
      exact Submodule.add_mem _ (Submodule.add_mem _ h1
        (hanti (Nat.zero_le _) (deepSub_mul _ _ _ _ h1 (hL0 c)))) (hL0 c)
    simpa using hLπ _ h2
  obtain ⟨Ω, h1, h2, h3⟩ := exists_cover volume Λ Ω₀ hfd (fun k => (deepSub R ι k).comap L) N
    (eq_top_iff.2 fun x _ => hL0 x) (by simp [hn, LinearMap.ker_eq_bot.2 hinj])
    (fun i j hij => Submodule.comap_mono (hanti hij))
    (fun k x hx => by
      refine (Submodule.apply_mem_span_image_iff_mem_span hinj).1 (Submodule.span_mono ?_ (hrat k hx))
      rintro _ ⟨⟨y, hy, rfl⟩, hy'⟩
      exact ⟨y, ⟨hy, hy'⟩, rfl⟩)
    (fun x c => π (e (L x) * (1 + L c)))
    (fun k x _ hx c => by
      rw [Submodule.mem_comap, map_sub, map_sub, hLφ]
      have : e (L x) * (1 + L c) - 1 - L c - L x =
          (e (L x) - 1 - L x) + (e (L x) - 1 - L x) * L c + L x * L c := by noncomm_ring
      rw [this]
      exact Submodule.add_mem _ (Submodule.add_mem _ (he1 k _ hx)
        (hanti (by omega) (deepSub_mul _ _ _ _ (he1 k _ hx) (hL0 c))))
        (deepSub_mul _ _ _ _ hx (hL0 c)))
    (fun x hx y hy => by
      obtain ⟨z, hz, h⟩ := hgr' x hx y hy
      refine ⟨z, hz, fun c => ?_⟩
      simp only [hLφ, add_sub_cancel, ← mul_assoc, h])
  refine ⟨Ω, h1, h2, fun c => ?_⟩
  obtain ⟨x, hx, h⟩ := h3 c
  refine ⟨x, hx, ?_⟩
  simpa [hLof, π, e] using h
end GlobalTheory.LoopV.Cover
