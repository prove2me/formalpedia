-- Prove2me | solution 1 for GlobalTheory.KTypeHighest.kStableOn_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:00:31.378223+00:00
-- url     : https://prove2.me/submissions/ede9d7ae-1d28-4e2d-9dc6-5283f0d1bd9b

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_53.hex_32.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactCasimirHighestWeight
import Definitions.hex_50.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrbitStepSpace
import Definitions.hex_7e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KTypeGeneratedByHighest
import Theorems.hex_32.hex_a0.Thm_GlobalTheory_KTypeHighest_inK_iff
import Theorems.hex_c2.hex_f0.Thm_GlobalTheory_KTypeHighest_exp_mem_K
import Theorems.hex_90.hex_e2.Thm_GlobalTheory_KTypeHighest_group_zero
import Theorems.hex_8c.hex_b0.Thm_GlobalTheory_KTypeHighest_group_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b5.hex_f1.Thm_Formalism_REAL_compact_exists_log_bounded
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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


section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.KTypeHighest
section OneParam
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private theorem hasDerivAt_of_hasDerivAt_shift (U : ℝ → H →L[ℂ] H) (hadd : ∀ s t v, U (s + t) v = U s (U t v))
    (v w : H) (t : ℝ) (hd : HasDerivAt (fun s => U s (U t v)) w 0) :
    HasDerivAt (fun s => U s v) w t := by
  have h1 : HasDerivAt (fun s => U s (U t v)) w (t - t) := by rw [sub_self]; exact hd
  have h2 := HasDerivAt.comp_sub_const t t h1
  convert h2 using 1
  funext s
  show U s v = U (s - t) (U t v)
  rw [← hadd, sub_add_cancel]
private theorem mem_of_hasDerivAt_linear_of_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Submodule ℂ E) [FiniteDimensional ℂ T] (L : E →ₗ[ℂ] E) (hLT : ∀ x ∈ T, L x ∈ T)
    (s : Set E) (hTs : ∀ x ∈ T, x ∈ s) (K : NNReal) (hK : LipschitzOnWith K L s)
    (f : ℝ → E) (hfs : ∀ t, f t ∈ s) (hf : ∀ t, HasDerivAt f (L (f t)) t) (h0 : f 0 ∈ T)
    (t : ℝ) : f t ∈ T := by
  haveI : CompleteSpace T := FiniteDimensional.complete ℂ T
  let B : T →L[ℂ] T := LinearMap.toContinuousLinearMap (L.restrict hLT)
  have hB : ∀ y : T, ((B y : T) : E) = L y := fun y => rfl
  let x0 : T := ⟨f 0, h0⟩
  let g : ℝ → E := fun t => ((NormedSpace.exp ((t : ℂ) • B) x0 : T) : E)
  have hg : ∀ t, HasDerivAt g (L (g t)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℂ => ((NormedSpace.exp (u • B) x0 : T) : E))
        (((B * NormedSpace.exp ((t : ℂ) • B)) x0 : T) : E) (t : ℂ) := by
      have h0 := T.subtypeL.hasFDerivAt.comp_hasDerivAt (t : ℂ)
        ((hasDerivAt_exp_smul_const' B (t : ℂ)).clm_apply (hasDerivAt_const (t : ℂ) x0))
      convert h0 using 1 <;> first | rfl | simp
    have h2 := (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t ((hasDerivAt_id t).ofReal_comp)
    have h3 : HasDerivAt (fun u : ℝ => ((NormedSpace.exp ((u : ℂ) • B) x0 : T) : E))
        (((B * NormedSpace.exp ((t : ℂ) • B)) x0 : T) : E) t := by
      convert h2 using 1 <;> first | rfl | simp
    have h4 : L (g t) = (((B * NormedSpace.exp ((t : ℂ) • B)) x0 : T) : E) := by
      rw [ContinuousLinearMap.mul_apply, hB]
    rw [h4]
    exact h3
  have heq : f = g := by
    apply ODE_solution_unique_univ (v := fun _ x => L x) (s := fun _ => s) (K := K) (t₀ := 0)
    · intro _; exact hK
    · intro t; exact ⟨hf t, hfs t⟩
    · intro t; exact ⟨hg t, hTs _ (NormedSpace.exp ((t : ℂ) • B) x0).2⟩
    · simp [g, x0]
  rw [heq]
  exact (NormedSpace.exp ((t : ℂ) • B) x0).2
end OneParam
section Alg
variable {n : ℕ} {ε : Fin n → Bool}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
end Alg
section Rep
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {Vs : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ Vs}
private theorem hasDerivAt_of_hasDerivAt_coe {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Vs : Submodule ℂ H) (g : ℝ → Vs) (w : Vs) (t : ℝ)
    (h : HasDerivAt (fun s => (g s : H)) (w : H) t) : HasDerivAt g w t := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  refine h.congr (fun s => ?_)
  simp [slope_def_module]
end Rep
end GlobalTheory.KTypeHighest
end
end

set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.KTypeHighest
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {Vs : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ Vs}
namespace GlobalTheory.KTypeHighest
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ)
    (hE : ∀ X, inG ε X → ∀ u : Vs,
      HasDerivAt (GlobalTheory.IndefiniteRowSideFullHecke.OrbitDifferenceSpace.orbit σ X u) ((∑ a, ∑ b, X a b • E a b u : Vs) : H) 0)
    (S : Submodule ℂ H) [FiniteDimensional ℂ S] (hS : IsKStableOn ε σ S) (hle : S ≤ Vs)
    (T : Submodule ℂ Vs) (hT : KStable ε E T) (hTS : T.map Vs.subtype ≤ S) :
    IsKStableOn ε σ (T.map Vs.subtype) := by
  intro g hg w hw
  obtain ⟨Y, hY, hexp, -⟩ := Formalism.REAL.compact_exists_log_bounded ε g hg
  obtain ⟨u, hu, rfl⟩ := hw
  haveI hS' : FiniteDimensional ℂ (S.comap Vs.subtype) :=
    (Submodule.comapSubtypeEquivOfLe hle).symm.finiteDimensional
  have hTle : T ≤ S.comap Vs.subtype := fun x hx => hTS ⟨x, hx, rfl⟩
  haveI : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le hTle
  let L : Module.End ℂ Vs := ∑ i, ∑ j, Y i j • E i j
  have hL : ∀ x, L x = ∑ i, ∑ j, Y i j • E i j x := by
    intro x; simp [L]
  have hLT : ∀ x ∈ T, L x ∈ T := by
    intro x hx
    rw [hL]
    refine T.sum_mem (fun i _ => T.sum_mem (fun j _ => ?_))
    by_cases hij : ε i = ε j
    · exact T.smul_mem _ (hT i j hij x hx)
    · rw [((inK_iff Y).1 hY).2 i j hij, zero_smul]
      exact T.zero_mem
  let C : (S.comap Vs.subtype) →L[ℂ] Vs :=
    LinearMap.toContinuousLinearMap (L ∘ₗ (S.comap Vs.subtype).subtype)
  have hK : LipschitzOnWith ‖C‖₊ L (S.comap Vs.subtype) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hC : L x - L y = C (⟨x, hx⟩ - ⟨y, hy⟩) := by
      rw [map_sub]; rfl
    rw [dist_eq_norm, dist_eq_norm, hC, coe_nnnorm]
    refine (C.le_opNorm _).trans (le_of_eq ?_)
    rfl
  have hmemS : ∀ t : ℝ, σ (NormedSpace.exp ((t : ℂ) • Y)) (u : H) ∈ S :=
    fun t => hS _ (exp_mem_K hY t) _ (hTS ⟨u, hu, rfl⟩)
  let f : ℝ → Vs := fun t => ⟨σ (NormedSpace.exp ((t : ℂ) • Y)) (u : H), hle (hmemS t)⟩
  have hf : ∀ t, HasDerivAt f (L (f t)) t := by
    intro t
    apply hasDerivAt_of_hasDerivAt_coe Vs f (L (f t)) t
    rw [hL]
    exact hasDerivAt_of_hasDerivAt_shift (fun s : ℝ => σ (NormedSpace.exp ((s : ℂ) • Y))) (group_add hσ hY.1) (u : H) _ t
      (hE Y hY.1 (f t))
  have h0 : f 0 ∈ T := by
    have : f 0 = u := Subtype.ext (group_zero hσ Y u)
    rw [this]; exact hu
  have key := mem_of_hasDerivAt_linear_of_invariant T L hLT (S.comap Vs.subtype) (fun x hx => hTle hx) ‖C‖₊ hK f
    (fun t => hmemS t) hf h0 1
  refine ⟨f 1, key, ?_⟩
  show σ (NormedSpace.exp (((1 : ℝ) : ℂ) • Y)) (u : H) = σ g (u : H)
  rw [Complex.ofReal_one, one_smul, hexp]
end GlobalTheory.KTypeHighest
