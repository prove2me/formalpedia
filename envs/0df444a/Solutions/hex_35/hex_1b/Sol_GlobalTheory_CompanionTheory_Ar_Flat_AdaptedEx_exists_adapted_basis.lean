-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx.exists_adapted_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:57:10.562011+00:00
-- url     : https://prove2.me/submissions/4ceed2e9-8fe7-4515-aab4-d9fdf116d61e

import Mathlib
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Definitions.hex_3e.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HermitianSignatureBasis
import Theorems.hex_b3.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Flat_AdaptedEx_fst_proj
import Theorems.hex_ac.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_AdaptedEx_comp_proj
import Theorems.hex_e8.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_AdaptedEx_dual_frame
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_mem
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx
namespace GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (K W : Type) [Field K] [CharZero K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (ρ : 𝓞 E →+* Module.End K W) (ρH : 𝓞 E →+* Module.End K (W × Module.Dual K W)) (bar : 𝓞 E ≃+* 𝓞 E) (σ σ' : E →+* K) (p q : ℕ) (v : Fin p → W) (w : Fin q → W), (∀ a y, (ρH a y).1 = ρ a y.1) → (∀ a φ, ρH a (0, φ) = (0, φ ∘ₗ ρ (bar a))) → (∀ a : 𝓞 E, σ' (a : E) = σ (bar a : 𝓞 E)) → (∀ a, bar (bar a) = a) → LinearIndependent K v → Submodule.span K (Set.range v) = HT.eigSp ρ σ → LinearIndependent K w → Submodule.span K (Set.range w) = HT.eigSp ρ σ' → ∃ u, IsAdapted ρH σ v w u ∧ LinearIndependent K u ∧ Submodule.span K (Set.range u) = HT.eigSp ρH σ := by
  intro E _ _ K W _ _ _ _ _ ρ ρH bar σ σ' p q v w hact hinr hσσ' hbar hv hvs hw hws
  classical
  obtain ⟨f, hf1, hf2, hf4⟩ := dual_frame hw hws
  let u : Fin (p + q) → W × Module.Dual K W :=
    Fin.addCases (fun i => HT.eigProj ρH σ (v i, 0)) (fun j => ((0 : W), f j))
  have hul : ∀ i, u (Fin.castAdd q i) = HT.eigProj ρH σ (v i, 0) := fun i => by simp [u]
  have hur : ∀ j, u (Fin.natAdd p j) = ((0 : W), f j) := fun j => by simp [u]
  have hvm : ∀ i, v i ∈ HT.eigSp ρ σ := fun i => hvs ▸ Submodule.subset_span ⟨i, rfl⟩
  have hu1 : ∀ i, (u (Fin.castAdd q i)).1 = v i := fun i => by
    rw [hul, fst_proj hact]
    exact HT.LatBasic.eigProj_of_mem (hvm i)
  have hueig : ∀ i, u i ∈ HT.eigSp ρH σ := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      rw [hul]
      exact HT.LatBasic.eigProj_mem _ _ _
    | right j =>
      rw [hur, HT.LatBasic.mem_eigSp]
      intro a
      have h1 := hf4 j (bar a)
      rw [hσσ', hbar] at h1
      rw [hinr, h1]
      simp
  have had : IsAdapted ρH σ v w u := by
    unfold IsAdapted
    exact ⟨hueig, hu1, fun j => ⟨by rw [hur], fun j' => by rw [hur]; exact hf2 j j'⟩⟩
  refine ⟨u, had, ?_, le_antisymm ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_add] at hg
    have h1 : ∑ i, g (Fin.castAdd q i) • v i = 0 := by
      have h := congrArg Prod.fst hg
      simpa [Prod.fst_sum, hu1, hur] using h
    have hc := Fintype.linearIndependent_iff.1 hv _ h1
    have h3 : ∑ j, g (Fin.natAdd p j) • f j = 0 := by
      have h := congrArg Prod.snd hg
      simpa [Prod.snd_sum, hur, hc] using h
    have hd : ∀ j', g (Fin.natAdd p j') = 0 := fun j' => by
      have h := LinearMap.congr_fun h3 (w j')
      simpa [LinearMap.sum_apply, hf2] using h
    intro i
    induction i using Fin.addCases with
    | left i => exact hc i
    | right j => exact hd j
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hueig i
  · intro y hye
    have hy1 : y.1 ∈ Submodule.span K (Set.range v) := by
      rw [hvs]
      refine HT.LatBasic.mem_eigSp.2 fun a => ?_
      rw [← hact, HT.LatBasic.mem_eigSp.1 hye a]
      rfl
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hy1
    obtain ⟨z, hz⟩ : ∃ z, z = y - ∑ i, c i • u (Fin.castAdd q i) := ⟨_, rfl⟩
    have hze : z ∈ HT.eigSp ρH σ := by
      rw [hz]
      exact Submodule.sub_mem _ hye (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hueig _))
    have hz1 : z.1 = 0 := by
      rw [hz, Prod.fst_sub, Prod.fst_sum, sub_eq_zero, ← hc]
      simp [hu1]
    have hzz : ((0 : W), z.2) = z := Prod.ext hz1.symm rfl
    have hcomp : z.2 ∘ₗ HT.eigProj ρ σ' = z.2 := comp_proj hinr hσσ' hbar (hzz.symm ▸ hze)
    have hd : z.2 = ∑ j, z.2 (w j) • f j := by
      ext x
      have h1 := LinearMap.congr_fun hcomp x
      rw [LinearMap.comp_apply, hf1, map_sum] at h1
      rw [← h1]
      simp [LinearMap.sum_apply, mul_comm]
    have e2 : ∑ j, z.2 (w j) • (((0 : W), f j) : W × Module.Dual K W) = z := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum, hz1]
      · rw [Prod.snd_sum]
        simpa using hd.symm
    have e3 : y = ∑ i, (Fin.addCases c (fun j => z.2 (w j)) i : K) • u i := by
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, hur]
      rw [e2, hz]
      abel
    rw [e3]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx
