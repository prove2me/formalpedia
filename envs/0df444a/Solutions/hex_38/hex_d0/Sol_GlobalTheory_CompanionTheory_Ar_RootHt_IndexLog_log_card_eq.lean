-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog.log_card_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:53:06.230331+00:00
-- url     : https://prove2.me/submissions/a6ddd071-9cad-40ad-ad34-08ab14bfd197

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_23.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseHeight
import Definitions.hex_c3.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogCardQuotientBound
import Theorems.hex_9b.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_IndexLog_card_quot_mul_absNorm
import Theorems.hex_e8.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_IndexLog_support_log_finite
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_63.hex_96.Thm_P2M_GroundTheory_Heights__Heights_finsum_log_eq_log_finprod_4287d2cc8f03
import Theorems.hex_5a.hex_26.Thm_P2M_GroundTheory_Heights__Heights_hasFiniteMulSupport_iSup_place_6bf3c48ba8b2
import Theorems.hex_ec.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_iSup_place_pos_10fee29093fa
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (𝓞 L) M] (φ : M →ₗ[𝓞 L] L) {n : ℕ} (g : Fin n → M)
    (hg : Submodule.span (𝓞 L) (Set.range g) = ⊤) (s : M) (hs : φ s ≠ 0) :
    Real.log (Nat.card (M ⧸ (Submodule.span (𝓞 L) {φ s}).comap φ)) =
      ∑ᶠ v : FinitePlace L, (Real.log (⨆ i, v (φ (g i))) - Real.log (v (φ s))) := by
  classical
  set y : Fin n → L := fun i ↦ φ (g i) with hydef
  have hy0 : y ≠ 0 := by
    intro h
    apply hs
    have hs' : s ∈ Submodule.span (𝓞 L) (Set.range g) := hg ▸ Submodule.mem_top
    have hle : Submodule.span (𝓞 L) (Set.range g) ≤ LinearMap.ker φ :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact congrFun h i)
    exact hle hs'
  obtain ⟨⟨b, hb⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 L)) y
  choose z hz using hint
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbL : (b : L) ≠ 0 := by rwa [Ne, RingOfIntegers.coe_eq_zero_iff]
  have hzy : ∀ i, ((z i : 𝓞 L) : L) = (b : L) * y i := fun i ↦ by
    have h := hz i
    simp only [Algebra.smul_def] at h
    exact h

  have hint' : ∀ x, ∃ r : 𝓞 L, (r : L) = (b : L) * φ x := by
    intro x
    have hx : x ∈ Submodule.span (𝓞 L) (Set.range g) := hg ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact ⟨z i, hzy i⟩
    | zero => exact ⟨0, by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨r₁, h₁⟩ := hp
      obtain ⟨r₂, h₂⟩ := hq
      exact ⟨r₁ + r₂, by rw [map_add, mul_add, ← h₁, ← h₂]; rfl⟩
    | smul c p _ hp =>
      obtain ⟨r, h⟩ := hp
      refine ⟨c * r, ?_⟩
      rw [map_smul, Algebra.smul_def]
      change (c : L) * (r : L) = (b : L) * ((c : L) * φ p)
      rw [h]; ring
  choose ψ₀ hψ₀ using hint'
  let ψ : M →ₗ[𝓞 L] 𝓞 L :=
    { toFun := ψ₀
      map_add' := fun p q ↦ RingOfIntegers.ext (by
        change (ψ₀ (p + q) : L) = (ψ₀ p : L) + (ψ₀ q : L)
        rw [hψ₀, hψ₀, hψ₀, map_add, mul_add])
      map_smul' := fun c p ↦ RingOfIntegers.ext (by
        change (ψ₀ (c • p) : L) = (c : L) * (ψ₀ p : L)
        rw [hψ₀, hψ₀, map_smul, Algebra.smul_def]
        change (b : L) * ((c : L) * φ p) = _
        ring) }
  have hψ : ∀ x, ((ψ x : 𝓞 L) : L) = (b : L) * φ x := hψ₀
  have hψs0 : ψ s ≠ 0 := fun h ↦ by
    have := hψ s
    rw [h] at this
    exact mul_ne_zero hbL hs (by simpa using this.symm)
  have hcomap : Submodule.comap ψ (Ideal.span {ψ s} : Ideal (𝓞 L)) = (Submodule.span (𝓞 L) {φ s}).comap φ := by
    ext x
    simp only [Submodule.mem_comap, Ideal.mem_span_singleton', Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, ?_⟩
      have h := congrArg (fun t : 𝓞 L ↦ (t : L)) hr
      change (r : L) * (ψ s : L) = (ψ x : L) at h
      rw [hψ, hψ] at h
      rw [Algebra.smul_def]
      change (r : L) * φ s = φ x
      apply mul_left_cancel₀ hbL
      linear_combination h
    · rintro ⟨r, hr⟩
      refine ⟨r, RingOfIntegers.ext ?_⟩
      change (r : L) * (ψ s : L) = (ψ x : L)
      rw [hψ, hψ, ← hr, Algebra.smul_def]
      change (r : L) * ((b : L) * φ s) = (b : L) * ((r : L) * φ s)
      ring
  have hcard := card_quot_mul_absNorm ψ s
  rw [hcomap] at hcard
  have hJ : LinearMap.range ψ = Ideal.span (Set.range fun i ↦ ψ (g i)) := by
    rw [LinearMap.range_eq_map, ← hg, Submodule.map_span, ← Set.range_comp]
    rfl
  have hx0 : (fun i ↦ ψ (g i)) ≠ 0 := by
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hy0
    intro h
    have h2 := hψ (g i0)
    rw [congrFun h i0] at h2
    exact mul_ne_zero hbL hi0 (by simpa [hydef] using h2.symm)
  have hJprod := absNorm_mul_finprod_finitePlace_eq_one hx0
  rw [← hJ] at hJprod
  have hsup : ∀ v : FinitePlace L, ⨆ i, v ((ψ (g i) : 𝓞 L) : L) = v (b : L) * ⨆ i, v (y i) := by
    intro v
    simp_rw [hψ, map_mul]
    exact (Real.mul_iSup_of_nonneg (apply_nonneg v _) _).symm
  simp_rw [hsup] at hJprod
  have hsprod := FinitePlace.prod_eq_inv_abs_norm_int hψs0
  simp_rw [hψ, map_mul] at hsprod
  have hNs : ((Ideal.absNorm (Ideal.span {ψ s} : Ideal (𝓞 L)) : ℕ) : ℝ) =
      |((Algebra.norm ℤ (ψ s) : ℤ) : ℝ)| := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs]
    push_cast
    rfl
  have hnorm0 : |((Algebra.norm ℤ (ψ s) : ℤ) : ℝ)| ≠ 0 := by
    rw [abs_ne_zero, Int.cast_ne_zero, Ne, Algebra.norm_eq_zero_iff]; exact hψs0

  have hvb : ∀ v : FinitePlace L, 0 < v (b : L) := fun v ↦ FinitePlace.pos_iff.mpr hbL
  have hvs : ∀ v : FinitePlace L, 0 < v (φ s) := fun v ↦ FinitePlace.pos_iff.mpr hs
  have hvt : ∀ v : FinitePlace L, 0 < ⨆ i, v (y i) := iSup_place_pos hy0
  have fb : (Function.mulSupport fun v : FinitePlace L ↦ v (b : L)).Finite :=
    FinitePlace.hasFiniteMulSupport hbL
  have fs : (Function.mulSupport fun v : FinitePlace L ↦ v (φ s)).Finite :=
    FinitePlace.hasFiniteMulSupport hs
  have ft : (Function.mulSupport fun v : FinitePlace L ↦ ⨆ i, v (y i)).Finite :=
    hasFiniteMulSupport_iSup_place hy0
  have fbt : (Function.mulSupport fun v : FinitePlace L ↦ v (b : L) * ⨆ i, v (y i)).Finite :=
    (fb.union ft).subset (Function.mulSupport_mul _ _)
  have fbs : (Function.mulSupport fun v : FinitePlace L ↦ v (b : L) * v (φ s)).Finite :=
    (fb.union fs).subset (Function.mulSupport_mul _ _)
  have e1 : ∑ᶠ v : FinitePlace L, (Real.log (⨆ i, v (y i)) - Real.log (v (φ s))) =
      ∑ᶠ v : FinitePlace L, Real.log (v (b : L) * ⨆ i, v (y i)) -
        ∑ᶠ v : FinitePlace L, Real.log (v (b : L) * v (φ s)) := by
    rw [← finsum_sub_distrib (support_log_finite fbt) (support_log_finite fbs)]
    refine finsum_congr fun v ↦ ?_
    rw [Real.log_mul (hvb v).ne' (hvt v).ne', Real.log_mul (hvb v).ne' (hvs v).ne']
    ring
  rw [e1, finsum_log_eq_log_finprod (fun v ↦ mul_pos (hvb v) (hvt v)) fbt,
    finsum_log_eq_log_finprod (fun v ↦ mul_pos (hvb v) (hvs v)) fbs, hsprod]
  set P := ∏ᶠ v : FinitePlace L, v (b : L) * ⨆ i, v (y i) with hP
  set NJ : ℝ := ((Ideal.absNorm (LinearMap.range ψ) : ℕ) : ℝ) with hNJ
  have hNJ0 : NJ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hJprod; exact zero_ne_one hJprod
  have hP0 : P ≠ 0 := fun h ↦ by rw [h, mul_zero] at hJprod; exact zero_ne_one hJprod
  have hc : ((Nat.card (M ⧸ (Submodule.span (𝓞 L) {φ s}).comap φ) : ℕ) : ℝ) * NJ =
      |((Algebra.norm ℤ (ψ s) : ℤ) : ℝ)| := by
    rw [← hNs, ← hcard]; push_cast; rfl
  have hC : ((Nat.card (M ⧸ (Submodule.span (𝓞 L) {φ s}).comap φ) : ℕ) : ℝ) =
      P * |((Algebra.norm ℤ (ψ s) : ℤ) : ℝ)| := by
    linear_combination P * hc - ((Nat.card (M ⧸ (Submodule.span (𝓞 L) {φ s}).comap φ) : ℕ) : ℝ) * hJprod
  rw [hC, Real.log_mul hP0 hnorm0, Real.log_inv]
  ring
end GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog
