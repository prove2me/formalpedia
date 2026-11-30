-- Prove2me | solution 2 for GlobalTheory.FinTranslate.eventually_fin_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T03:04:26.539073+00:00
-- url     : https://prove2.me/submissions/48360282-7908-4fac-99d5-3cb6a93fa8da

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinTranslate
open GlobalTheory.WeilVacMove
open Filter Topology in
theorem no_small_aux (z : ℂ) (hz : ‖z‖ = 1) (h : ∀ n : ℕ, ‖z ^ n - 1‖ < 1) : z = 1 := by
  set θ := Complex.arg z with hθ
  have hz' : z = Complex.exp (θ * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this; simpa using this.symm
  have hcos : ∀ n : ℕ, 0 < Real.cos (n * θ) := by
    intro n
    have h1 := h n
    have h2 : (z ^ n).re = Real.cos (n * θ) := by
      rw [hz', ← Complex.exp_nat_mul, ← mul_assoc]
      rw [show (n : ℂ) * (θ : ℂ) * Complex.I = ((n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.exp_ofReal_mul_I_re]
    have h3 : |(z ^ n - 1).re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
    rw [Complex.sub_re, Complex.one_re, h2] at h3
    have := (abs_lt.1 h3).1
    linarith
  by_contra hne
  have hθ0 : θ ≠ 0 := by
    intro h0; apply hne; rw [hz', h0]; simp
  have hpos : 0 < |θ| := abs_pos.2 hθ0
  have hle : |θ| ≤ Real.pi := by
    rw [abs_le]; exact ⟨by linarith [Complex.neg_pi_lt_arg z], Complex.arg_le_pi z⟩
  set n : ℕ := ⌈(Real.pi / 2) / |θ|⌉₊ with hn
  have hn1 : Real.pi / 2 ≤ n * |θ| := by
    have := Nat.le_ceil ((Real.pi / 2) / |θ|)
    rw [div_le_iff₀ hpos] at this; exact this
  have hn2 : (n : ℝ) * |θ| < Real.pi / 2 + |θ| := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (Real.pi / 2) / |θ| by positivity)
    have h' : (n : ℝ) * |θ| < ((Real.pi / 2) / |θ| + 1) * |θ| := mul_lt_mul_of_pos_right this hpos
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at h'; exact h'
  have hc := hcos n
  rw [← Real.cos_abs, abs_mul, Nat.abs_cast] at hc
  have := Real.cos_nonpos_of_pi_div_two_le_of_le hn1 (by linarith)
  linarith

open Filter Topology in
theorem nsmul_nhds_aux (K : Type) [Field K] [NumberField K] (W : Set (FiniteAdeleRing (𝓞 K) K))
    (hW : W ∈ 𝓝 0) : ∃ U ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 K) K), U ⊆ W ∧ ∀ x ∈ U, ∀ n : ℕ, n • x ∈ U := by
  have hopen : ∀ v : HeightOneSpectrum (𝓞 K),
      IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := fun _ => Valued.isOpen_valuationSubring _
  let f := RestrictedProduct.structureMap (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) cofinite
  have e := RestrictedProduct.nhds_zero_eq_map_structureMap
    (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (B := fun v => v.adicCompletionIntegers K) hopen
  have hW' : f ⁻¹' W ∈ 𝓝 (0 : Π v : HeightOneSpectrum (𝓞 K), v.adicCompletionIntegers K) := by
    have : W ∈ 𝓝 (f 0) := hW
    rw [e] at this; exact this
  have hb : ∀ v : HeightOneSpectrum (𝓞 K), (𝓝 (0 : v.adicCompletionIntegers K)).HasBasis (fun _ => True)
      (fun γ : (MonoidWithZeroHom.ValueGroup₀ (MonoidWithZeroHom.ofClass (Valued.v (R := v.adicCompletion K))))ˣ =>
        Subtype.val ⁻¹' {x : v.adicCompletion K | Valued.v.restrict x < γ.1}) := by
    intro v
    have h := (Valued.hasBasis_nhds_zero (v.adicCompletion K) _).comap
      (Subtype.val : v.adicCompletionIntegers K → v.adicCompletion K)
    have e0 : 𝓝 (0 : v.adicCompletionIntegers K) =
        Filter.comap Subtype.val (𝓝 (0 : v.adicCompletion K)) := by
      rw [nhds_subtype_eq_comap]; rfl
    rw [e0]; exact h
  have hpi := Filter.hasBasis_pi hb
  rw [nhds_pi] at hW'
  obtain ⟨⟨I, γ⟩, ⟨hI, -⟩, hsub⟩ := hpi.mem_iff.1 hW'
  set P := I.pi fun i => Subtype.val ⁻¹' {x : i.adicCompletion K | Valued.v.restrict x < (γ i).1} with hP
  have hPn : P ∈ 𝓝 (0 : Π v : HeightOneSpectrum (𝓞 K), v.adicCompletionIntegers K) := by
    rw [nhds_pi]; exact hpi.mem_of_mem ⟨hI, fun _ _ => trivial⟩
  have hPs : ∀ x ∈ P, ∀ n : ℕ, n • x ∈ P := by
    intro x hx n i hi
    have hxi := hx i hi
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hxi ⊢
    induction n with
    | zero =>
      simp only [zero_smul, Pi.zero_apply, ZeroMemClass.coe_zero, map_zero]
      exact zero_lt_iff.2 (γ i).ne_zero
    | succ n ih =>
      rw [succ_nsmul, Pi.add_apply, AddMemClass.coe_add]
      exact Valuation.map_add_lt _ ih hxi
  refine ⟨f '' P, ?_, ?_, ?_⟩
  · have key : f '' P ∈ Filter.map f (𝓝 0) :=
      Filter.mem_map.2 (Filter.mem_of_superset hPn (Set.subset_preimage_image f P))
    rw [← e] at key; exact key
  · rintro _ ⟨x, hx, rfl⟩; exact hsub hx
  · rintro _ ⟨x, hx, rfl⟩ n
    exact ⟨n • x, hPs x hx n, rfl⟩
theorem solution {F : Type} [Field F] [NumberField F] {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ) :
    ∀ᶠ c : Af F in 𝓝 0, ψ (pairA F 0 c) = 1 := by
  have hc : Continuous fun c : Af F => ψ (pairA F 0 c) :=
    hψ.1.comp (continuous_const.prodMk continuous_id)
  have hW : {c : Af F | ‖ψ (pairA F 0 c) - 1‖ < 1} ∈ 𝓝 (0 : Af F) := by
    apply IsOpen.mem_nhds (isOpen_lt (continuous_norm.comp (hc.sub continuous_const)) continuous_const)
    show ‖ψ (pairA F 0 0) - 1‖ < 1
    rw [show pairA F 0 0 = 0 from rfl, AddChar.map_zero_eq_one, sub_self, norm_zero]
    exact one_pos
  obtain ⟨U, hU, hUW, hUn⟩ := nsmul_nhds_aux F _ hW
  filter_upwards [hU] with c hc'
  apply no_small_aux _ (hψ.2.1 _)
  intro n
  have h1 := hUW (hUn c hc' n)
  have h2 : pairA F 0 (n • c) = n • pairA F 0 c := by
    show ((0 : Ainf F), n • c) = n • ((0 : Ainf F), c)
    rw [Prod.smul_mk, smul_zero]
  simp only [Set.mem_setOf_eq] at h1
  rw [h2, AddChar.map_nsmul_eq_pow] at h1
  exact h1

