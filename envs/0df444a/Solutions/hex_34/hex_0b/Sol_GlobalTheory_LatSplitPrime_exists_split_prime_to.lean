-- Prove2me | solution 1 for GlobalTheory.LatSplitPrime.exists_split_prime_to
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:52:03.98249+00:00
-- url     : https://prove2.me/submissions/48494632-9865-4c9c-9358-f918ed9b9caf

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo
import Theorems.hex_47.hex_f9.Thm_GlobalTheory_LatSplitPrime_sum_orth
import Theorems.hex_0e.hex_0f.Thm_GlobalTheory_LatSplitPrime_not_forall_pos
import Theorems.hex_64.hex_19.Thm_GlobalTheory_LatSplitPrime_exists_proj
import Theorems.hex_18.hex_33.Thm_GlobalTheory_LatSplitPrime_exists_nat_mul
import Theorems.hex_b1.hex_a2.Thm_GlobalTheory_LatSplitPrime_exists_family
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_LatSplitPrime_trace_eq_sum_re
import Theorems.hex_1a.hex_33.Thm_GlobalTheory_HermModel_herm_add_right
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_HermModel_herm_smul_left
import Theorems.hex_ce.hex_f8.Thm_GlobalTheory_HermModel_herm_smul_right
import Theorems.hex_d7.hex_d4.Thm_GlobalTheory_HermModel_rank_integral_selfDual
import Theorems.hex_83.hex_af.Thm_GlobalTheory_HermSign_signature_of_model
import Theorems.hex_48.hex_cd.Thm_GlobalTheory_OneSpace_cc_rt
import Theorems.hex_c2.hex_57.Thm_GlobalTheory_OneSpace_conj_of_sq
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_OneSpace_emb_cc
import Theorems.hex_6e.hex_bd.Thm_GlobalTheory_OneSpace_emb_rt_sq
import Theorems.hex_60.hex_19.Thm_GlobalTheory_OneSpace_gram_conj
import Theorems.hex_df.hex_d8.Thm_GlobalTheory_OneSpace_rt_ne
import Theorems.hex_c8.hex_57.Thm_GlobalTheory_exists_herm_coord_of_datum
import Theorems.hex_93.hex_fd.Thm_P2M_GlobalTheory_OneSpace_rt_sq__7b7c62802849
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatSplitPrime
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {M : Type} [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M]
  {σ : 𝓞 E →+* 𝓞 E} {r : ℕ}
namespace GlobalTheory.LatSplitPrime
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (q : ℕ), q.Prime → ¬ q ∣ 2 * H.d * (discr E).natAbs → ∃ (Lp Lm : Submodule (𝓞 E) D.La) (N : ℕ), ¬ q ∣ N ∧ (∀ v : D.La, N • v ∈ Lp ⊔ Lm) ∧ (∀ a ∈ Lp, ∀ b ∈ Lm, D.EF a b = 0) ∧ (∀ a ∈ Lp, 0 ≤ H.rt0.im * D.EF (H.w0 • a) a) ∧ ∀ a ∈ Lm, H.rt0.im * D.EF (H.w0 • a) a ≤ 0 := by
  intro E _ _ _ H D q hq hqd
  have := D.fin
  have hd0 : (0 : ℝ) < H.d := by exact_mod_cast H.d_prime.pos
  have hdE : (H.d : E) ≠ 0 := by exact_mod_cast H.d_prime.ne_zero
  have hΔ : discr E ≠ 0 := discr_ne_zero E
  have hΔE : (discr E : E) ≠ 0 := by exact_mod_cast hΔ
  have hrt := GlobalTheory.OneSpace.rt_sq' H
  have hcc := GlobalTheory.OneSpace.cc_rt H
  have him : H.rt0.im ≠ 0 := fun h0 => by
    have := congrArg Complex.re H.sqrt_neg_disc_sq
    simp [pow_two, h0] at this
    nlinarith [mul_self_nonneg H.rt0.re]
  obtain ⟨ε, hε, hεi⟩ : ∃ ε : ℤ, ε * ε = 1 ∧ (ε : ℝ) * H.rt0.im < 0 := by
    rcases lt_or_gt_of_ne him with h | h
    · exact ⟨1, rfl, by simpa using h⟩
    · exact ⟨-1, rfl, by simpa using h⟩
  have hεE : (ε : E) * ε = 1 := by exact_mod_cast hε
  have hε0 : (ε : E) ≠ 0 := left_ne_zero_of_mul_eq_one hεE
  set ξ : E := ε * (H.rt : E) / ((discr E : E) ^ 2 * H.d) with hξdef
  have hξ : FD.cc ξ = -ξ := by
    have h1 : IsCMField.complexConj E (H.rt : E) = -(H.rt : E) := hcc
    simp only [hξdef, FD.cc, map_div₀, map_mul, map_pow, map_intCast, map_natCast, h1]
    ring
  have hξ0 : ξ ≠ 0 :=
    div_ne_zero (mul_ne_zero hε0 (GlobalTheory.OneSpace.rt_ne H)) (mul_ne_zero (pow_ne_zero _ hΔE) hdE)
  obtain ⟨G, φ, hM⟩ := GlobalTheory.exists_herm_coord_of_datum E H D ξ hξ hξ0 _ rfl
  obtain ⟨-, -, hint, hdual⟩ := rank_integral_selfDual E H D _ ξ G φ hξ hM
  have hsig : ∀ τ : E →+* ℂ, ∃ Q : Matrix (Fin (D.p + D.q)) (Fin (D.p + D.q)) ℂ, Q.det ≠ 0 ∧
      FD.gram τ G Q = Matrix.diagonal fun a : Fin (D.p + D.q) => ((FD.sgn D.p (a : ℕ) : ℝ) : ℂ) := by
    have key : ∀ τ : E →+* ℂ, τ (H.rt : E) = H.rt0 → _ := fun τ hτ =>
      (GlobalTheory.HermSign.signature_of_model E H D _ ξ G φ hξ hM τ hτ).2 (by
        have e : τ ξ = ((ε / ((discr E : ℝ) ^ 2 * H.d) : ℝ) : ℂ) * H.rt0 := by
          simp only [hξdef, map_div₀, map_mul, map_pow, map_intCast, map_natCast, hτ]
          push_cast
          ring
        have hΔR : (discr E : ℝ) ≠ 0 := by exact_mod_cast hΔ
        rw [e, Complex.im_ofReal_mul, div_mul_eq_mul_div]
        exact div_neg_of_neg_of_pos hεi (by positivity))
    intro τ
    have h1 : τ (H.rt : E) ^ 2 = H.rt0 ^ 2 := by rw [GlobalTheory.OneSpace.emb_rt_sq, H.sqrt_neg_disc_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · exact key τ h
    · exact GlobalTheory.OneSpace.gram_conj τ G _ (key (ComplexEmbedding.conjugate τ) (by
        rw [ComplexEmbedding.conjugate_coe_eq,
          GlobalTheory.OneSpace.conj_of_sq H.d_prime.pos (GlobalTheory.OneSpace.emb_rt_sq H τ), h, neg_neg]))
  obtain ⟨hinj, hspan, hG, -, hEF⟩ := hM
  have hsm : ∀ (a : 𝓞 E) (x : D.La), φ (a • x) = (a : E) • φ x := fun a x => by
    rw [map_smul]; rfl
  have hI : ∀ x y, ∃ c : 𝓞 E, (c : E) = FD.herm G (φ x) (φ y) := fun x y => by
    obtain ⟨c, hc⟩ : ∃ c : 𝓞 E, algebraMap (𝓞 E) E c = (discr E : E) * (ξ * FD.herm G (φ x) (φ y)) :=
      ⟨⟨_, hint x y⟩, rfl⟩
    refine ⟨-(ε * discr E * H.rt) * c, ?_⟩
    change algebraMap (𝓞 E) E _ = _
    rw [map_mul, map_neg, map_mul, map_mul, map_intCast, map_intCast, hc]
    change -((ε : E) * discr E * (H.rt : E)) * ((discr E : E) * (ξ * FD.herm G (φ x) (φ y))) = _
    rw [hξdef]
    field_simp
    linear_combination (-(FD.herm G (φ x) (φ y)) * (H.rt : E) ^ 2) * hεE - FD.herm G (φ x) (φ y) * hrt
  choose h₀ hh₀ using hI
  have hbar : ∀ a : 𝓞 E, ((H.bar a : 𝓞 E) : E) = FD.cc (a : E) := H.bar_eq
  let σ : 𝓞 E →+* 𝓞 E := H.bar
  let h : D.La →ₗ[𝓞 E] D.La →ₛₗ[σ] 𝓞 E := LinearMap.mk₂'ₛₗ (RingHom.id _) σ h₀
    (fun x y z => RingOfIntegers.ext (by
      rw [RingOfIntegers.coe_eq_algebraMap (_ + _), map_add]
      simp [hh₀, FD.herm, add_mul, Finset.sum_add_distrib]))
    (fun c x y => RingOfIntegers.ext (by
      rw [hh₀, hsm, herm_smul_left, ← hh₀]
      rfl))
    (fun x y z => RingOfIntegers.ext (by
      rw [hh₀, map_add, herm_add_right, ← hh₀, ← hh₀]
      rfl))
    (fun c x y => RingOfIntegers.ext (by
      rw [hh₀, hsm, herm_smul_right, ← hh₀, ← hbar, mul_comm]
      rfl))
  have hh : ∀ x y, (h x y : E) = FD.herm G (φ x) (φ y) := hh₀
  have hσ : ∀ a, σ (σ a) = a := fun a => RingOfIntegers.ext (by
    change ((H.bar (H.bar a) : 𝓞 E) : E) = a
    rw [H.bar_eq, H.bar_eq, IsCMField.complexConj_apply_apply])
  have hs : ∀ x y, σ (h x y) = h y x := fun x y => RingOfIntegers.ext (by
    change ((H.bar (h x y) : 𝓞 E) : E) = _
    rw [hbar, hh, hh, FD.herm, FD.herm, Finset.sum_comm]
    have hG' : ∀ a b, IsCMField.complexConj E (G a b) = G b a := hG
    simp only [FD.cc, map_sum, map_mul, hG', IsCMField.complexConj_apply_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
  have hρ : σ H.rt = -H.rt := RingOfIntegers.ext (by
    change ((H.bar H.rt : 𝓞 E) : E) = _
    rw [hbar, hcc]
    rfl)
  have hco : (2 * H.d * (discr E).natAbs).Coprime q := ((Nat.Prime.coprime_iff_not_dvd hq).2 hqd).symm
  have hρq : IsCoprime (2 * H.rt) (q : 𝓞 E) := by
    have h1 : IsCoprime ((2 * H.d : ℕ) : 𝓞 E) (q : 𝓞 E) := Nat.Coprime.cast (Nat.Coprime.coprime_mul_right hco)
    refine h1.of_isCoprime_of_dvd_left ⟨-H.rt, ?_⟩
    push_cast
    linear_combination 2 * H.rt_sq
  have hD0 : IsCoprime (q : ℤ) (discr E ^ 2 * H.d) := by
    have h1 : IsCoprime (discr E) (q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact Nat.Coprime.coprime_mul_left hco
    have h2 : IsCoprime (H.d : ℤ) (q : ℤ) :=
      Nat.Coprime.cast (Nat.Coprime.coprime_mul_left (Nat.Coprime.coprime_mul_right hco))
    exact (h1.pow_left.mul_left h2).symm
  have hqE : (q : E) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hperf : ∀ x, (∀ y, (q : 𝓞 E) ∣ h x y) → ∃ z, x = (q : 𝓞 E) • z := fun x hx => by
    obtain ⟨z, hz⟩ := (hdual ((q : E)⁻¹ • φ x)).1 fun y => by
      obtain ⟨c, hc⟩ := hx y
      have e1 : (discr E ^ 2 * H.d : ℤ) * D.EF x y = q * Algebra.trace ℤ (𝓞 E) (ε * H.rt * c) := by
        have : (((discr E ^ 2 * H.d : ℤ) * D.EF x y : ℤ) : ℚ) =
            ((q * Algebra.trace ℤ (𝓞 E) (ε * H.rt * c) : ℤ) : ℚ) := by
          have ht : ∀ (n : ℤ) (z : E), (n : ℚ) * Algebra.trace ℚ E z = Algebra.trace ℚ E (n * z) := fun n z => by
            rw [← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]
          rw [Int.cast_mul, Int.cast_mul (q : ℤ), hEF, Algebra.coe_trace_int, ← hh, hc, ht, ht, hξdef]
          congr 1
          simp only [map_intCast, map_mul, map_natCast, RingOfIntegers.coe_eq_algebraMap]
          push_cast
          field_simp
        exact_mod_cast this
      obtain ⟨n, hn⟩ := hD0.dvd_of_dvd_mul_left ⟨_, e1⟩
      refine ⟨n, ?_⟩
      have e2 : ξ * FD.herm G ((q : E)⁻¹ • φ x) (φ y) = (q : ℚ)⁻¹ • (ξ * FD.herm G (φ x) (φ y)) := by
        rw [herm_smul_left, Algebra.smul_def, map_inv₀, map_natCast]
        ring
      have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
      rw [e2, map_smul, ← hEF, hn, smul_eq_mul]
      push_cast
      field_simp
    refine ⟨z, hinj ?_⟩
    rw [hsm, hz]
    change _ = algebraMap (𝓞 E) E q • _
    rw [map_natCast, smul_inv_smul₀ hqE]
  obtain ⟨v, ho, hpos, hc⟩ := exists_family h G φ hinj hspan hh hσ hs hq H.rt hρ hρq hperf (Nat.le_add_right _ _)
    hsig D.p le_rfl
  obtain ⟨τ₀⟩ : Nonempty (E →+* ℂ) := inferInstance
  obtain ⟨N, m, hN, hm⟩ := exists_nat_mul hq (fun i => h (v i) (v i))
    (fun i h0 => by have := hpos i τ₀; rw [h0] at this; simp at this) hc
  obtain ⟨π, e, π1, -, -⟩ := exists_proj h v m N (map_natCast σ N) ho hm
  have hval : ∀ a, ∃ c : ℝ, 0 < c ∧ H.rt0.im * D.EF (H.w0 • a) a =
      c * ∑ τ : E →ₐ[ℚ] ℂ, ((τ : E →+* ℂ) (h a a : E)).re := fun a => by
    have hΔR : (discr E : ℝ) ≠ 0 := by exact_mod_cast hΔ
    have hΔQ : (discr E : ℚ) ≠ 0 := by exact_mod_cast hΔ
    have h1 : D.EF ((2 * H.w0) • a) a = D.EF ((1 + H.rt) • a) a := by rw [H.two_weight_eq_one_add_root]
    rw [two_mul, add_smul, add_smul, one_smul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      D.alt, zero_add] at h1
    have h2 := hEF (H.rt • a) a
    have h3 : ξ * FD.herm G (φ (H.rt • a)) (φ a) = (-(ε : ℚ) / (discr E : ℚ) ^ 2) • (h a a : E) := by
      have h5 : ξ * (H.rt : E) = -(ε : E) / (discr E : E) ^ 2 := by
        rw [hξdef, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hΔE) hdE) (pow_ne_zero _ hΔE)]
        linear_combination (ε * (discr E : E) ^ 2) * hrt
      rw [hsm, herm_smul_left, hh, Algebra.smul_def, ← mul_assoc, h5]
      simp only [map_div₀, map_neg, map_pow, map_intCast]
    rw [h3, ← h1, map_smul (Algebra.trace ℚ E), smul_eq_mul] at h2
    have h4 := congrArg (Rat.cast : ℚ → ℝ) h2
    push_cast at h4
    rw [trace_eq_sum_re] at h4
    refine ⟨-(ε * H.rt0.im) / (2 * (discr E : ℝ) ^ 2), div_pos (by linarith) (by positivity), ?_⟩
    linear_combination (H.rt0.im / 2) * h4
  refine ⟨Submodule.span _ (Set.range v), perp h v, N, hN, fun x => ?_, fun a ha b hb => ?_, fun a ha => ?_,
    fun a ha => ?_⟩
  · have : N • x = ∑ i, (m i * h x (v i)) • v i + π x := by
      rw [e, Nat.cast_smul_eq_nsmul]
      abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) (π1 x)
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ha
    have h1 : h (∑ i, c i • v i) b = 0 := by
      rw [← hs, map_sum, Finset.sum_eq_zero fun i _ => by rw [map_smulₛₗ, hb i, smul_zero], map_zero]
    have h2 := hEF (∑ i, c i • v i) b
    rw [← hh, h1] at h2
    generalize ∑ i, c i • v i = z at h2 ⊢
    simpa using h2
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ha
    obtain ⟨t, ht, e1⟩ := hval (∑ i, c i • v i)
    rw [e1]
    refine mul_nonneg ht.le (Finset.sum_nonneg fun τ _ => ?_)
    rw [sum_orth h c v ho, RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have e2 : algebraMap (𝓞 E) E (σ (c i)) = FD.cc (algebraMap (𝓞 E) E (c i)) := hbar (c i)
    rw [map_mul, map_mul, map_mul, map_mul, e2, GlobalTheory.OneSpace.emb_cc, Complex.mul_conj, Complex.re_ofReal_mul]
    exact mul_nonneg (Complex.normSq_nonneg _) (hpos i _).le
  · obtain ⟨t, ht, e1⟩ := hval a
    rw [e1]
    refine mul_nonpos_of_nonneg_of_nonpos ht.le (Finset.sum_nonpos fun τ _ => not_lt.1 fun hlt => ?_)
    obtain ⟨Q, hQ, hQ'⟩ := hsig τ
    refine not_forall_pos E _ _ G τ Q hQ hQ' (fun i => φ (Fin.cons (α := fun _ => D.La) a v i)) (fun i j hij => ?_)
      fun i => ?_
    · rw [← hh]
      have : h (Fin.cons (α := fun _ => D.La) a v i) (Fin.cons (α := fun _ => D.La) a v j) = 0 := by
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j => exact ha j
        | succ i =>
          induction j using Fin.cases with
          | zero => exact (hs a (v i)).symm.trans (by rw [ha i, map_zero])
          | succ j => exact ho i j fun hh => hij (by rw [hh])
      rw [this]
      rfl
    · rw [← hh]
      induction i using Fin.cases with
      | zero => exact hlt
      | succ i => exact hpos i _
end GlobalTheory.LatSplitPrime
