-- Prove2me | solution 1 for P2M_Formalism_L2_Pj_span_eq_of_mul_bar__f7e633123fd5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:08:58.912259+00:00
-- url     : https://prove2.me/submissions/3e1d3b9f-fed4-40dd-be33-62abbb3b3406

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
section Gen
variable {R : Type} [CommRing R] [IsDedekindDomain R]
private theorem tensor_exists_basis_expansion_lemma (f : R →+* R) {I J : Ideal R} {g h a : R} (hgh : g * h ≠ 0)
    (hprod : (I * J) * (I * J).map f = Ideal.span {g * h})
    (hcop : (I * J) ⊔ (I * J).map f = ⊤)
    (hg : g ∈ I) (hfg : f g = g) (hh : h ∈ J) (hfh : f h = h)
    (ha : a ∈ I) (hn : a * f a = g) : Ideal.span {a} = I := by
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hgh
  have hcopI : I ⊔ I.map f = ⊤ := by
    rw [eq_top_iff, ← hcop]
    exact sup_le_sup Ideal.mul_le_left (Ideal.map_mono Ideal.mul_le_left)
  have hcopJ : J ⊔ J.map f = ⊤ := by
    rw [eq_top_iff, ← hcop]
    exact sup_le_sup Ideal.mul_le_right (Ideal.map_mono Ideal.mul_le_right)
  have hgf : g ∈ I.map f := by
    rw [← hfg]; exact Ideal.mem_map_of_mem f hg
  have hhf : h ∈ J.map f := by
    rw [← hfh]; exact Ideal.mem_map_of_mem f hh
  have hleI : Ideal.span {g} ≤ I * I.map f := by
    rw [Ideal.mul_eq_inf_of_coprime hcopI, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_inf.2 ⟨hg, hgf⟩
  have hleJ : Ideal.span {h} ≤ J * J.map f := by
    rw [Ideal.mul_eq_inf_of_coprime hcopJ, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_inf.2 ⟨hh, hhf⟩
  obtain ⟨X, hX⟩ := Ideal.dvd_iff_le.2 hleI
  obtain ⟨Y, hY⟩ := Ideal.dvd_iff_le.2 hleJ
  have hne : I * J * (I.map f * J.map f) ≠ 0 := by
    rw [← Ideal.map_mul, hprod, ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hgh
  have h1 : I * J * (I.map f * J.map f) * (X * Y) = I * J * (I.map f * J.map f) * 1 := by
    calc I * J * (I.map f * J.map f) * (X * Y) = (I * I.map f * X) * (J * J.map f * Y) := by ring
      _ = Ideal.span {g} * Ideal.span {h} := by rw [hX, hY]
      _ = I * J * (I.map f * J.map f) * 1 := by
        rw [Ideal.span_singleton_mul_span_singleton, ← hprod, Ideal.map_mul, mul_one]
  have hXY : X * Y = 1 := mul_left_cancel₀ hne h1
  have hX1 : X = ⊤ := by
    rw [eq_top_iff, ← Ideal.one_eq_top, ← hXY]; exact Ideal.mul_le_left
  have hgI : Ideal.span {g} = I * I.map f := by rw [hX, hX1, Ideal.mul_top]
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.2 (Ideal.span_le.2 (Set.singleton_subset_iff.2 ha))
  have hfa : Ideal.span {f a} = I.map f * C.map f := by
    rw [← Ideal.map_mul, ← hC, Ideal.map_span, Set.image_singleton]
  have hne2 : I * I.map f ≠ 0 := by
    rw [← hgI, ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hg0
  have h2 : I * I.map f * (C * C.map f) = I * I.map f * 1 := by
    calc I * I.map f * (C * C.map f) = (I * C) * (I.map f * C.map f) := by ring
      _ = Ideal.span {a} * Ideal.span {f a} := by rw [hC, hfa]
      _ = I * I.map f * 1 := by rw [Ideal.span_singleton_mul_span_singleton, hn, hgI, mul_one]
  have hCC : C * C.map f = 1 := mul_left_cancel₀ hne2 h2
  have hC1 : C = ⊤ := by
    rw [eq_top_iff, ← Ideal.one_eq_top, ← hCC]; exact Ideal.mul_le_left
  rw [hC, hC1, Ideal.mul_top]
end Gen
section Comparison₂
variable {D : D7}
variable (T : Core D) (EX : ErrX D) (Tn : ℕ+) (vd : ℕ → ℝ) (aL aF : ℕ → (D.host.E →+* ℂ) × ℕ → ℕ) (nW Dp Dm : ℕ → ℕ)
end Comparison₂
end Formalism.L2.Pj
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {R : Type} [CommRing R] [IsDedekindDomain R]
namespace Formalism.L2.Pj
theorem _root_.solution (bar : R ≃+* R) {I₀ I₁ : Ideal R} {g₀ g₁ a : R} (hg : g₀ * g₁ ≠ 0)
    (hprod : (I₀ * I₁) * (I₀ * I₁).map (bar : R →+* R) = Ideal.span {g₀ * g₁})
    (hcop : (I₀ * I₁) ⊔ (I₀ * I₁).map (bar : R →+* R) = ⊤)
    (hg₀ : g₀ ∈ I₀) (hg₁ : g₁ ∈ I₁) (hb₀ : bar g₀ = g₀) (hb₁ : bar g₁ = g₁)
    (ha : a ∈ I₁) (hn : a * bar a = g₁) : Ideal.span {a} = I₁ := by
  refine tensor_exists_basis_expansion_lemma (bar : R →+* R) (I := I₁) (J := I₀) (g := g₁) (h := g₀) (by rwa [mul_comm]) ?_ ?_
    hg₁ hb₁ hg₀ hb₀ ha hn
  · rw [mul_comm I₁ I₀, mul_comm g₁ g₀]; exact hprod
  · rw [mul_comm I₁ I₀]; exact hcop
end Formalism.L2.Pj
