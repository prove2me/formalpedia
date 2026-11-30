-- Prove2me | solution 1 for GlobalTheory.IwahoriEigen.isAdicComplete_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:07:01.942669+00:00
-- url     : https://prove2.me/submissions/68770f99-327a-45d0-9bba-417f8b88dc65

import Mathlib
import Definitions.hex_3b.hex_fd.Def_Formalism_JacquetSubsetSums_JacquetSubsetSum
import Definitions.hex_67.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IwahoriSubgroup
import Definitions.hex_44.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_PremisesModel
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IwahoriEigenvaluesOfNewton
import Theorems.hex_b4.hex_ef.Thm_GlobalTheory_IwahoriEigen_lt_one_iff_le_exp
import Theorems.hex_45.hex_28.Thm_GlobalTheory_IwahoriEigen_pow_dvd_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.IwahoriEigen
open GlobalTheory.IndefiniteRowSideFullHecke.IwahoriSubgroup Filter Topology WithZero
variable {F : Type} [Field F] [Valued F ℤᵐ⁰]
namespace GlobalTheory.IwahoriEigen
theorem _root_.solution [CompleteSpace F] (π : Int F)
    (hπ : Valued.v (π : F) = WithZero.exp (-1 : ℤ)) : IsAdicComplete (Ideal.span {π}) (Int F) := by
  have hπ1 : Valued.v (π : F) < 1 := (lt_one_iff_le_exp _).2 hπ.le
  have hπ0 : (π : F) ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · simp only [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, pow_dvd_iff] at hx
    by_contra h0
    have h1 : Valued.v (x : F) ≠ 0 := by simpa using h0
    obtain ⟨n, hn⟩ := exists_pow_lt₀ hπ1 (Units.mk0 _ h1)
    exact hn.not_ge (hx n)
  simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, pow_dvd_iff] at hf ⊢
  let g : ℕ → F := fun n => (f n : F)
  have hc : Cauchy (map g atTop) := by
    rw [Valued.cauchy_iff]
    refine ⟨map_neBot, fun γ => ?_⟩
    obtain ⟨n, hn⟩ := exists_pow_lt₀ hπ1 (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
      (f := (.ofClass (Valued.v : Valuation F ℤᵐ⁰)))) γ)
    refine ⟨g '' Set.Ici n, image_mem_map (Ici_mem_atTop n), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [Valuation.restrict_lt_iff_lt_embedding]
    refine lt_of_le_of_lt ?_ hn
    have h1 := hf (m := n) (n := a) ha
    have h2 := hf (m := n) (n := b) hb
    have e : g b - g a = ((f n - f a : Int F) : F) - ((f n - f b : Int F) : F) := by
      simp only [g]; push_cast; ring
    rw [e]
    exact Valuation.map_sub_le _ h1 h2
  obtain ⟨l, hl⟩ := CompleteSpace.complete hc
  have key : ∀ n, Valued.v (g n - l) ≤ Valued.v (π : F) ^ n := by
    intro n
    have hU : {y : F | (Valued.v : Valuation F ℤᵐ⁰).restrict (y - l) <
        (Valued.v : Valuation F ℤᵐ⁰).restrict ((π : F) ^ n)} ∈ 𝓝 l := by
      rw [Valued.mem_nhds]
      exact ⟨Units.mk0 ((Valued.v : Valuation F ℤᵐ⁰).restrict ((π : F) ^ n)) (by simp [hπ0]),
        subset_rfl⟩
    have hm := hl hU
    rw [mem_map, mem_atTop_sets] at hm
    obtain ⟨N, hN⟩ := hm
    have h1 : (Valued.v : Valuation F ℤᵐ⁰).restrict (g (max N n) - l) <
        (Valued.v : Valuation F ℤᵐ⁰).restrict ((π : F) ^ n) := hN (max N n) (le_max_left _ _)
    rw [Valuation.restrict_lt_iff, map_pow] at h1
    have h2 := hf (m := n) (n := max N n) (le_max_right _ _)
    have e : g n - l = ((f n - f (max N n) : Int F) : F) + (g (max N n) - l) := by
      simp only [g]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ h2 h1.le
  have hl1 : l ∈ Int F := by
    have e : l = g 0 - (g 0 - l) := by ring
    rw [e]
    exact sub_mem (f 0).2 (show Valued.v (g 0 - l) ≤ 1 by simpa using key 0)
  exact ⟨⟨l, hl1⟩, fun n => key n⟩
end GlobalTheory.IwahoriEigen
