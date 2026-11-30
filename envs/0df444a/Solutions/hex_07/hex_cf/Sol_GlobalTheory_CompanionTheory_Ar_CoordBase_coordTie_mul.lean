-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordBase.coordTie_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:15:08.867799+00:00
-- url     : https://prove2.me/submissions/fea3f900-98e6-41cb-95b5-1bdb8c57f4b0

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_mem_of_inv_mem
import Theorems.hex_92.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_exists_pow_mul_mem
import Theorems.hex_a5.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_inChart_gen
import Theorems.hex_33.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_mem_adjoin_iff
import Theorems.hex_49.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_mem_regAt_of_inChart
import Theorems.hex_f7.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_inChart_mul_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordBase
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {o : Type} [CommRing o] [Algebra o Ω] {κ M : Type} {x : κ → Ω} {w : M → Ω} {m₀ : M}
namespace GlobalTheory.CompanionTheory.Ar.CoordBase
theorem _root_.solution (hT : CoordTie o ξ x) (hwo : ∀ m, w m ∈ (algebraMap o Ω).range) (h0 : w m₀ = 1)
    (hint : ∀ m, IsIntegral ℤ (w m))
    (hgen : ∀ S : Subring Ω, (∀ m, w m ∈ S) → ∀ r : o, algebraMap o Ω r ∈ S) :
    CoordTie ℤ ξ (fun j : κ × M => w j.2 * x j.1) := by
  have data : ∀ (c : κ) (m : M), x c ≠ 0 → ∃ (U : X.Opens) (_ : IsAffineOpen U) (hg : genPt ξ ∈ U)
      (f : Γ(X, U)), (∀ q : X, q ∈ U ↔ ∃ h : genPt ξ ⤳ q, InChart ξ x c ⟨q, h⟩) ∧
        val U hg f = w m := by
    intro c m hxc
    obtain ⟨U, hU, hmem⟩ := hT.affine c hxc
    have hg : genPt ξ ∈ U := (hmem _).2 ⟨specializes_rfl, inChart_gen hT hxc⟩
    obtain ⟨r, hr⟩ := hwo m
    have hw : w m ∈ Algebra.adjoin o (Set.range fun j => x j / x c) := by
      rw [← hr]
      exact Subalgebra.algebraMap_mem _ r
    obtain ⟨f, hf⟩ := (mem_adjoin_iff hT hxc hU hmem hg _).1 hw
    exact ⟨U, hU, hg, f, hmem, hf⟩
  refine ⟨hT.gen, fun p => ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hT.cover p
    refine ⟨(c, m₀), ?_, fun ⟨c', m'⟩ => ?_⟩
    · show w m₀ * x c ≠ 0
      rw [h0, _root_.one_mul]
      exact hc.1
    · show w m' * x c' / (w m₀ * x c) ∈ regAt ξ p
      rw [h0, _root_.one_mul, mul_div_assoc]
      exact mul_mem (mem_regAt_of_inChart hT hwo hc m') (hc.2 c')
  · rintro ⟨c, m⟩ hy
    have hy' : w m * x c ≠ 0 := hy
    have hwm := left_ne_zero_of_mul hy'
    have hxc := right_ne_zero_of_mul hy'
    obtain ⟨U, hU, hg, f, hmem, hf⟩ := data c m hxc
    refine ⟨X.basicOpen f, hU.basicOpen f, fun q => ?_⟩
    constructor
    · intro hq
      have hqU := X.basicOpen_le f hq
      have hc : genPt ξ ⤳ q := ((hmem q).1 hqU).1
      exact ⟨hc, (inChart_mul_iff hT hwo h0 hxc hwm hmem hg hf ⟨q, hc⟩).2
        ⟨hqU, (X.mem_basicOpen f q hqU).1 hq⟩⟩
    · rintro ⟨hc, hq⟩
      obtain ⟨hqU, hu⟩ := (inChart_mul_iff hT hwo h0 hxc hwm hmem hg hf ⟨q, hc⟩).1 hq
      exact (X.mem_basicOpen f q hqU).2 hu
  · rintro ⟨c, m⟩ hy a
    have hy' : w m * x c ≠ 0 := hy
    have hwm := left_ne_zero_of_mul hy'
    have hxc := right_ne_zero_of_mul hy'
    obtain ⟨U, hU, hg, f, hmem, hf⟩ := data c m hxc
    constructor
    · intro ha p hp
      have hle : Algebra.adjoin ℤ (Set.range fun j : κ × M =>
          (w j.2 * x j.1) / (w m * x c)) ≤ subalgebraOfSubring (regAt ξ p) :=
        Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hp.2 j)
      exact hle ha
    · intro hreg
      let S : Subring Ω := (Algebra.adjoin ℤ (Set.range fun j : κ × M =>
          (w j.2 * x j.1) / (w m * x c))).toSubring
      have gen : ∀ j : κ × M, (w j.2 * x j.1) / (w m * x c) ∈ S :=
        fun j => Algebra.subset_adjoin ⟨j, rfl⟩
      have hinv : (w m)⁻¹ ∈ S := by
        have h1 := gen (c, m₀)
        have e : w m₀ * x c / (w m * x c) = (w m)⁻¹ := by rw [h0]; field_simp
        rwa [e] at h1
      have hwS : w m ∈ S := mem_of_inv_mem S hwm hinv (hint m)
      have hall : ∀ m', w m' ∈ S := fun m' => by
        have h1 := S.mul_mem (gen (c, m')) hwS
        have e : w m' * x c / (w m * x c) * w m = w m' := by field_simp
        rwa [e] at h1
      have hxS : ∀ c', x c' / x c ∈ S := fun c' => by
        have h1 := gen (c', m)
        have e : w m * x c' / (w m * x c) = x c' / x c := mul_div_mul_left _ _ hwm
        rwa [e] at h1
      let B : Subalgebra o Ω := { S.toSubsemiring with algebraMap_mem' := hgen S hall }
      have hle : Algebra.adjoin o (Set.range fun j => x j / x c) ≤ B :=
        Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hxS j)
      have hc : ∀ q ∈ U, genPt ξ ⤳ q := fun q hq => ((hmem q).1 hq).1
      obtain ⟨n, b, hb⟩ := exists_pow_mul_mem hU hg hc f a fun q hq hu =>
        hreg _ ((inChart_mul_iff hT hwo h0 hxc hwm hmem hg hf ⟨q, hc q hq⟩).2 ⟨hq, hu⟩)
      have hbS : val U hg b ∈ S := hle ((mem_adjoin_iff hT hxc hU hmem hg _).2 ⟨b, rfl⟩)
      have e : a = val U hg b * ((w m)⁻¹) ^ n := by
        rw [hb, hf, inv_pow]
        have : w m ^ n ≠ 0 := pow_ne_zero _ hwm
        field_simp
      show a ∈ S
      rw [e]
      exact S.mul_mem hbS (S.pow_mem hinv n)
end GlobalTheory.CompanionTheory.Ar.CoordBase
