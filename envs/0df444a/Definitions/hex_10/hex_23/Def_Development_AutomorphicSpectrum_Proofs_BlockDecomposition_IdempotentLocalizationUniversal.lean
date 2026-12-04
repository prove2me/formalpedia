-- Prove2me | Definitions.hex_10.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationUniversal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationUniversal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:13:41.112366+00:00
-- url     : https://prove2.me/theorems/102379bb-947d-5895-9aad-23fe1d03ddea
-- title:
--   Idempotent Localization Universal
-- statement:
--   Definitions and structural lemmas for Idempotent Localization Universal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationUniversal.lean

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_5a.hex_3a.Thm_GlobalTheory_CompanionTheory_ContFn_smod_iff
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
namespace GlobalTheory.CompanionTheory.IdemObj
section Ring
variable {R : Type} [CommRing R] {e : R}
abbrev Q (e : R) : Type := R ⧸ Ideal.span {1 - e}
theorem mk_e : Ideal.Quotient.mk (Ideal.span {1 - e}) e = 1 := by
  have h : Ideal.Quotient.mk (Ideal.span {1 - e}) (1 - e) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [map_sub, map_one, sub_eq_zero] at h
  exact h.symm
theorem mul_eq_zero_of_mem (he : IsIdempotentElem e) {x : R} (hx : x ∈ Ideal.span {1 - e}) : e * x = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  have : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rw [mul_left_comm, this, mul_zero]
theorem mem_of_mul_eq_zero {x : R} (hx : e * x = 0) : x ∈ Ideal.span {1 - e} :=
  Ideal.mem_span_singleton'.2 ⟨x, by rw [mul_comm, sub_mul, one_mul, hx, sub_zero]⟩
theorem mk_eq_zero_iff (he : IsIdempotentElem e) (x : R) :
    Ideal.Quotient.mk (Ideal.span {1 - e}) x = 0 ↔ e * x = 0 :=
  ⟨fun h => mul_eq_zero_of_mem he (Ideal.Quotient.eq_zero_iff_mem.1 h),
    fun h => Ideal.Quotient.eq_zero_iff_mem.2 (mem_of_mul_eq_zero h)⟩
theorem mk_eq_iff (he : IsIdempotentElem e) (x y : R) :
    Ideal.Quotient.mk (Ideal.span {1 - e}) x = Ideal.Quotient.mk (Ideal.span {1 - e}) y ↔ e * x = e * y := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff he, mul_sub, sub_eq_zero]
theorem perfect_quot (he : IsIdempotentElem e) (l : ℕ) (hl : l ≠ 0) [PerfectRing R l] : PerfectRing (Q e) l := by
  have hb : Function.Bijective (fun x : R => x ^ l) := PerfectRing.bijective_frobenius
  have hp : e ^ l = e := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hl
    rw [hk]; exact he.pow_succ_eq k
  refine ⟨⟨fun x y hxy => ?_, fun y => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h : Ideal.Quotient.mk (Ideal.span {1 - e}) (x ^ l) = Ideal.Quotient.mk (Ideal.span {1 - e}) (y ^ l) := by
      rw [map_pow, map_pow]; exact hxy
    rw [mk_eq_iff he] at h
    refine (mk_eq_iff he x y).2 (hb.1 ?_)
    change (e * x) ^ l = (e * y) ^ l
    rw [mul_pow, mul_pow, hp, h]
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := hb.2 y
    exact ⟨Ideal.Quotient.mk _ x, (map_pow (Ideal.Quotient.mk _) x l).symm⟩
theorem tf_quot (he : IsIdempotentElem e) {π : R} (h : π ∈ nonZeroDivisors R) :
    Ideal.Quotient.mk (Ideal.span {1 - e}) π ∈ nonZeroDivisors (Q e) := by
  refine mem_nonZeroDivisors_iff_left.2 fun x hx => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, mk_eq_zero_iff he] at hx
  rw [mk_eq_zero_iff he]
  have : π * (e * x) = 0 := by rw [mul_left_comm]; exact hx
  exact (mem_nonZeroDivisors_iff_left.1 h) _ this
theorem smod_iff {S : Type} [CommRing S] (a x y : S) (n : ℕ) :
    x ≡ y [SMOD (Ideal.span {a}) ^ n • (⊤ : Submodule S S)] ↔ a ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
theorem dvd_of_mk_dvd (he : IsIdempotentElem e) {a x : R} (n : ℕ)
    (h : Ideal.Quotient.mk (Ideal.span {1 - e}) a ^ n ∣ Ideal.Quotient.mk (Ideal.span {1 - e}) x) :
    a ^ n ∣ e * x := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← map_pow, ← map_mul, mk_eq_iff he] at hc
  exact ⟨e * c, by rw [hc]; ring⟩
theorem complete_quot (he : IsIdempotentElem e) {π : R} (hc : IsAdicComplete (Ideal.span {π}) R) :
    IsAdicComplete (Ideal.span {Ideal.Quotient.mk (Ideal.span {1 - e}) π}) (Q e) := by
  have hH : IsHausdorff (Ideal.span {Ideal.Quotient.mk (Ideal.span {1 - e}) π}) (Q e) := ⟨fun x hx => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine (mk_eq_zero_iff he x).2 (hc.toIsHausdorff.haus' _ fun n => ?_)
    have := (smod_iff _ _ _ n).1 (hx n)
    rw [sub_zero] at this
    exact (smod_iff _ _ _ n).2 (by rw [sub_zero]; exact dvd_of_mk_dvd he n this)⟩
  have hP : IsPrecomplete (Ideal.span {Ideal.Quotient.mk (Ideal.span {1 - e}) π}) (Q e) := ⟨fun f hf => by
    choose g hg using fun n => Ideal.Quotient.mk_surjective (f n)
    obtain ⟨L, hL⟩ := hc.toIsPrecomplete.prec' (fun n => e * g n) fun {m n} hmn => (smod_iff _ _ _ m).2 (by
      have := (smod_iff _ _ _ m).1 (hf hmn)
      rw [← hg m, ← hg n, ← map_sub] at this
      rw [← mul_sub]
      exact dvd_of_mk_dvd he m this)
    refine ⟨Ideal.Quotient.mk _ L, fun n => (smod_iff _ _ _ n).2 ?_⟩
    have h1 := map_dvd (Ideal.Quotient.mk (Ideal.span {1 - e})) ((smod_iff _ _ _ n).1 (hL n))
    rw [map_pow, map_sub, map_mul, mk_e, one_mul, hg n] at h1
    exact h1⟩
  exact { hH, hP with }
end Ring
end GlobalTheory.CompanionTheory.IdemObj
namespace GlobalTheory.CompanionTheory.IdemObj
section Obj
variable {l : ℕ} [Fact l.Prime]
def obj (A : PAlg l) {e : A.A} (he : IsIdempotentElem e) : PAlg l where
  A := Q e
  s := (Ideal.Quotient.mk (Ideal.span {1 - e})).comp A.s
  perf := perfect_quot he l (Fact.out : l.Prime).ne_zero
  compl := complete_quot he A.compl
  tf := tf_quot he A.tf
def proj (A : PAlg l) {e : A.A} (he : IsIdempotentElem e) : A ⟶ obj A he :=
  ⟨Ideal.Quotient.mk (Ideal.span {1 - e}), rfl⟩
variable {A B : PAlg l}
end Obj
end GlobalTheory.CompanionTheory.IdemObj


