-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_localMult_pr_0782b457562e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:18.983303+00:00
-- url     : https://prove2.me/submissions/f3d30068-6ec3-4b00-92cf-351c2ed6ee25

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Theorems.hex_fa.hex_e6.Thm_P2M_ChowFormHeightComparison__CF_A_cone_of_homog_73fe1d7e28b0
import Theorems.hex_cd.hex_dc.Thm_P2M_ChowFormHeightComparison__CF_A_isHomog_linForm_dbb8208d9c0d
import Theorems.hex_4d.hex_b8.Thm_P2M_ChowFormHeightComparison__CF_A_exists_homog__564954837950
import Theorems.hex_02.hex_cf.Thm_P2M_ChowFormHeightComparison__CF_A_localMult_map_32969a7ae84b
import Theorems.hex_7e.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_localMult_map_of_flat_9840763cb348


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution (hs : Function.Surjective (eval₂Hom c t)) (hk : t k = 1) (u : Fin m → R)
    (q : Ideal A) [hq : q.IsPrime] :
    localMult (pr c t ⊥ ⊔ Ideal.span {linForm u}) (pr c t q) =
      localMult (Ideal.span {eval₂Hom c t (linForm u)}) q := by
  have hp : (q.map (Polynomial.C : A →+* Polynomial A)).IsPrime := Ideal.isPrime_map_C_of_isPrime
  have hX : (Polynomial.X : Polynomial A) ∉ q.map (Polynomial.C : A →+* Polynomial A) := fun h => by
    have := Ideal.mem_map_C_iff.1 h 1
    rw [Polynomial.coeff_X_one] at this
    exact (Ideal.ne_top_iff_one q).1 hq.ne_top this
  have hXk : cone c t (X k) = Polynomial.X := by simp [cone, hk]
  have hker : pr c t ⊥ = RingHom.ker (cone c t) := by rw [pr, Ideal.map_bot]; rfl
  have h1 := localMult_map (cone c t) (q.map Polynomial.C) (pr c t ⊥ ⊔ Ideal.span {linForm u}) (fun b => by
    suffices h : ∃ (n : ℕ) (a : MvPolynomial (Fin m) R), b * Polynomial.X ^ n = cone c t a by
      obtain ⟨n, a, h⟩ := h
      exact ⟨a, X k ^ n, by rw [map_pow, hXk]; exact fun h => hX (hp.mem_of_pow_mem _ h), by rw [map_pow, hXk, h]⟩
    induction b using Polynomial.induction_on' with
    | add b b' h h' =>
      obtain ⟨n, a, h⟩ := h
      obtain ⟨n', a', h'⟩ := h'
      exact ⟨n + n', a * X k ^ n' + a' * X k ^ n, by
        simp only [map_add, map_mul, map_pow, hXk, ← h, ← h']; ring⟩
    | monomial n a =>
      obtain ⟨N, G, h1, rfl⟩ := exists_homog' hs hk a
      exact ⟨N, G * X k ^ n, by
        rw [map_mul, map_pow, hXk, cone_of_homog c t h1, ← Polynomial.C_mul_X_pow_eq_monomial]; ring⟩)
    (hker ▸ le_sup_left)
  refine h1.symm.trans ?_
  rw [Ideal.map_sup, hker, (Ideal.map_eq_bot_iff_le_ker _).2 le_rfl, bot_sup_eq, Ideal.map_span,
    Set.image_singleton, cone_of_homog c t (isHomog_linForm u), pow_one]
  have : (q.map (Polynomial.C : A →+* Polynomial A)).LiesOver q := ⟨by
    ext a
    rw [Ideal.mem_comap, Polynomial.algebraMap_eq, Ideal.mem_map_C_iff]
    refine ⟨fun h n => ?_, fun h => by simpa using h 0⟩
    rw [Polynomial.coeff_C]
    split_ifs
    · exact h
    · exact q.zero_mem⟩
  have h2 := GroundTheory.Heights₂.Heights.localMult_map_of_flat (B := Polynomial A)
    (Ideal.span {eval₂Hom c t (linForm u)}) q (q.map Polynomial.C) Localization.AtPrime.map_eq_maximalIdeal
  rw [← h2, Ideal.map_span, Set.image_singleton, Polynomial.algebraMap_eq, localMult, localMult, dif_pos hp, dif_pos hp]
  refine congrArg (fun I : Ideal (Localization.AtPrime (q.map (Polynomial.C : A →+* Polynomial A))) =>
    (Module.length (Localization.AtPrime (q.map (Polynomial.C : A →+* Polynomial A))) (_ ⧸ I)).toNat) ?_
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, map_mul,
    Ideal.span_singleton_mul_left_unit (IsLocalization.map_units _ (⟨_, hX⟩ : (q.map Polynomial.C).primeCompl))]
end ChowFormHeightComparison₂.CF.A
