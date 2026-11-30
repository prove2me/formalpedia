-- Prove2me | Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
-- name    : GroundTheory_PAdicHodge_BCrisEigenWitt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:54:32.663859+00:00
-- url     : https://prove2.me/theorems/54fc46b4-9825-40fa-89bf-4fd561c550a8
-- title:
--   BCris Eigen Witt
-- statement:
--   Definitions and structural lemmas for BCris Eigen Witt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_ff.hex_c9.Def_GroundTheory_PAdicHodge_TiltField
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace EigenWitt
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "C♭" => Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p]) normInteger_integers p
variable (p) in

abbrev Fpbar : Type := AlgebraicClosure (ZMod p)
theorem exists_pow_eq_self_fpbar (a : Fpbar p) : ∃ n : ℕ, 0 < n ∧ a ^ p ^ n = a := by
  have hint : IsIntegral (ZMod p) a := Algebra.IsIntegral.isIntegral a
  let F := IntermediateField.adjoin (ZMod p) {a}
  have : FiniteDimensional (ZMod p) F := IntermediateField.adjoin.finiteDimensional hint
  have : Finite F := Module.finite_of_finite (ZMod p)
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨n, hpn, hcard⟩ := FiniteField.card F p
  refine ⟨n, n.pos, ?_⟩
  have h := FiniteField.pow_card (⟨a, IntermediateField.mem_adjoin_simple_self (ZMod p) a⟩ : F)
  rw [hcard] at h
  exact congrArg Subtype.val h
abbrev zmodAlgebraTilt : Algebra (ZMod p) C♭ := (ZMod.castHom (dvd_refl p) C♭).toAlgebra
def fpbarToTilt : Fpbar p →+* C♭ :=
  letI := zmodAlgebraTilt (p := p)
  (IsAlgClosed.lift (R := ZMod p) (S := Fpbar p) (M := C♭)).toRingHom
theorem norm_le_one_of_pow_eq_self {x : C♭} {n : ℕ} (hn : 0 < n) (hx : x ^ p ^ n = x) :
    ‖x‖ ≤ 1 := by
  by_contra h
  push Not at h
  have h1 : ‖x‖ ^ p ^ n = ‖x‖ := by rw [← norm_pow, hx]
  have hpn : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.out.one_lt
  have h2 : ‖x‖ ^ 1 < ‖x‖ ^ p ^ n := pow_lt_pow_right₀ h hpn
  rw [pow_one, h1] at h2
  exact lt_irrefl _ h2
theorem exists_algebraMap_eq_fpbarToTilt (a : Fpbar p) :
    ∃ b : 𝒪♭, algebraMap 𝒪♭ C♭ b = fpbarToTilt a := by
  obtain ⟨n, hn, ha⟩ := exists_pow_eq_self_fpbar a
  refine norm_le_one_iff_exists_algebraMap.1 (norm_le_one_of_pow_eq_self hn ?_)
  rw [← map_pow, ha]
theorem algebraMap_preTilt_injective : Function.Injective (algebraMap 𝒪♭ C♭) :=
  IsFractionRing.injective 𝒪♭ C♭
def fpbarToRange : Fpbar p →+* (algebraMap 𝒪♭ C♭).range :=
  fpbarToTilt.codRestrict (algebraMap 𝒪♭ C♭).range fun a => by
    obtain ⟨b, hb⟩ := exists_algebraMap_eq_fpbarToTilt a
    exact ⟨b, hb⟩
def preTiltRangeEquiv : 𝒪♭ ≃+* (algebraMap 𝒪♭ C♭).range :=
  RingEquiv.ofBijective (algebraMap 𝒪♭ C♭).rangeRestrict
    ⟨fun _ _ h => algebraMap_preTilt_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
def fpbarToPreTilt : Fpbar p →+* 𝒪♭ :=
  (preTiltRangeEquiv (p := p)).symm.toRingHom.comp fpbarToRange
theorem fpbarToPreTilt_injective : Function.Injective (fpbarToPreTilt (p := p)) :=
  fpbarToPreTilt.injective
theorem exists_fpbarToPreTilt_eq {x : 𝒪♭} {n : ℕ} (hn : 0 < n) (hx : x ^ p ^ n = x) :
    ∃ a : Fpbar p, fpbarToPreTilt a = x := by
  classical
  set P : (Fpbar p)[X] := X ^ p ^ n - X with hP
  have hpn : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.out.one_lt
  have hdeg : (X ^ p ^ n - X : (𝒪♭)[X]).natDegree = p ^ n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hpn]
  have hne : (X ^ p ^ n - X : (𝒪♭)[X]) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  have hmap : P.map fpbarToPreTilt = X ^ p ^ n - X := by simp [hP]
  have hroots := (IsAlgClosed.splits P).roots_map_of_injective (fpbarToPreTilt_injective (p := p))
  have hmem : x ∈ (P.map fpbarToPreTilt).roots := by
    rw [hmap, mem_roots hne]
    simp [hx]
  rw [hroots, Multiset.mem_map] at hmem
  obtain ⟨a, -, ha⟩ := hmem
  exact ⟨a, ha⟩
theorem fpbarToPreTilt_pow_eq_self (a : Fpbar p) : ∃ n : ℕ, 0 < n ∧
    fpbarToPreTilt a ^ p ^ n = fpbarToPreTilt a := by
  obtain ⟨n, hn, ha⟩ := exists_pow_eq_self_fpbar a
  exact ⟨n, hn, by rw [← map_pow, ha]⟩
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
abbrev galFlat (σ : Gal(PadicAlgCl p/K)) : 𝒪♭ →+* 𝒪♭ :=
  preTiltMap p (galCp σ : ℂ_[p] →+* ℂ_[p]) (AInf.norm_galCp_toRingHom σ)
theorem galFlat_mem_range (σ : Gal(PadicAlgCl p/K)) (a : Fpbar p) :
    galFlat σ (fpbarToPreTilt a) ∈ (fpbarToPreTilt (p := p)).range := by
  obtain ⟨n, hn, h⟩ := fpbarToPreTilt_pow_eq_self a
  exact exists_fpbarToPreTilt_eq hn (by rw [← map_pow, h])
def fpbarRangeEquiv : Fpbar p ≃+* (fpbarToPreTilt (p := p)).range :=
  RingEquiv.ofBijective (fpbarToPreTilt (p := p)).rangeRestrict
    ⟨fun _ _ h => fpbarToPreTilt_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
def galFpbar (σ : Gal(PadicAlgCl p/K)) : Fpbar p →+* Fpbar p :=
  (fpbarRangeEquiv (p := p)).symm.toRingHom.comp
    (((galFlat σ).comp fpbarToPreTilt).codRestrict _ (galFlat_mem_range σ))
def wittToAInf : WittVector p (Fpbar p) →+* AInf ℂ_[p] p := WittVector.map fpbarToPreTilt
def padicIntToWittFpbar : ℤ_[p] →+* WittVector p (Fpbar p) :=
  (WittVector.map (ZMod.castHom (dvd_refl p) (Fpbar p))).comp (WittVector.equiv p).symm.toRingHom
end EigenWitt
end GroundTheory.PAdicHodge


