-- Prove2me | Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
-- name    : GroundTheory_PAdicHodge_BdRAlgCl
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:31:51.005541+00:00
-- url     : https://prove2.me/theorems/2528b190-d039-4ce3-9e06-448088cb9697
-- title:
--   Bd RAlg Cl
-- statement:
--   Definitions and structural lemmas for Bd RAlg Cl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Theorems.hex_28.hex_85.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_isAdicComplete_maximalIdeal_bDeRhamPlus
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
open IsLocalRing
namespace GroundTheory.PAdicHodge
section AlgCl
variable (p : ℕ) [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
instance isAdicComplete_maximalIdeal_bDeRhamPlus_padicComplex :
    IsAdicComplete (maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p))
      (BDeRhamPlus (normInteger ℂ_[p]) p) :=
  IsPerfectoidField.isAdicComplete_maximalIdeal_bDeRhamPlus (K := ℂ_[p]) (p := p)
instance : Algebra.FormallyEtale ℚ_[p] (PadicAlgCl p) :=
  Algebra.FormallyEtale.of_isSeparable _ _
theorem thetaAlgHom_eq_zero_of_mem_pow {n : ℕ} {a : 𝔹} (ha : a ∈ 𝔪 ^ (n + 1)) :
    thetaAlgHom p a = 0 := by
  have h : a ∈ 𝔪 := Ideal.pow_le_self (Nat.succ_ne_zero n) ha
  rw [IsPerfectoidField.maximalIdeal_bDeRhamPlus, RingHom.mem_ker] at h
  exact h
def thetaQuot (n : ℕ) : 𝔹 ⧸ 𝔪 ^ (n + 1) →ₐ[ℚ_[p]] ℂ_[p] :=
  Ideal.Quotient.liftₐ _ (thetaAlgHom p) fun _ ha => thetaAlgHom_eq_zero_of_mem_pow p ha
theorem surjective_thetaQuot (n : ℕ) : Function.Surjective (thetaQuot p n) := by
  intro y
  obtain ⟨x, hx⟩ := IsPerfectoidField.surjective_thetaBDeRhamPlusField (K := ℂ_[p]) p y
  exact ⟨Ideal.Quotient.mk _ x, hx⟩
theorem isNilpotent_ker_thetaQuot (n : ℕ) :
    IsNilpotent (RingHom.ker (thetaQuot p n : 𝔹 ⧸ 𝔪 ^ (n + 1) →+* ℂ_[p])) := by
  have hle : RingHom.ker (thetaQuot p n : 𝔹 ⧸ 𝔪 ^ (n + 1) →+* ℂ_[p]) ≤
      Ideal.map (Ideal.Quotient.mk (𝔪 ^ (n + 1))) 𝔪 := by
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Ideal.mem_map_of_mem _ ?_
    rw [IsPerfectoidField.maximalIdeal_bDeRhamPlus, RingHom.mem_ker]
    exact hy
  refine ⟨n + 1, le_bot_iff.1 ((Ideal.pow_right_mono hle (n + 1)).trans ?_)⟩
  rw [← Ideal.map_pow, Ideal.map_quotient_self]
def algClToQuot (n : ℕ) : PadicAlgCl p →ₐ[ℚ_[p]] 𝔹 ⧸ 𝔪 ^ (n + 1) :=
  Algebra.FormallySmooth.liftOfSurjective (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p])
    (thetaQuot p n) (surjective_thetaQuot p n) (isNilpotent_ker_thetaQuot p n)
theorem thetaQuot_algClToQuot (n : ℕ) (x : PadicAlgCl p) :
    thetaQuot p n (algClToQuot p n x) = (x : ℂ_[p]) :=
  Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ x
theorem eq_algClToQuot (n : ℕ) (g : PadicAlgCl p →ₐ[ℚ_[p]] 𝔹 ⧸ 𝔪 ^ (n + 1))
    (hg : ∀ x, thetaQuot p n (g x) = (x : ℂ_[p])) : g = algClToQuot p n :=
  Algebra.FormallyUnramified.lift_unique' (thetaQuot p n) (isNilpotent_ker_thetaQuot p n) g _
    (AlgHom.ext fun x => by
      simp only [AlgHom.comp_apply]
      rw [hg, thetaQuot_algClToQuot])
theorem thetaQuot_factorₐ {k n : ℕ} (hle : k ≤ n) (y : 𝔹 ⧸ 𝔪 ^ (n + 1)) :
    thetaQuot p k (Ideal.Quotient.factorₐ ℚ_[p] (Ideal.pow_le_pow_right (Nat.succ_le_succ hle)) y) =
      thetaQuot p n y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rfl
theorem factorₐ_comp_algClToQuot {k n : ℕ} (hle : k ≤ n) :
    (Ideal.Quotient.factorₐ ℚ_[p] (Ideal.pow_le_pow_right (Nat.succ_le_succ hle))).comp
      (algClToQuot p n) = algClToQuot p k :=
  eq_algClToQuot p k _ fun x => by
    rw [AlgHom.comp_apply, thetaQuot_factorₐ p hle, thetaQuot_algClToQuot]
def algClToQuot' (n : ℕ) : PadicAlgCl p →ₐ[ℚ_[p]] 𝔹 ⧸ 𝔪 ^ n :=
  (Ideal.Quotient.factorₐ ℚ_[p] (Ideal.pow_le_pow_right (Nat.le_succ n))).comp (algClToQuot p n)
theorem factorₐ_comp_algClToQuot' {k n : ℕ} (hle : k ≤ n) :
    (Ideal.Quotient.factorₐ ℚ_[p] (Ideal.pow_le_pow_right hle)).comp (algClToQuot' p n) =
      algClToQuot' p k := by
  ext x
  simp only [algClToQuot', AlgHom.comp_apply]
  rw [← factorₐ_comp_algClToQuot p hle, AlgHom.comp_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (algClToQuot p n x)
  rw [← hy]
  rfl
def algClToBdR : PadicAlgCl p →ₐ[ℚ_[p]] 𝔹 :=
  IsAdicComplete.liftAlgHom 𝔪 (algClToQuot' p) fun hle => factorₐ_comp_algClToQuot' p hle
end AlgCl
section Galois
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
end Galois
end GroundTheory.PAdicHodge


