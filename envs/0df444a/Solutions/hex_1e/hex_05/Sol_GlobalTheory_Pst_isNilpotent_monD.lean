-- Prove2me | solution 1 for GlobalTheory.Pst.isNilpotent_monD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:40:13.605381+00:00
-- url     : https://prove2.me/submissions/3395f628-861f-4d16-a125-edf1a5572a4d

import Mathlib
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Theorems.hex_e5.hex_c4.Thm_GlobalTheory_Pst_exists_monV_pow_eq_zero
import Theorems.hex_65.hex_e3.Thm_GlobalTheory_Pst_monD_mulD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  (LL : Type) [Field LL] [Algebra ℚ_[l] LL]
  (V : Type) [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
variable {LL V}
variable {K : FinExt l} (ρ : Representation LL ↥(GK K) V)
variable [FiniteDimensional ℚ_[l] V]
variable {P ρ}
omit [FiniteDimensional ℚ_[l] V]
namespace GlobalTheory.Pst
theorem _root_.solution [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ)] : IsNilpotent (monD P ρ) := by
  have hp : ∀ (n : ℕ) (x : ↥(Dpst P ρ)), (urEnd P ρ (monD P ρ) (monD_mulD P ρ) ^ n) (toUr P ρ x) =
      toUr P ρ ((monD P ρ ^ n) x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ← ih]; rfl
  have hc : ∀ (n : ℕ) (x : ↥(Dpst P ρ)),
      (((monD P ρ ^ n) x : ↥(Dpst P ρ)) : V ⊗[ℚ_[l]] Bst P) = (monV P LL V ^ n) x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ih]; rfl
  obtain ⟨n, hn⟩ : IsNilpotent (urEnd P ρ (monD P ρ) (monD_mulD P ρ)) := by
    rw [Module.End.isNilpotent_iff_of_finite]
    intro x
    obtain ⟨x, rfl⟩ := (toUr P ρ).surjective x
    obtain ⟨n, hn⟩ := exists_monV_pow_eq_zero P (LL := LL) x.1
    exact ⟨n, by rw [hp, show (monD P ρ ^ n) x = 0 from Subtype.ext ((hc n x).trans hn), map_zero]⟩
  exact ⟨n, LinearMap.ext fun x => (toUr P ρ).injective (by rw [← hp, hn]; rfl)⟩
end GlobalTheory.Pst
