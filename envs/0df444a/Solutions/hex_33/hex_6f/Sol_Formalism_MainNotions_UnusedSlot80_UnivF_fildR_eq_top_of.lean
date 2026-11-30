-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.fildR_eq_top_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:31:04.100477+00:00
-- url     : https://prove2.me/submissions/c76a2bc7-816f-49d7-a8f5-e2560ef5040d

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_65.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_filV_anti
import Theorems.hex_c5.hex_52.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_filV_exh
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_73.hex_27.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_filV_anti
import Theorems.hex_17.hex_97.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_filV_exh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct Submodule
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
variable (ρ : Representation LL G V)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution (τ : K →ₐ[Qp] LL) (u : ℤ) (hj : ∀ a, IsJumpV PD ρ τ a → u ≤ a) :
    FildR PD ρ τ u = DdRE PD ρ τ := by
  refine le_antisymm inf_le_left fun x hx => ?_
  obtain ⟨a₀, ha₀⟩ := filV_exh PD (LL := LL) (V := V) x
  rcases le_or_gt u a₀ with h | h
  · exact ⟨hx, filV_anti PD h ha₀⟩
  · have key : ∀ k : ℕ, a₀ + k ≤ u → x ∈ FildR PD ρ τ (a₀ + k) := by
      intro k
      induction k with
      | zero => intro _; rw [Nat.cast_zero, add_zero]; exact Submodule.mem_inf.2 ⟨hx, ha₀⟩
      | succ k ih =>
        intro hk
        push_cast at hk
        have hnj : ¬ IsJumpV PD ρ τ (a₀ + k) := fun hjk => by have := hj _ hjk; omega
        unfold IsJumpV at hnj
        push_cast
        rw [← add_assoc, not_not.mp hnj]
        exact ih (by omega)
    have := key (u - a₀).toNat (by omega)
    rwa [show a₀ + ((u - a₀).toNat : ℤ) = u by omega] at this
end Formalism.MainNotions.UnusedSlot80.UnivF
