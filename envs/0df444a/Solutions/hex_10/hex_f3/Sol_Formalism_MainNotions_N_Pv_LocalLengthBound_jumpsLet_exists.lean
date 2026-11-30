-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.jumpsLet_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:34:32.037909+00:00
-- url     : https://prove2.me/submissions/df533b6f-b9ca-497b-84c0-dfa9ec8fe0a2

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_ce.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemCrit
import Definitions.hex_59.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ConstantCoeffQZeroEqP
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Theorems.hex_c2.hex_09.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_tauOf_unique
import Theorems.hex_f7.hex_4a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_exists_inf_filV_eq_bot
import Theorems.hex_ba.hex_0e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_exists_le_filV
import Theorems.hex_ef.hex_a4.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_filVB_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module Formalism.MainNotions.N.Pv.LocalLengthBound.Ser Formalism.MainNotions.N.Pv.LocalLengthBound.MC
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hD : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL)
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) :
    ∃ M h : ZMod n → ℕ, Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T M h := by
  have hex : ∀ i : ZMod n, ∃ a₀ a₁ : ℤ,
      DdRE PD T.ρ (tauOf W hA.1 i) ≤ FilV PD (LL := LL) (V := T.V) a₀ ∧
      DdRE PD T.ρ (tauOf W hA.1 i) ⊓ FilV PD (LL := LL) (V := T.V) a₁ = ⊥ := by
    intro i
    have := ((hD hA.1 T.V T.ρ hT).2 (tauOf W hA.1 i)).1
    obtain ⟨a₀, h₀⟩ := exists_le_filV PD (DdRE PD T.ρ (tauOf W hA.1 i))
    obtain ⟨a₁, h₁⟩ := exists_inf_filV_eq_bot PD (DdRE PD T.ρ (tauOf W hA.1 i))
    exact ⟨a₀, a₁, h₀, h₁⟩
  choose a₀ a₁ h₀ h₁ using hex
  refine ⟨fun i => (-(a₀ i)).toNat, fun i => (a₁ i).toNat, fun τ i hτ a ha => ?_⟩
  obtain rfl := tauOf_unique W hA.1 i τ hτ
  have hFa : Antitone (FilV PD (LL := LL) (V := T.V)) := filVB_anti PD
  unfold IsJumpV FildR at ha
  constructor
  · by_contra hlt
    apply ha
    have hle : a + 1 ≤ a₀ i := by have := Int.self_le_toNat (-(a₀ i)); push Not at hlt; omega
    rw [inf_eq_left.2 ((h₀ i).trans (hFa hle)), inf_eq_left.2 ((h₀ i).trans (hFa (by omega)))]
  · by_contra hlt
    apply ha
    have hle : a₁ i ≤ a := by have := Int.self_le_toNat (a₁ i); push Not at hlt; omega
    have e1 : DdRE PD T.ρ (tauOf W hA.1 i) ⊓ FilV PD (LL := LL) (V := T.V) a = ⊥ :=
      eq_bot_iff.2 ((inf_le_inf_left _ (hFa hle)).trans (h₁ i).le)
    have e2 : DdRE PD T.ρ (tauOf W hA.1 i) ⊓ FilV PD (LL := LL) (V := T.V) (a + 1) = ⊥ :=
      eq_bot_iff.2 ((inf_le_inf_left _ (hFa (by omega))).trans (h₁ i).le)
    rw [e1, e2]
end Formalism.MainNotions.N.Pv.LocalLengthBound
