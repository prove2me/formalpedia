-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.rk_win_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:18:38.455669+00:00
-- url     : https://prove2.me/submissions/939a0e84-ee26-4ae5-bfb7-ab416e8edb6c

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable [NeZero n] (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (d : ℕ) (b : ZMod n → ℕ) (S η : ℕ) (i : ZMod n) (hη : η < b i) :
    Formalism.MainNotions.RamifiedCoefficientChains.JumpWinS d b S η i ⊆ Set.Icc (-(boxM d b S η i : ℤ)) (boxH d b S η i : ℤ) := by
  intro a ha
  unfold Formalism.MainNotions.RamifiedCoefficientChains.JumpWinS at ha
  unfold boxM boxH
  split_ifs at ha ⊢ with h
  · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor <;> push_cast at h1 h2 ⊢ <;> omega
    · constructor <;> push_cast at h1 h2 ⊢ <;> omega
  · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor <;> push_cast at h1 h2 ⊢ <;> omega
    · constructor <;> push_cast at h1 h2 ⊢ <;> omega
end Formalism.MainNotions.N.Pv.LocalLengthBound
