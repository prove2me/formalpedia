-- Prove2me | solution 1 for UpperTheory.V.PropA.Descends.eq_twLen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:55:16.993151+00:00
-- url     : https://prove2.me/submissions/3cbc30bd-25e6-4356-a34b-a65e64007d57

import Definitions.hex_69.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ExistsCentresLevel
import Definitions.hex_e7.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_XUnip
import Definitions.hex_4a.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ShaLeV
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
import Definitions.hex_b3.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ABoundOfDescends

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower
open UpperTheory UpperTheory.V UpperTheory.V.PropA
variable (l : ℕ) [Fact l.Prime] (L₀ : Type) [Field L₀] [NumberField L₀]
variable {l L₀}
namespace UpperTheory.V.PropA
namespace Descends
theorem _root_.solution {γ : G L₀ (AlgebraicClosure L₀)} (h : Descends l L₀ γ) {e : ℕ} (he : 1 ≤ e) {m : ℕ} {L₁ : Type}
    [Field L₁] [NumberField L₁] [Algebra L₀ L₁] (hL : IsLayer l m L₀ L₁) :
    shaInv L₁ l e = twLen (xRep l l (⊤ : Subgroup (G L₀ (AlgebraicClosure L₀))) γ) (cycZ L₀ _ l γ : ℤ_[l]) e m := by
  rw [h e he m L₁ hL, xTw_apply, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl
end Descends
end UpperTheory.V.PropA
