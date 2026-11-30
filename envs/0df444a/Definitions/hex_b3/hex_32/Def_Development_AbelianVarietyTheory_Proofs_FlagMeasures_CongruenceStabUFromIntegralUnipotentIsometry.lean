-- Prove2me | Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometry
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometry
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T21:26:58.124132+00:00
-- url     : https://prove2.me/theorems/b332c2d4-b3c9-57e2-a5c9-3d290ef245ef
-- title:
--   Congruence Stab UFrom Integral Unipotent Isometry
-- statement:
--   Definitions and structural lemmas for Congruence Stab UFrom Integral Unipotent Isometry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CongruenceStabUFromIntegralUnipotentIsometry.lean

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
namespace GlobalTheory.LoopV.Cong
section Mat
variable {K : Type} [Field K] {r : ℕ}
variable [StarRing K]
end Mat
section Int
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
def AllInt (M : Matrix ι ι K) : Prop := ∀ i j, IsIntegral ℤ (M i j)
theorem AllInt.det {M : Matrix ι ι K} (hM : AllInt M) : IsIntegral ℤ M.det := by
  rw [Matrix.det_apply]
  refine IsIntegral.sum _ fun σ _ => ?_
  have hp : IsIntegral ℤ (∏ i, M (σ i) i) := IsIntegral.prod _ fun i _ => hM (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.neg
end Int
section Iso
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
  {ι : Type} [Fintype ι] [DecidableEq ι]
end Iso
section Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T T' : E}
def gramM (F : LFlag S r T) (F' : LFlag S r T') :
    Matrix (Fin (r + 1) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) E :=
  fromBlocks (diagonal fun a => if a = Fin.last r then -T else 0) (ZhatL F F') (ZhatL F F')ᴴ
    (diagonal fun a => if a = Fin.last r then -T' else 0)
end Lat
section Det
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end Det
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.LoopV.Cong


