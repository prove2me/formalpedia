-- Prove2me | Definitions.hex_47.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamTwists_ContinuousCyclotomicCharacter
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamTwists_ContinuousCyclotomicCharacter
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T14:43:46.081058+00:00
-- url     : https://prove2.me/theorems/47a3c83a-2d16-537c-bdc6-68fac385ef14
-- title:
--   Continuous Cyclotomic Character
-- statement:
--   Definitions and structural lemmas for Continuous Cyclotomic Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DeRhamPotentiallySemistable/DeRhamTwists/ContinuousCyclotomicCharacter.lean

import Definitions.hex_db.hex_53.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamPlusCondition_IsDRPlus
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap


set_option autoImplicit false
noncomputable section
namespace DeRhamTwist.Twist
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst
variable {l : ℕ} [Fact l.Prime]
def chi0 (l : ℕ) [Fact l.Prime] : (PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) →* ℤ_[l]ˣ :=
  (cyclotomicCharacter (PadicAlgCl l) l).comp
    (MulSemiringAction.toRingAut (PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) (PadicAlgCl l))
def sv (n : ℕ) (g : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) : ℚ_[l] :=
  ((((chi0 l g)⁻¹ ^ n : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l])
def sc (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (n : ℕ) : K.fixingSubgroup →* ℚ_[l]ˣ :=
  (Units.map (PadicInt.Coe.ringHom (p := l)).toMonoidHom).comp
    (((chi0 l).comp K.fixingSubgroup.subtype)⁻¹ ^ n)
def twist (K : IntermediateField ℚ_[l] (PadicAlgCl l)) {d : ℕ}
    (ρ : K.fixingSubgroup →* GL (Fin d) ℚ_[l]) (n : ℕ) : K.fixingSubgroup →* GL (Fin d) ℚ_[l] where
  toFun σ := Units.map (algebraMap ℚ_[l] (Matrix (Fin d) (Fin d) ℚ_[l])).toMonoidHom (sc K n σ) * ρ σ
  map_one' := by simp
  map_mul' σ τ := by
    apply Units.ext
    simp only [map_mul, Units.val_mul, Units.coe_map, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    exact Algebra.commutes _ _
end DeRhamTwist.Twist


