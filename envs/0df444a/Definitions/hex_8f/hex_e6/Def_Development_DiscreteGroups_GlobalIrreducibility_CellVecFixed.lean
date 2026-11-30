-- Prove2me | Definitions.hex_8f.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_CellVecFixed
-- name    : Development_DiscreteGroups_GlobalIrreducibility_CellVecFixed
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:34:37.782137+00:00
-- url     : https://prove2.me/theorems/8fe6914d-97bf-50c8-b8b8-e90f1d908b8d
-- title:
--   Cell Vec Fixed
-- statement:
--   Definitions and structural lemmas for Cell Vec Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/CellVecFixed.lean

import Mathlib
import Definitions.hex_68.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_InCellMulRightIff
import Theorems.hex_06.hex_ff.Thm_DiscreteGroups_sglob_DzType_blk_eOne
import Theorems.hex_50.hex_f0.Thm_DiscreteGroups_sglob_DzType_cellFun_mul_left
import Theorems.hex_5c.hex_ec.Thm_DiscreteGroups_sglob_DzType_cellFun_mul_right
import Theorems.hex_92.hex_70.Thm_DiscreteGroups_sglob_DzType_eOne_mk
import Theorems.hex_d2.hex_9a.Thm_GlobalTheory_StepData_isOpen_KOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] DiscreteGroups.sglob.DzType.blk_eOne
attribute [local simp] DiscreteGroups.sglob.DzType.eOne_mk


set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
namespace DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {S : Subgroup (GL (Fin m) k)}
def cellVec (hS1 : KOne k (Fin m) ≤ S)
    (hS4 : ∀ y ∈ S, ∀ a, valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1) :
    IndSp (eOne m) (ofChar (1 : Levi k (fun _ : Fin m => Fin 1) →* ℂˣ)) :=
  ⟨⟨cellFun S, fun p g => by
      rw [cellFun_mul_left hS4]
      simp [dl]⟩,
    mem_smoothPart_of_nhds (Filter.mem_of_superset (GlobalTheory.StepData.isOpen_KOne.mem_nhds (one_mem _)) fun x hx =>
      Subtype.ext (funext fun g => cellFun_mul_right hS4 (hS1 hx) g))⟩
variable (hS1 : KOne k (Fin m) ≤ S)
  (hS4 : ∀ y ∈ S, ∀ a, valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1)
end DiscreteGroups.sglob.DzType


