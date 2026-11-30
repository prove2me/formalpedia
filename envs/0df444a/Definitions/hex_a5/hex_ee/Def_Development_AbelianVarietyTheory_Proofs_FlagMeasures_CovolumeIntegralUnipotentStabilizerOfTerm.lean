-- Prove2me | Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentStabilizerOfTerm
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentStabilizerOfTerm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T22:12:23.92146+00:00
-- url     : https://prove2.me/theorems/a5ee73f8-94f0-5032-986c-4a16882b4c39
-- title:
--   Covolume Integral Unipotent Stabilizer Of Term
-- statement:
--   Definitions and structural lemmas for Covolume Integral Unipotent Stabilizer Of Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeIntegralUnipotentStabilizerOfTerm.lean

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_40.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeCongruenceStabiliser
import Definitions.hex_a3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringOHolds
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_81.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometryStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LoopC.CovTerm
section Pt
variable {K : Type} [Field K] (τ : K →+* ℂ)
noncomputable def lm (bs : List (K × ℕ)) (l : ℕ) : K :=
  (Matrix.of fun i j : Fin l => ptEntry bs i j).det
noncomputable def entP (bs : List (K × ℕ)) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, ∏ j ∈ Finset.range n, max 1 ‖τ (ptEntry bs i j)‖
noncomputable def gg2 (x : ℝ) : ℝ := max 1 x * max 1 x⁻¹
end Pt
section Red
open GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
variable {ι : Type} [Fintype ι] (τ : ι → (K →+* ℂ))
noncomputable def PiZ (Z : Matrix (Fin N) (Fin N) K) : ℝ :=
  ∏ v, ∏ l ∈ Finset.range N, max 1 ‖τ v (leadMinorE Z (l + 1))‖
end Red
section Sign
open GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] {r : ℕ}
end Sign
end GlobalTheory.LoopC.CovTerm


