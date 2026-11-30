-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.mem_integralGL_iff_patCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:54:37.107306+00:00
-- url     : https://prove2.me/submissions/845784d8-2fcc-4a03-bb10-2cc15a3f7348

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_0f.hex_c8.Thm_GroundTheory_Automorphic_Parabolic_inv_apply_mem_integer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable (γ : Fin n → ℕ) (T : Fin n → Fin n → Prop) [DecidableRel T]
variable {γ T}
variable (hT : ∀ i j, T i j → γ i < γ j)
include hT
variable {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
include hU
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {g : GL (Fin n) F} (hg : g ∈ U) :
    g ∈ integralGL F n ↔ ∀ p : PatIdx T, patCoord T g p ∈ 𝒪[F] := by
  constructor
  · intro h p
    exact ((mem_integralGL_iff F n).1 h).1 p.1.1 p.1.2
  · intro h
    have hint : ∀ i j, (g : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
      intro i j
      by_cases hij : T i j
      · exact h ⟨(i, j), hij⟩
      · rw [(hU g).1 hg i j hij, one_apply]
        split_ifs
        · exact one_mem _
        · exact zero_mem _
    exact (mem_integralGL_iff F n).2 ⟨hint, inv_apply_mem_integer hT hU hg hint⟩
end GroundTheory.Automorphic.Parabolic
