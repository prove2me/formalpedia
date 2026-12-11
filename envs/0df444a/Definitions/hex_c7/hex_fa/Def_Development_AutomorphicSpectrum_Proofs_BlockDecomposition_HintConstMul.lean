-- Prove2me | Definitions.hex_c7.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMul
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:23.877404+00:00
-- url     : https://prove2.me/theorems/c7fa47fb-3af5-50bf-9521-5e20c0fb3a88
-- title:
--   Hint Const Mul
-- statement:
--   Definitions and structural lemmas for Hint Const Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HintConstMul.lean

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_9e.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSat2InvTConj
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BCT
namespace GlobalTheory.CompanionTheory.ActTr
section Hint
variable {Γ Γ' : Type} [Group Γ] [Group Γ']
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
end Hint
section Act
variable {Γ Γ' Y P : Type} [Group Γ] [Group Γ'] [Group Y] [Group P]
def act (e : Γ →* Y) (K : Subgroup Γ) (f : Γ → ℂ) (G : Y → ℂ) : Y → ℂ :=
  fun z => hint K fun m => f m * G (z * e m)
def Sm [TopologicalSpace Γ] (e : Γ →* Y) (G : Y → ℂ) : Prop :=
  IsOpen (((rStab G).comap e : Subgroup Γ) : Set Γ)
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
def Lev [TopologicalSpace P] (fH : P →* Y) (G : Y → ℂ) : Prop :=
  ∃ U : Subgroup P, IsOpen (U : Set P) ∧ ∀ u ∈ U, ∀ x, G (x * fH u) = G x
variable [TopologicalSpace P] [IsTopologicalGroup P]
end Act
end GlobalTheory.CompanionTheory.ActTr
end


