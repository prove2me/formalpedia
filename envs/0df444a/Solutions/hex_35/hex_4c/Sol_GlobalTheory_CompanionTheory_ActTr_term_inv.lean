-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ActTr.term_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:11:44.467315+00:00
-- url     : https://prove2.me/submissions/9f47b8e7-8a8e-4254-9a4c-112be8ae1bae

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_9e.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSat2InvTConj
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_c7.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ActTr
variable {Γ Γ' Y P : Type} [Group Γ] [Group Γ'] [Group Y] [Group P]
namespace GlobalTheory.CompanionTheory.ActTr
theorem _root_.solution [TopologicalSpace Γ] {e : Γ →* Y} {A : Subgroup Γ} {f : Γ → ℂ} {G : Y → ℂ} (hf : IsHecke A f) (z : Y)
    {l : Γ} (hl : l ∈ A) (hG : e l ∈ rStab G) (x : Γ) : f (x * l) * G (z * e (x * l)) = f x * G (z * e x) := by
  rw [(hf.2 l hl x).2, map_mul, ← mul_assoc, hG]
end GlobalTheory.CompanionTheory.ActTr
