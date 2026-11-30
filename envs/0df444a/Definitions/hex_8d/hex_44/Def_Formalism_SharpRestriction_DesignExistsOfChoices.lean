-- Prove2me | Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
-- name    : Formalism_SharpRestriction_DesignExistsOfChoices
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:17:39.954853+00:00
-- url     : https://prove2.me/theorems/8d442873-2095-59c3-b0b3-7145a422c29f
-- title:
--   Design Exists Of Choices
-- statement:
--   Definitions and structural lemmas for Design Exists Of Choices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/DesignExistsOfChoices.lean

import Definitions.hex_4e.hex_4a.Def_Formalism_SharpRestriction_MuTuOfTuSize
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_e0.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlignN
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions
open Formalism.BasicNotions
def MinkDiv : Prop := ∀ n : ℕ, MinkMult n (minkM n)
def DGamDvdF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u,
    ((Fm.D x i).mem u).C.DGam ∣ minkM (2 * (Fm.D x i).R.f * (Fm.D x i).R.N (Fm.D x i).R.m)
def CodeUpF {eps : ℝ} (Fm : FamP eps) (C0 CH : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
    (Fintype.card (Fm.D x i).what₂.Word : ℝ) ≤ C0 * GamOf (Fm.L x i) ^ 2 * x ^ CH + 1
def DesignChoices (𝒞 : FamClass) (C0 : ℝ) (cT : ℝ → ℝ → ℝ) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ ε0 → ∀ K : TransportedAlt, ∃ (Fm : FamP eps) (CH C5 Cb : ℝ),
    𝒞 Fm ∧ 0 ≤ CH ∧ Fm.Large K CH ∧ 0 < C5 ∧ 0 < Cb ∧ ThickSetEventually Fm ∧ ChosenTT Fm ∧ ChosenBad Fm Cb ∧ ChosenQD Fm C5 ∧
      ChosenCode Fm C0 CH ∧ BoxesF Fm ∧ QDRowsF Fm ∧ DGamDvdF Fm ∧ cT eps Fm.CYL ≤ Fm.CTu ∧
      TameDistinctF Fm ∧ Fm.CF = CH ∧ CodeUpF Fm C0 CH ∧ Fm.CYL ≤ 9
end Formalism.MainNotions
end


