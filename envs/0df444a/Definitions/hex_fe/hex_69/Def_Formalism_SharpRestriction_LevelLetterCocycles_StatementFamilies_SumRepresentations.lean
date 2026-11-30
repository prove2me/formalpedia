-- Prove2me | Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:08:23.32619+00:00
-- url     : https://prove2.me/theorems/fe69f3b9-182f-401a-985c-9bda551369ef
-- title:
--   Sum Representations
-- statement:
--   Definitions and structural lemmas for Sum Representations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StatementFamilies/SumRepresentations.lean

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.MainNotions
def ConclusionF1 {eps : ℝ} (Fm : FamP eps) : Prop := ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Conclusion1 (Fm.D x i)
def ConclusionF2 {eps : ℝ} (Fm : FamP eps) : Prop := ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Conclusion2 (Fm.D x i)
def AdmAF {eps : ℝ} (Fm : FamP eps) : Prop := ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, AdmAt (Fm.D x i)
def AdmF {eps : ℝ} (Fm : FamP eps) : Prop := ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, admitted (Fm.D x i)
def KudlaFamilyStatement {eps : ℝ} (Fm : FamP eps) : Prop := (AdmAF Fm → ConclusionF1 Fm) ∧ (AdmF Fm → ConclusionF2 Fm)
end Formalism.MainNotions.SumRepresentations
end


