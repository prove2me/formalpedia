-- Prove2me | Definitions.hex_99.hex_4a.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArcLiftingSetup
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArcLiftingSetup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:20:19.566547+00:00
-- url     : https://prove2.me/theorems/994a6c81-1263-518a-b2a1-12a4c1a7f521
-- title:
--   Arc Lifting Setup
-- statement:
--   Definitions and structural lemmas for Arc Lifting Setup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StatementFamilies/ArcLiftingSetup.lean

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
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
namespace Formalism.MainNotions.ArcLiftingSetup
open Formalism.BasicNotions
abbrev LayF (Dm : Formalism.MainNotions.DFamP) : Type 1 :=
  ∀ (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 52) (x : ℝ) (i : (Dm ε h0 h1).Ix x),
    Σ HW : Formalism.BasicNotions.HWOf ((Dm ε h0 h1).D x i).loc,
      Σ F : Formalism.BasicNotions.FonOf ((Dm ε h0 h1).D x i).loc ((Dm ε h0 h1).D x i).locA HW,
        Formalism.BasicNotions.CmpOf ((Dm ε h0 h1).D x i).loc ((Dm ε h0 h1).D x i).locA HW F
def OrbitValuationBound (Dm : Formalism.MainNotions.DFamP) (L : LayF Dm) : Prop :=
  ∃ C₀ : ℝ, ∀ (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 52), ∃ x0 : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ x : ℝ, x0 ≤ x →
    ∀ i : (Dm ε h0 h1).Ix x, aux₃ ((Dm ε h0 h1).D x i) (L ε h0 h1 x i).1 (L ε h0 h1 x i).2.1 C
def AdmF (Dm : Formalism.MainNotions.DFamP) (L : LayF Dm) : Prop :=
  ∃ CR CA CB CK Ckap : ℝ, ∀ (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 52), ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ i : (Dm ε h0 h1).Ix x,
      admitted ((Dm ε h0 h1).D x i) (L ε h0 h1 x i).1 (L ε h0 h1 x i).2.1 (L ε h0 h1 x i).2.2 CR CA CB CK Ckap
def KudlaFamilyStatement (Dm : Formalism.MainNotions.DFamP) (L : LayF Dm) : Prop := AdmF Dm L → OrbitValuationBound Dm L
end Formalism.MainNotions.ArcLiftingSetup
end


