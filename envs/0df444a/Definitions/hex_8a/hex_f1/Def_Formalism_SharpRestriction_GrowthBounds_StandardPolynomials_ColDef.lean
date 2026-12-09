-- Prove2me | Definitions.hex_8a.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColDef
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColDef
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T17:53:09.120642+00:00
-- url     : https://prove2.me/theorems/8af12bc9-89fb-59eb-93bb-219624777d44
-- title:
--   Col Def
-- statement:
--   Definitions and structural lemmas for Col Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColDef.lean

import Definitions.hex_d3.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColNumDef
import Definitions.hex_5b.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_CanonicalTranslateJetIdentity
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
def lamS (X : Loc) (j : Fin (numSeg X.TT)) : Fin (2 * segS X.TT j + 1 + 1) → X.TT × Bool :=
  Fin.cons (topStart X j, true) (fun a : Fin (2 * segS X.TT j + 1) =>
    if h : (a : ℕ) < 2 * segS X.TT j then (topOdd X j ⟨(a : ℕ) / 2, by omega⟩, decide ((a : ℕ) % 2 = 0))
    else (topEnd X j, true))
def posS (X : Loc) (j : Fin (numSeg X.TT)) : Fin (2 * segS X.TT j + 1 + 1) → ℤ :=
  Fin.cons ((segStart X.TT j).val : ℤ) (fun a : Fin (2 * segS X.TT j + 1) =>
    if h : (a : ℕ) < 2 * segS X.TT j then ((segStart X.TT j).val : ℤ) + ((segDists X.TT j).get (⟨(a : ℕ) / 2, by omega⟩ : Fin (segS X.TT j)) : ℕ)
    else ((segStart X.TT j).val : ℤ) + (segG X.TT j : ℕ))
def LLseg (X : Loc) (j : Fin (numSeg X.TT)) : LiftLetters (Fin (2 * segS X.TT j + 1 + 1)) where
  vec := fun i => (lamS X j i).2
  pos := posS X j
def zS (X : Loc) (j : Fin (numSeg X.TT)) : ℤ := ((segStart X.TT j).val : ℤ) + (segG X.TT j : ℕ)
def phiS (X : Loc) (j : Fin (numSeg X.TT)) :
    Fin (2 * segS X.TT j + 1 + 1) × Fin (1 + X.m) → (X.TT × Bool) × Fin (X.m + 1) :=
  fun v => (lamS X j v.1, Fin.cast (Nat.add_comm 1 X.m) v.2)
end Formalism.MainNotions.ColumnSystems.Pf


