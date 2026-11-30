-- Prove2me | Definitions.hex_94.hex_27.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameLetterGLActionRepresentationKeepsHarmonic
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameLetterGLActionRepresentationKeepsHarmonic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:41:56.458754+00:00
-- url     : https://prove2.me/theorems/9427e42a-67d4-57da-a308-af56a13c7fe4
-- title:
--   Frame Letter GLAction Representation Keeps Harmonic
-- statement:
--   Definitions and structural lemmas for Frame Letter GLAction Representation Keeps Harmonic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameLetterGLActionRepresentationKeepsHarmonic.lean

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical
namespace GlobalTheory.FrameRead
open GlobalTheory.Harm Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  (Dw : Datum H) {n : ℕ} {Ix : Type} [Fintype Ix] {pl : Ix → (E →+* ℂ)}
noncomputable def IsEnum.idx (h : IsEnum H pl) (t : {τ : E →+* ℂ // InPsi H τ}) : Ix :=
  ((h.2 t.1).1 t.2).choose
end GlobalTheory.FrameRead


