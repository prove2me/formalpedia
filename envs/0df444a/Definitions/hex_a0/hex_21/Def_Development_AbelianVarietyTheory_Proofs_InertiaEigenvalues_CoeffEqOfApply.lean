-- Prove2me | Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T13:36:06.018136+00:00
-- url     : https://prove2.me/theorems/a0218781-2440-5e20-9e74-9babc2a94675
-- title:
--   Coeff Eq Of Apply
-- statement:
--   Definitions and structural lemmas for Coeff Eq Of Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffEqOfApply.lean

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.SenLines GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen
namespace GlobalTheory.SenLines.Coords
variable {F M : Type} [Field F] [AddCommGroup M] [Module F M]
def zc (c : F⟦X⟧) (n : ℤ) : F := if 0 ≤ n then coeff n.toNat c else 0
def lines {r : ℕ} (u : Fin r → ℤ) (d : Fin r → M) (c : Fin r → F⟦X⟧) : ℤ → M :=
  ∑ k, serLine (u k) (d k) (c k)
end GlobalTheory.SenLines.Coords


