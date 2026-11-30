-- Prove2me | Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:40:32.351133+00:00
-- url     : https://prove2.me/theorems/d22dddfd-4c9d-5cf8-a08e-2339a9dc22af
-- title:
--   Log Size Nonneg
-- statement:
--   Definitions and structural lemmas for Log Size Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
namespace GlobalTheory.CompanionTheory.PosYGlobal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def bform (d : GL (Fin n) E) (x v : Fin n → E) : E :=
  ∑ i, conjE E (x i) * ((d⁻¹ : GL (Fin n) E).val *ᵥ v) i
abbrev Stb (d : GL (Fin n) E) (W : Submodule E (Fin n → E)) : Prop := img (nrm d) W = W
def Comp {m : ℕ} (e f : Fin m → SignType) : Prop := ∀ i, e i ≠ 0 → f i ≠ 0 → e i = f i
section Poset
variable {d : GL (Fin n) E} {m : ℕ} {Wof : (Fin m → SignType) → Submodule E (Fin n → E)}
end Poset
end GlobalTheory.CompanionTheory.PosYGlobal
end


