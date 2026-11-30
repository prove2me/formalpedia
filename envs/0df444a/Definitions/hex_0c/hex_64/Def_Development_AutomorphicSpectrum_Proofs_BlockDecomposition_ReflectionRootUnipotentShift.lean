-- Prove2me | Definitions.hex_0c.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootUnipotentShift
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootUnipotentShift
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:16:40.366116+00:00
-- url     : https://prove2.me/theorems/0c6408f0-ec72-5463-a601-bb299e7029b8
-- title:
--   Reflection Root Unipotent Shift
-- statement:
--   Definitions and structural lemmas for Reflection Root Unipotent Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionRootUnipotentShift.lean

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_55.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnitaryRootEmbedding
import Definitions.hex_9f.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpperTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot
namespace GlobalTheory.CompanionTheory.SwapRoot.Unip
variable {L : Type} [Field L] {n : ℕ}
noncomputable def UT (A : Matrix (Fin n) (Fin n) L) : Prop :=
  _root_.UpperTheory.Reformulated.B.UpperTriangular.UT A
def pn (n a b : ℕ) : ℕ :=
  if b = a then a + 1 else if b = a + 1 then a else
    if b = n - 2 - a then n - 1 - a else if b = n - 1 - a then n - 2 - a else b
theorem pn_lt {a b : ℕ} (h : 2 * (a + 2) ≤ n) (hb : b < n) : pn n a b < n := by
  unfold pn; split_ifs <;> omega
def pF (a : ℕ) (h : 2 * (a + 2) ≤ n) (b : Fin n) : Fin n := ⟨pn n a b.val, pn_lt h b.2⟩
end GlobalTheory.CompanionTheory.SwapRoot.Unip
end


