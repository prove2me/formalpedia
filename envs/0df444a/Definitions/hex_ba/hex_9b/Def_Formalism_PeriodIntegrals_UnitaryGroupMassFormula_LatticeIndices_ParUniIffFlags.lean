-- Prove2me | Definitions.hex_ba.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParUniIffFlags
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParUniIffFlags
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:46:47.633057+00:00
-- url     : https://prove2.me/theorems/ba9bda66-7c15-5e70-bd6f-9d5050a79fdc
-- title:
--   Par Uni Iff Flags
-- statement:
--   Definitions and structural lemmas for Par Uni Iff Flags, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ParUniIffFlags.lean

import Definitions.hex_8b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_RowFlagIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3
open Formalism.DoubleCosetMeasures (IsUpUni isUpUni_inv isUpUni_det)
variable {K : Type} [Field K] {r k : ℕ}
def posW (i : Fin k) : Set (Idx r k) := Set.range Sum.inl ∪ wI '' {j | j < i}
def ColW (m : Matrix (Idx r k) (Idx r k) K) : Prop :=
  ∀ i : Fin k, m *ᵥ Pi.single (wI i) 1 - Pi.single (wI i) 1 ∈
    Submodule.span K ((fun j => Pi.single j (1 : K)) '' posW (r := r) i)
end MassDataIdxStIm


