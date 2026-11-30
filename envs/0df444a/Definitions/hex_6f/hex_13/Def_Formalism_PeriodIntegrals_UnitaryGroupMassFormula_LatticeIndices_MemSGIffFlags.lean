-- Prove2me | Definitions.hex_6f.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlags
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlags
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:06:22.604711+00:00
-- url     : https://prove2.me/theorems/6f13cb3e-1822-4ce2-9c18-158de5891570
-- title:
--   Mem SGIff Flags
-- statement:
--   Definitions and structural lemmas for Mem SGIff Flags, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSGIffFlags.lean

import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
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
variable {A : Type} [CommRing A] {r k : ℕ}
def zI : Idx r k := Sum.inr (Sum.inl (Sum.inr ()))
def wI (i : Fin k) : Idx r k := Sum.inr (Sum.inl (Sum.inl i))
def ColC (m : Matrix (Idx r k) (Idx r k) A) : Prop :=
  IsUpUni (b11 m) ∧ b21 m = 0 ∧ b31 m = 0 ∧ (∀ i, m (wI i) zI = 0) ∧ m zI zI = 1 ∧
    ∀ j, m (Sum.inr (Sum.inr j)) zI = 0
def RowC (m : Matrix (Idx r k) (Idx r k) A) : Prop :=
  IsUpUni (b33 m) ∧ b31 m = 0 ∧ b32 m = 0 ∧ (∀ i, m zI (wI i) = 0) ∧ m zI zI = 1 ∧
    ∀ j, m zI (Sum.inl j) = 0
end MassDataIdxStIm


