-- Prove2me | Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T03:39:36.059374+00:00
-- url     : https://prove2.me/theorems/91bf95b3-6b71-5741-ab7d-6be6121146bb
-- title:
--   St Closed
-- statement:
--   Definitions and structural lemmas for St Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StClosed.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
def IntE (x : E) : Prop := ∃ o : 𝓞 E, (o : E) = x
def StSet (W : Matrix (Fin n) (Fin n) E) : Set (Matrix.GeneralLinearGroup (Fin n) E) :=
  {a | Formalism.MainNotions.S.IsLoUni (a : Matrix (Fin n) (Fin n) E) ∧ ∃ b : Matrix (Fin n) (Fin n) E,
    Formalism.MainNotions.S.IsUpUni b ∧ (a : Matrix (Fin n) (Fin n) E) * W * b = W}
def BddDen (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) E)) : Prop :=
  ∃ N : ℕ, N ≠ 0 ∧ ∀ h ∈ H, ∀ i j, IntE ((N : E) * (h : Matrix (Fin n) (Fin n) E) i j)
def CongIn (W : Matrix (Fin n) (Fin n) E) (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) E)) : Prop :=
  ∃ N : ℕ, N ≠ 0 ∧ ∀ a : Matrix.GeneralLinearGroup (Fin n) E, a ∈ StSet W →
    (∀ i j, IntE (((a : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j) / (N : E))) → a ∈ H
def StClosed : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (W : Matrix (Fin n) (Fin n) E),
    (1 : Matrix.GeneralLinearGroup (Fin n) E) ∈ StSet W ∧
    (∀ a ∈ StSet W, ∀ b ∈ StSet W, a * b ∈ StSet W) ∧ (∀ a ∈ StSet W, a⁻¹ ∈ StSet W)
def Commens : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (W : Matrix (Fin n) (Fin n) E)
    (H K : Subgroup (Matrix.GeneralLinearGroup (Fin n) E)),
    (H : Set (Matrix.GeneralLinearGroup (Fin n) E)) ⊆ StSet W → BddDen H → CongIn W K → K.relIndex H ≠ 0
end Formalism.L2.SG.Pf.StabilizerIndexVolumes


