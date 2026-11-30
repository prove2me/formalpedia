-- Prove2me | Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:15:02.368163+00:00
-- url     : https://prove2.me/theorems/366349f3-99d9-5108-8346-afff0ffd17cc
-- title:
--   Eval Id Frame Row Act
-- statement:
--   Definitions and structural lemmas for Eval Id Frame Row Act, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
namespace BidetPairing
section Heights
variable {n : ℕ} {ν : Fin n → ℕ}
end Heights
section Compl
variable {n : ℕ} {μ : Fin n → ℕ}
end Compl
def lhsO (A : Type) [CommRing A] (n : ℕ) (μ : Fin n → ℕ) (c : ℕ) (x : Fin n → ℕ → A)
    (I : ∀ k : Fin c, Fin (n - colH μ k.val) → Fin n) : A :=
  fockR (hvO (fun a i => C (x a i)) (yV A n) c (fun k => colH μ k.val))
    (bideterminant A (fun k : Fin c => n - colH μ k.val) (fun _ => Nat.sub_le _ _) I)
def rhsO (A : Type) [CommRing A] (n : ℕ) (μ : Fin n → ℕ) (c : ℕ) (x : Fin n → ℕ → A)
    (I : ∀ k : Fin c, Fin (n - colH μ k.val) → Fin n) : A :=
  (∏ k : Fin c, (catM (colH μ k.val) (unitM A (I k)) x).det) *
    fockR (hw A le_rfl fun t : Fin n => c - μ t.rev) (hw A le_rfl fun t : Fin n => c - μ t.rev)
section Maps
variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
end Maps
end BidetPairing
open BidetPairing
end Formalism.L2.PairingIndexBounds.Ent


