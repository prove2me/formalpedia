-- Prove2me | Definitions.hex_8c.hex_64.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_ColHLe
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_ColHLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:40:26.494054+00:00
-- url     : https://prove2.me/theorems/8c646d14-3654-52b8-9366-1c464308896e
-- title:
--   Col HLe
-- statement:
--   Definitions and structural lemmas for Col HLe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/ColHLe.lean

import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Definitions.hex_75.hex_d4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FormCoreSK
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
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
def hvE {A : Type*} [CommRing A] {n : ℕ} (x : Fin n → ℕ → A) (y : Matrix (Fin n) (Fin n) A) (c : ℕ) (h : Fin c → ℕ)
    (hh : ∀ k, h k ≤ n) : A :=
  ∏ k, (Matrix.of fun i t : Fin (h k) => ∑ a, x a i.val * y a (Fin.castLE (hh k) t)).det
def hvO {A : Type*} [CommRing A] {n : ℕ} (x : Fin n → ℕ → A) (y : Matrix (Fin n) (Fin n) A) (c : ℕ) (h : Fin c → ℕ) : A :=
  ∏ k, (catM (h k) y x).det
def colH {n : ℕ} (ν : Fin n → ℕ) (k : ℕ) : ℕ := (Finset.univ.filter fun t : Fin n => k < ν t).card
abbrev GenR (R : Type*) [CommRing R] (n : ℕ) : Type _ := MvPolynomial (ℕ × Fin n) (MvPolynomial (Fin n × Fin n) R)
def gX (R : Type*) [CommRing R] (n : ℕ) : Fin n → ℕ → GenR R n := fun a i => X (i, a)
def gY (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) (GenR R n) := fun a t => C (X (a, t))
def yV (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) := fun a t => X (a, t)
def unitM (R : Type*) [CommRing R] {n m : ℕ} (I : Fin m → Fin n) : Matrix (Fin n) (Fin n) R :=
  fun a t => if h : t.val < m then (if a = I ⟨t.val, h⟩ then 1 else 0) else 0
end Formalism.L2.PairingIndexBounds.Ent


