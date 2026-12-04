-- Prove2me | Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IdxMatNF
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IdxMatNF
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:04:01.790896+00:00
-- url     : https://prove2.me/theorems/07bcf95f-68c5-51b4-94ee-2cd2f49aed59
-- title:
--   Idx Mat NF
-- statement:
--   Definitions and structural lemmas for Idx Mat NF, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/IdxMatNF.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.QNF
open Formalism.BasicNotions Formalism.L2.DIV
def nfMat {E : Type} [Field E] (n c : ℕ) (q : E) (nn : Fin c → ℤ) (z : Fin n → E) : Matrix (Fin (n + c)) (Fin (n + c)) E :=
  fun a b =>
    if hb : b.1 < n then (if a = b then 1 else 0)
    else if hab : a = b then q ^ nn ⟨b.1 - n, by have := b.isLt; omega⟩
    else if h : b.1 = n ∧ a.1 < n then q ^ nn ⟨0, by have := b.isLt; omega⟩ * z ⟨a.1, h.2⟩ else 0
def MatNF {X : Formalism.L2.Col.Fields} (Pr : Formalism.L2.Col.Primes X) (R : Ranks) (j : ℕ) (v : HeightOneSpectrum (𝓞 X.E))
    (h : Formalism.L2.Col.AutY X R j) : Prop :=
  ∃ (nn : Fin (Formalism.L2.Col.cOf R j) → ℤ) (z : Fin (R.N j) → X.E),
    (∀ i, -(j : ℤ) ≤ nn i ∧ nn i ≤ 0) ∧
    (fun l : Fin (R.N j + Formalism.L2.Col.cOf R j) => if h : l.1 < R.N j then z ⟨l.1, h⟩ else 0) ∈
      Formalism.L2.Col.lamYat (Pr := Pr) (R := R) j v ∧
    (Formalism.L2.Col.lamYat (Pr := Pr) (R := R) j v).map (h.toLinearMap.restrictScalars (𝓞 X.E)) =
      (Formalism.L2.Col.lamYat (Pr := Pr) (R := R) j v).map
        ((Matrix.toLin' (nfMat (R.N j) (Formalism.L2.Col.cOf R j) ((Formalism.L2.Col.qOf v : ℕ) : X.E) nn z)).restrictScalars (𝓞 X.E))
def IdxMatNF {X : Formalism.L2.Col.Fields} {Pr : Formalism.L2.Col.Primes X} {R : Ranks} {Q : Finset (HeightOneSpectrum (𝓞 X.E))}
    (L : Formalism.L2.Col.ChIdx X Pr R Q) : Prop :=
  ∀ (j : ℕ) (b : L.β j) (v : ↥(Formalism.L2.Col.uSG Pr.vGs Q)), v.1 ∉ Pr.vGs → 1 ≤ j → j + 2 ≤ R.m → MatNF Pr R j v.1 (L.h j b v)
end GlobalTheory.QNF
end


