-- Prove2me | Definitions.hex_31.hex_b4.Def_ChvatalOneHard398_SAT_PolyBridge
-- name    : ChvatalOneHard398_SAT_PolyBridge
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:59:50.156719+00:00
-- url     : https://prove2.me/theorems/31b4c0d6-c606-5aa4-b9c7-4e987cf61720
-- title:
--   Symbol-word codings for the Boolean polynomial-time calculus
-- statement:
--   Infrastructure for transferring polynomial-time computability between the symbol-level Turing-machine model used in this mission and the Boolean polynomial-time calculus `OAI.MetricKMedian.Binary.Automatic.Poly`.
--
--   A tape symbol $s\in\mathrm{Sym}=\{0,1,2,3\}$ is written as the two bits $(s \bmod 2,\ [s\ge 2])$, and a word over $\mathrm{Sym}$ is coded by the generic list coding of the calculus. For an encoding $e:\alpha\to\mathrm{Sym}^*$, the wrapper type $\mathrm{Coded}\,e$ carries a value $a\in\alpha$ whose Boolean code is the code of the symbol word $e(a)$.
--
--   Two elementary facts are included: reading off the symbol word $e(a)$ from $\mathrm{Coded}\,e$ is computed by the identity program, and a polynomial-time map producing the word $e(g(a))$ yields a polynomial-time map into $\mathrm{Coded}\,e$.
--
--   **Formalization Note.** This is auxiliary infrastructure (no mathematical content from the paper); it lets polynomial-time claims `PolyTime ea eb f` be reduced to, and imported from, the compositional `Poly` calculus.
-- source:
--   Auxiliary infrastructure for Del Pia, STOC 2027 submission #398 (polynomial-time claims of Lemma 18, Lemma 25, Theorem 26)

import Mathlib
import Definitions.hex_93.hex_a7.Def_ChvatalOneHard398_SAT_Encoding
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

namespace ChvatalOneHard398.SAT.Bridge
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

/-- A tape symbol of `Sym = Fin 4` written as two bits. -/
def symCode (s : Sym) : List Bool := [decide (s.val % 2 = 1), decide (2 ≤ s.val)]

instance instCodingSym : Coding Sym := ⟨symCode⟩

/-- A value of `α` carried through the Boolean polynomial-time calculus by its symbol encoding
`e`: its Boolean code is the Boolean code of the symbol word `e a`. -/
structure Coded {α : Type} (e : α → List Sym) where
  val : α

instance instCodingCoded {α : Type} (e : α → List Sym) : Coding (Coded e) :=
  ⟨fun x => Coding.encode (e x.val)⟩

instance instInhabitedCoded {α : Type} [Inhabited α] (e : α → List Sym) : Inhabited (Coded e) :=
  ⟨⟨default⟩⟩

theorem coded_val_poly {α : Type} (e : α → List Sym) : Poly (fun x : Coded e => e x.val) :=
  ⟨PolyProgram.of_word (PolyProgram.identity id) (fun _ => rfl)⟩

theorem coded_mk_poly {α β : Type} [Coding α] {e : β → List Sym} {g : α → β}
    (h : Poly (fun a => e (g a))) : Poly (fun a => (⟨g a⟩ : Coded e)) :=
  ⟨h.program.recode id (fun _ => rfl) (fun _ => rfl)⟩

end ChvatalOneHard398.SAT.Bridge


