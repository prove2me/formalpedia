-- Prove2me | Definitions.hex_78.hex_c2.Def_RNotes_PartI_Chapter05_ClassInvariantValues
-- name    : RNotes_PartI_Chapter05_ClassInvariantValues
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:18:51.380281+00:00
-- url     : https://prove2.me/theorems/78c26eca-f985-5fce-ab9a-e0d515f359b9
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.ClassInvariantValues
-- statement:
--   Support module `RNotes.PartI.Chapter05.ClassInvariantValues` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.ClassInvariantValues of the rnote repository at 70aab5fc.

import Mathlib
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_3b.hex_57.Def_RNotes_PartI_Chapter05_ClassInvariant23Proof
import Definitions.hex_be.hex_55.Def_RNotes_PartI_Chapter05_ClassInvariant31Proof
import Definitions.hex_65.hex_1c.Def_RNotes_PartI_Chapter05_ClassInvariant39Proof
import Definitions.hex_72.hex_d4.Def_RNotes_PartI_Chapter05_ClassInvariant47Proof

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Exact class-invariant product values for Entries 5.4.1--5.4.4

Independent of the elliptic-integral bridge: these statements concern only
explicit real nomes and convergent q-products. Taking real parts uses the
same qPochhammerInfinity as the original entry files.

Statements checked numerically at 50 digits (2026-12-01). A residual is no proof: an exact
modular-equation or class-polynomial certificate is needed (ChatGPT answer Q18505, section 3,
in chatgpt-answers/Q18505-1dd3eb22.md).
-/

namespace RNotes.PartI.Chapter05.ClassInvariantValues

open RNotes

/-- The normalized alternating-product value t_n, without elliptic integrals. -/
noncomputable def productValue (n : ℝ) : ℝ :=
  let q : ℝ := Real.exp (-Real.pi * Real.sqrt n)
  Real.sqrt 2 * Real.exp (-Real.pi * Real.sqrt n / 24) *
    (qPochhammerInfinity (q : ℂ) (-(q : ℂ))).re

/-- The degree-three class-invariant ratio G_(13/3) / G_39.
The exponential factor is the real q^(1/12), and the denominator
uses the nome q^3 with base (q^3)^2. -/
noncomputable def productRatio39 : ℝ :=
  let q : ℝ := Real.exp (-Real.pi * Real.sqrt (13 / 3))
  Real.exp (-Real.pi * Real.sqrt (13 / 3) / 12) *
    (qPochhammerInfinity (-(q : ℂ)) ((q : ℂ) ^ 2)).re /
      (qPochhammerInfinity (-((q : ℂ) ^ 3)) ((q : ℂ) ^ 6)).re

/-- (B_47): the exact normalized class-invariant product value satisfies
the quintic needed for Entry 5.4.1, (5.4.4)--(5.4.5).
Source: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem productValue47_eqn :
    let x := productValue 47
    x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + x ^ 2 - 1 = 0 := by
  exact ClassInvariant47Proof.value47

/-- (B_39): the exact class-invariant product ratio satisfies the quartic
needed for Entry 5.4.2, (5.4.10)--(5.4.11).
Source: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem productRatio39_eqn :
    let y := productRatio39
    y ^ 4 - y ^ 3 - y ^ 2 - y + 1 = 0 := by
  exact ClassInvariant39Proof.value39

/-- (B_23): the exact normalized class-invariant product value satisfies
the cubic needed for Entry 5.4.3, (5.4.16).
Source: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem productValue23_eqn :
    let x := productValue 23
    x ^ 3 + x ^ 2 - 1 = 0 := by
  exact ClassInvariant23Proof.value23

/-- (B_31): the exact normalized class-invariant product value satisfies
the cubic needed for Entry 5.4.4, (5.4.18).
Source: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem productValue31_eqn :
    let x := productValue 31
    x ^ 3 + x - 1 = 0 := by
  exact ClassInvariant31Proof.value31

end RNotes.PartI.Chapter05.ClassInvariantValues


