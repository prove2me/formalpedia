-- Prove2me | Definitions.hex_1c.hex_32.Def_NS_Complexity
-- name    : NS_Complexity
-- status  : Definition
-- author  : @LG
-- created : 2026-12-11T01:04:17.308167+00:00
-- url     : https://prove2.me/theorems/1c3223ab-c939-59bb-8358-3524f6fc3741
-- title:
--   Nielsen–Semita: Complexity
-- statement:
--   The abstract complexity-model interface and its concrete standard Turing-machine instance. $P(M)$ and $NP(M)$ are the classes of languages decidable (resp. verifiable with polynomial certificate bound) in polynomial time; $\mathrm{PEqNP}(M)$ is the proposition $P(M)=NP(M)$. $\mathrm{StandardTMModel}$ fixes decision/verification to the concrete single-tape model and $\mathrm{SAT}$ to $\mathrm{SAT3Language}$.
-- source:
--   https://github.com/startigerjln/P-vs-NP-where-P-NP---Nielsen-with-work-from-Semita/blob/33798d46bd75d122a22790d7064f261ae3044382/NielsenSemita_P_eq_NP.lean#L237-L259

import Mathlib
import Definitions.hex_a2.hex_8f.Def_NS_Bool3CNF
import Definitions.hex_2f.hex_28.Def_NS_TuringMachine

namespace NielsenSemitaLogic
structure ComplexityModel where
  DecidesInTime : Language → (ℕ → ℕ) → Prop
  VerifiesInTime : Language → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  SAT : Language

def StandardTMModel : ComplexityModel where
  DecidesInTime := TMDecidesInTime
  VerifiesInTime := TMVerifiesInTime
  SAT := SAT3Language

def ClassP (M : ComplexityModel) : Set Language :=
  {L | ∃ t, IsPolyBound t ∧ M.DecidesInTime L t}

def ClassNP (M : ComplexityModel) : Set Language :=
  {L | ∃ t p, IsPolyBound t ∧ IsPolyBound p ∧ M.VerifiesInTime L t p}

def PEqNP (M : ComplexityModel) : Prop :=
  ClassP M = ClassNP M

end NielsenSemitaLogic


