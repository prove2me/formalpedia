-- Prove2me | Definitions.hex_e1.hex_a0.Def_HRC_LS1
-- name    : HRC_LS1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:59:49.719+00:00
-- url     : https://prove2.me/theorems/e1a0cf68-14be-5ea0-88b6-06058d4d8a4e
-- title:
--   Hypergraph recovery library, part LS1 (linear-space machines)
-- statement:
--   Part `HRC_LS1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component LS (linear-space machines).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. Machine-level infrastructure: a time/space-aware compilation of Complexitylib multi-tape Turing machines into TM2 machines, a calculus of functions computable in polynomial time and linear space, binary arithmetic, streaming bit folds, and the streaming update machine with its parsers.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.LS.Deps`
--
--   - `Solutions.LS.UpdDefs`: The streaming update algorithm (definitions)
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; the streaming model of Section 2 (update machine)

import Mathlib
import Definitions.hex_44.hex_b8.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_BigO_Bounds
import Definitions.hex_d8.hex_53.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_BigO_Constructible
import Definitions.hex_f9.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_BigO_FunProp
import Definitions.hex_31.hex_3f.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_BigO_FunPropLists
import Definitions.hex_fb.hex_bb.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_BigO_Lists
import Definitions.hex_14.hex_8a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_BigO_PolyTime
import Definitions.hex_f4.hex_39.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_Degree_Primitives
import Definitions.hex_56.hex_c2.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_Lists
import Definitions.hex_c0.hex_cd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_Quantitative
import Definitions.hex_ff.hex_2e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_Streaming
import Definitions.hex_a2.hex_96.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_IntBinary
import Definitions.hex_18.hex_75.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List_Size
import Definitions.hex_3c.hex_47.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_StreamFold
import Definitions.hex_1e.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_BinaryAddition
import Definitions.hex_b8.hex_d5.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_BinaryComparison
import Definitions.hex_4e.hex_58.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_OCombinators
import Definitions.hex_47.hex_50.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_OLoops
import Definitions.hex_8b.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_OPrimitives
import Definitions.hex_03.hex_77.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_ResourceFacts
import Definitions.hex_3b.hex_96.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Plumbing_Tidy_Basic
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_33.hex_5f.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_TapeLemmas

section
end
section
namespace HypRecov.LS
def ctrlNext (c : Fin 17) (b : Bool) : Fin 17 :=
  if h : c.val < 10 then
    (if c.val % 2 = 0 then (if b then ⟨c.val + 1, by omega⟩ else ⟨c.val + 2, by omega⟩)
      else ⟨c.val - 1, by omega⟩)
  else if c.val = 10 then (if b then 11 else 13)
  else if c.val = 11 then (if b then 12 else 10)
  else if c.val = 12 then 11
  else if c.val = 13 then 14
  else if c.val = 14 then (if b then 15 else 16)
  else if c.val = 15 then 14
  else 16
def initReg (q : ℕ) : ℕ × ℕ × ℕ := (q, 0, 1 % q)
def regStep (b : Bool) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (t.1, (t.2.1 + (if b then t.2.2 else 0)) % t.1, (t.2.2 + t.2.2) % t.1)
def regResidue (sgn : Bool) (t : ℕ × ℕ × ℕ) : ℕ :=
  if sgn then (t.1 - t.2.1) % t.1 else t.2.1
def updStep (mods : List Bool → List ℕ) (st : (Fin 17 × List Bool) × List (ℕ × ℕ × ℕ))
    (b : Bool) : (Fin 17 × List Bool) × List (ℕ × ℕ × ℕ) :=
  ((ctrlNext st.1.1 b, if st.1.1.val ≤ 13 then st.1.2 ++ [b] else st.1.2),
    if st.1.1.val = 13 then (mods (st.1.2 ++ [b])).map initReg
    else if st.1.1.val = 15 then st.2.map (regStep b) else st.2)
def updInit : (Fin 17 × List Bool) × List (ℕ × ℕ × ℕ) := ((0, []), [])
def updFinish (h : List Bool × List ℕ → List Bool)
    (st : (Fin 17 × List Bool) × List (ℕ × ℕ × ℕ)) : List Bool :=
  h (st.1.2, st.2.map (regResidue (st.1.2.getLast?.getD false)))
def updFun (mods : List Bool → List ℕ) (h : List Bool × List ℕ → List Bool)
    (x : List Bool) : List Bool :=
  updFinish h (x.foldl (updStep mods) updInit)
end HypRecov.LS

end


