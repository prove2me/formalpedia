-- Prove2me | Definitions.hex_ea.hex_ed.Def_DynApproxIdx_Main_NativeIsolatedStaticSource
-- name    : DynApproxIdx_Main_NativeIsolatedStaticSource
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:42:30.39641+00:00
-- url     : https://prove2.me/theorems/eaed52f6-61b0-5f1d-be50-630e1999ba60
-- title:
--   Rebase a paused static build after unrelated heap writes
-- statement:
--   An ordinary native static build whose reads stay in its assigned region retains exactly its progress and owned memory when the rest of the heap changes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b1.hex_b3.Def_DynApproxIdx_Main_NativeRunKnownStaticBuild

namespace DynApproxIdx.Main.NativeIsolatedStaticSource
open DynBrooks RangeTree.RAM
open NativeSharedBuildStep (decode accessible visible image)
open NativeBuildSourceTrace (Encodes Represents)

def live (A : Set ℕ) (i : ℕ) : Prop := i<128 ∨ i∈A

def same {w : ℕ} (A : Set ℕ) (s c : Config w) :=
  s.pc=c.pc ∧ ∀i,live A i → s.mem i=c.mem i

def noChange {w : ℕ} (A : Set ℕ) (s c : Config w) :=
  ∀i,¬live A i → c.mem i=s.mem i

structure Reads {w : ℕ} (f steps : ℕ) (A : Set ℕ) (Q : Program) (ops : List NativeSharedBuildStep.Op)
    (η : ℕ → BitVec w) (s : Config w) : Prop where
  source : NativeRunKnownStaticBuild.Source f steps Q ops η s
  owned : ∀j<steps,∀o : NativeSharedBuildStep.Op,ops[(run Q η s j).pc]?=some o →
    ∀r,o.indirect=some r → ((run Q η s j).mem r).toNat∈A

def resident {w : ℕ} (f : ℕ) (A : Set ℕ) (u : State w) (s : Config w) :=
  (u.mem f).toNat=s.pc ∧ ∀i,visible f i → live A i → s.mem i=image f u i

noncomputable def withAmbient {w : ℕ} (A : Set ℕ) (s : Config w) (u : State w) : Config w := by
  classical
  exact {s with mem:=fun i=>if live A i then s.mem i else u.mem i}

def Frame : Prop :=
  ∀ (w f steps : ℕ) (A : Set ℕ) (Q : Program) (ops : List NativeSharedBuildStep.Op)
    (η ω : ℕ → BitVec w) (s c : Config w),Reads f steps A Q ops η s → same A s c →
    ∀j ≤ steps,let v:=run Q η s j; let d:=run Q ω c j
      same A v d ∧ noChange A c d ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos

def Rebase : Prop :=
  ∀ (w f steps progress : ℕ) (A : Set ℕ) (Q : Program) (ops : List NativeSharedBuildStep.Op) (η : ℕ → BitVec w)
    (s : Config w) (u : State w),Reads f steps A Q ops η s → progress ≤ steps →
    resident f A u (run Q η s progress) →
    let c:=withAmbient A s u
    Reads f steps A Q ops η c ∧ Represents f u (run Q η c progress)
end DynApproxIdx.Main.NativeIsolatedStaticSource


