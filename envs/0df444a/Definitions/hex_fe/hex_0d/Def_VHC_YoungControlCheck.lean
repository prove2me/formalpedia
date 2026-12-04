-- Prove2me | Definitions.hex_fe.hex_0d.Def_VHC_YoungControlCheck
-- name    : VHC_YoungControlCheck
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-03T16:59:13.718154+00:00
-- url     : https://prove2.me/theorems/fe0ddc2b-2a73-5783-8228-0049241b8540
-- title:
--   Two-certificate checking relation for Young voter control
-- statement:
--   The existential certificate encodes a legal voter-control action and a subelectorate on which the preferred candidate weakly wins. A universal challenger encodes any rival subelectorate. The same relation handles adding voters to a fixed profile and retaining voters from a deletable profile.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems (AAAI 2019), https://arxiv.org/abs/1811.05438, Theorems 9 and 10. Supporting formalization of the Young upper bounds.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

namespace VHC.YoungControl

abbrev Profile := List (List ℕ)

/-- Data shared by adding and deleting voters. A legal action appends a
subsequence of the pool to the fixed electorate. -/
structure Setting where
  candidates : Finset ℕ
  fixed : Profile
  pool : Profile
  preferred : ℕ
  valid : Prop
  budget : ℕ → Prop

def add (x : List ℕ × Profile × Profile × ℕ × ℕ) : Setting :=
  let (C,V,U,k,p) := x
  ⟨C.toFinset, V, U, p, p ∈ C ∧ CompleteVotes C.toFinset (V ++ U), fun n => n ≤ k⟩

def del (x : List ℕ × Profile × ℕ × ℕ) : Setting :=
  let (C,V,k,p) := x
  ⟨C.toFinset, [], V, p, p ∈ C ∧ CompleteVotes C.toFinset V, fun n => V.length ≤ n + k⟩

/-- A successful control action at the level of structured instances. -/
def wins (s : Setting) : Prop :=
  s.valid ∧ ∃ A : Profile, A.Sublist s.pool ∧ s.budget A.length ∧
    YoungWinner s.candidates (s.fixed ++ A) s.preferred

/-- The existential word codes the selected pool voters and a Young witness.
A challenging word codes a rival subelectorate. Malformed challenges impose
no condition; the finite set of candidates is scanned by the verifier. -/
def check {α : Type} [Code α] (setting : α → Setting)
    (w y z : List Sym) : Prop :=
  ∃ (x : α) (A W : Profile),
    w = Code.code x ∧ y = Code.code (A,W) ∧
    let s := setting x
    s.valid ∧ A.Sublist s.pool ∧ s.budget A.length ∧ W.Sublist (s.fixed ++ A) ∧
      WeakCondorcet s.candidates W s.preferred ∧
      ∀ Z : Profile, z = Code.code Z → Z.Sublist (s.fixed ++ A) →
        ∀ d ∈ s.candidates, WeakCondorcet s.candidates Z d → Z.length ≤ W.length

end VHC.YoungControl


