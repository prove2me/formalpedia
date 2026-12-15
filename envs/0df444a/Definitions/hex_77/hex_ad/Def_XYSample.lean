-- Prove2me | Definitions.hex_77.hex_ad.Def_XYSample
-- name    : XYSample
-- status  : Definition
-- author  : @orz
-- created : 2026-12-15T19:38:56.237998+00:00
-- url     : https://prove2.me/theorems/77ad2c9e-7424-5277-90fd-eca6f004243b
-- title:
--   Matching survival in a fixed-size sample
-- statement:
--   Vertex labels encode independent sampling. Conditioning on the zero-label count fixes the sample size.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

namespace XYSort
variable {V : Type} {d : ℕ} [NeZero d]

def IsMatching (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, e.1 ≠ e.2) ∧
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def retained (M : Finset (V × V)) (x : V → Fin d) :=
  (M.filter (fun e => x e.1 = 0 ∧ x e.2 = 0)).card

def sampleSize [Fintype V] (x : V → Fin d) :=
  (Finset.univ.filter (fun v => x v = 0)).card

noncomputable def failures [Fintype V] (d : ℕ) [NeZero d] (s k : ℕ)
    (F : Finset (Finset (V × V))) := by
  classical
  exact Finset.univ.filter (fun x : V → Fin d =>
    sampleSize x = s ∧ ∃ M ∈ F, retained M x < k)
end XYSort


