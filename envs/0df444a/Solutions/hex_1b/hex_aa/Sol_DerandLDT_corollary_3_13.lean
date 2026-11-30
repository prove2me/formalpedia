-- Prove2me | solution 1 for DerandLDT.corollary_3_13
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T10:00:11.995877+00:00
-- url     : https://prove2.me/submissions/c06bce97-dad0-4567-9a3a-8f32e6a08bd3

import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.FieldTheory.Perfect
import Definitions.hex_a0.hex_a4.Def_DerandLDT_disc


set_option autoImplicit false

universe u
namespace DerandLDT

open Polynomial

/-- **Corollary 3.13** (discriminant over an arbitrary field), corrected. Harsha, Kopparty, Kumar, Saptharishi, Sudan, *On derandomizing the line-point
low-degree test*, STOC 2027 submission manuscript (sha256 d57e7d6f…80df),
Corollary 3.13, p.13: *Let `F` be any field and `f ∈ F[X]` of degree at least two such that the
Hasse derivative `∂(f)` is nonzero and has degree at least one. Then `f` is squarefree iff
`Disc(f)` is nonzero.*

**Formalization Note.** The printed direction "squarefree ⟹ `Disc(f) ≠ 0`" is false over
imperfect fields: over `F = F_p(T)`, `f = Z(Z^p − T)` has degree `p + 1 ≥ 2`, `∂f = Z^p − T` is
nonzero of degree `p ≥ 1`, and `f` is squarefree (`Z` and `Z^p − T` are distinct irreducibles),
yet `gcd(f, ∂f) = Z^p − T`, so `Disc(f) = 0`. The corrected statement keeps the true direction
`Disc(f) ≠ 0 ⟹ f squarefree` and states the exact characterization `Disc(f) ≠ 0 ⟺ f separable`
(`gcd(f, ∂f) = 1`). `Disc` is `DerandLDT.disc` (Definition 3.10). -/
theorem _root_.solution (F : Type u) [Field F] (f : F[X]) (hf : 2 ≤ f.natDegree)
    (hd : hasseDeriv 1 f ≠ 0) (hd1 : 1 ≤ (hasseDeriv 1 f).natDegree) :
    (disc f ≠ 0 ↔ f.Separable) ∧ (disc f ≠ 0 → Squarefree f) := by
  have hf0 : f ≠ 0 := by
    intro h
    simp [h] at hf
  have hs : disc f ≠ 0 ↔ f.Separable := by
    rw [disc, hasseDeriv_one', separable_def]
    change (¬ resultant f (derivative f) = 0) ↔ IsCoprime f (derivative f)
    rw [resultant_eq_zero_iff]
    simp [hf0]
  exact ⟨hs, fun hn => (hs.mp hn).squarefree⟩


end DerandLDT

