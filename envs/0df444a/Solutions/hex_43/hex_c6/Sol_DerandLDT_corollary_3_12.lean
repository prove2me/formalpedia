-- Prove2me | solution 1 for DerandLDT.corollary_3_12
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T10:00:10.297141+00:00
-- url     : https://prove2.me/submissions/26d4067b-59af-4628-82be-5b602ca295a8

import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.FieldTheory.Perfect
import Definitions.hex_a0.hex_a4.Def_DerandLDT_disc


set_option autoImplicit false

universe u
namespace DerandLDT

open Polynomial

/-- **Corollary 3.12** (squarefree iff nonzero discriminant). Harsha, Kopparty, Kumar, Saptharishi, Sudan, *On derandomizing the line-point
low-degree test*, STOC 2027 submission manuscript (sha256 d57e7d6f…80df), Corollary 3.12, p.13:
*Let `F` be a finite field or a field of characteristic zero and `f ∈ F[X]` a polynomial of
degree at least two. Then `f` is squarefree iff `Disc(f)` is nonzero.*

**Formalization Note.** `Disc(f) = Res(f, f⁽¹⁾)` is `DerandLDT.disc` (Definition 3.10), the
resultant with Mathlib's default Sylvester sizes, which are the paper's when `deg f⁽¹⁾ ≥ 1`. -/
theorem _root_.solution (F : Type u) [Field F] (hF : Finite F ∨ CharZero F) (f : F[X])
    (hf : 2 ≤ f.natDegree) : Squarefree f ↔ disc f ≠ 0 := by
  have hf0 : f ≠ 0 := by
    intro h
    simp [h] at hf
  have hs : disc f ≠ 0 ↔ f.Separable := by
    rw [disc, hasseDeriv_one', separable_def]
    change (¬ resultant f (derivative f) = 0) ↔ IsCoprime f (derivative f)
    rw [resultant_eq_zero_iff]
    simp [hf0]
  have hp : PerfectField F := by
    rcases hF with hFin | hChar
    · letI : Finite F := hFin
      infer_instance
    · letI : CharZero F := hChar
      infer_instance
  letI : PerfectField F := hp
  exact (PerfectField.separable_iff_squarefree).symm.trans hs.symm


end DerandLDT

