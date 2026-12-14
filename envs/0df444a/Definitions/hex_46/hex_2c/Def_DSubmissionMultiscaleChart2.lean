-- Prove2me | Definitions.hex_46.hex_2c.Def_DSubmissionMultiscaleChart2
-- name    : DSubmissionMultiscaleChart2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:54:06.629063+00:00
-- url     : https://prove2.me/theorems/462c3b3c-08ef-5863-9d65-7bc4e286356e
-- title:
--   D module Submission.Multiscale.Chart
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_3a.hex_fa.Def_DSubmissionMultiscaleAmbient2

set_option autoImplicit false

/-! # The free chart of a rectangle

Fix a set `I` of common symbols and a pivot `t ∈ I`. The source coordinates
of an ambient vector `α` add `α_t` to every other coordinate of `I`; the
destination coordinates replace the pivot coordinate of `β` by the sum of
`β` over `I`. These are coordinates in a basis and its dual basis:
`1_I` sits at the pivot of the source basis, every other vector is a unit
or a pivot-shifted unit. Hence

`α · β = src α · dst β`

for the standard dot product. With `H` = blue symbols outside `I` plus the
pivot, the source transforms the `H` coordinates and the destination the
others (red symbols outside `I` and the rest of `I`). -/

namespace Multiscale.Chart
open OAI.PowerSaving.Binary Finset

variable {Sym : Type} [Fintype Sym] [DecidableEq Sym]

/-- Source coordinates. -/
def src (I : Finset Sym) (t : Sym) (α : Space Sym) : Space Sym :=
  fun s => if s ∈ I ∧ s ≠ t then α s + α t else α s

/-- Destination coordinates. -/
def dst (I : Finset Sym) (t : Sym) (β : Space Sym) : Space Sym :=
  fun s => if s = t then ∑ u ∈ I, β u else β s

theorem src_add (I : Finset Sym) (t : Sym) (α α' : Space Sym) :
    src I t (α + α') = src I t α + src I t α' := by
  funext s; unfold src; by_cases h : s ∈ I ∧ s ≠ t
  · simp only [Pi.add_apply, if_pos h]; abel
  · simp only [Pi.add_apply, if_neg h]

theorem dst_add (I : Finset Sym) (t : Sym) (β β' : Space Sym) :
    dst I t (β + β') = dst I t β + dst I t β' := by
  funext s; unfold dst; by_cases h : s = t <;> simp [h, sum_add_distrib]

/-- The basis identity behind the free factorization. -/
theorem dot_chart (I : Finset Sym) (t : Sym) (ht : t ∈ I) (α β : Space Sym) :
    dot (src I t α) (dst I t β) = dot α β := by
  unfold dot src dst
  have hsplit (g : Sym → F) : ∑ s, g s = g t + ∑ s ∈ univ.erase t, g s := by
    rw [add_sum_erase _ _ (mem_univ t)]
  rw [hsplit, hsplit (fun s => α s * β s)]
  simp only [ne_eq, not_true_eq_false, and_false, if_false, if_true]
  have hrest : ∀ s ∈ univ.erase t,
      ((if s ∈ I ∧ ¬s = t then α s + α t else α s) * if s = t then ∑ u ∈ I, β u else β s) =
        α s * β s + if s ∈ I then α t * β s else 0 := by
    intro s hs
    have hst : s ≠ t := ne_of_mem_erase hs
    by_cases hI : s ∈ I <;> simp [hI, hst, add_mul]
  rw [sum_congr rfl hrest, sum_add_distrib]
  have hI : ∑ s ∈ univ.erase t, (if s ∈ I then α t * β s else 0) =
      α t * ∑ u ∈ I.erase t, β u := by
    rw [← sum_filter, mul_sum]
    apply sum_congr _ (fun _ _ => rfl)
    ext s; simp [and_comm]
  rw [hI, ← add_sum_erase I β ht, mul_add]
  have hc := cancel (α t * ∑ u ∈ I.erase t, β u)
  calc α t * β t + α t * ∑ u ∈ I.erase t, β u +
        (∑ s ∈ univ.erase t, α s * β s + α t * ∑ u ∈ I.erase t, β u)
      = α t * β t + ∑ s ∈ univ.erase t, α s * β s +
        (α t * ∑ u ∈ I.erase t, β u + α t * ∑ u ∈ I.erase t, β u) := by ring
    _ = _ := by rw [hc, add_zero]

/-- Outside `I` both charts are the identity. -/
theorem src_out (I : Finset Sym) (t : Sym) (α : Space Sym) {s : Sym} (hs : s ∉ I) :
    src I t α s = α s := by simp [src, hs]

theorem dst_out (I : Finset Sym) (t : Sym) (ht : t ∈ I) (β : Space Sym) {s : Sym} (hs : s ∉ I) :
    dst I t β s = β s := by
  have : s ≠ t := fun h => hs (h ▸ ht)
  simp [dst, this]

/-- Moving the source along `1_I` changes only its pivot coordinate. -/
theorem src_indicator (I : Finset Sym) (t : Sym) (ht : t ∈ I) (α : Space Sym) (c : F) :
    src I t (α + c • fun s => if s ∈ I then 1 else 0) = src I t α + c • Pi.single t 1 := by
  funext s
  unfold src
  by_cases hs : s = t
  · subst hs; simp [ht]
  · by_cases hI : s ∈ I
    · simp only [hI, hs, ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, if_true,
        if_false, ne_eq, not_false_eq_true, and_self, mul_one, mul_zero, add_zero]
      have : c + c = 0 := cancel c
      calc α s + c + (α t + c) = α s + α t + (c + c) := by abel
        _ = _ := by rw [this, add_zero]
    · simp [hI, hs, Pi.single_apply]

/-- Moving the destination along a pivot-shifted unit of `I` changes only
that coordinate: these directions span `{x ∈ E_I : x · 1_I = 0}`. -/
theorem dst_shifted (I : Finset Sym) (t : Sym) (u : Sym) (hu : u ∈ I) (hut : u ≠ t)
    (ht : t ∈ I) (β : Space Sym) (c : F) :
    dst I t (β + c • (Pi.single u 1 + Pi.single t 1)) = dst I t β + c • Pi.single u 1 := by
  funext s
  unfold dst
  by_cases hs : s = t
  · subst hs
    simp only [if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      Pi.single_apply]
    rw [sum_ite_eq' I u, sum_ite_eq' I s, if_pos hu, if_pos ht, cancel]
    simp
    intro h; exact absurd h.symm hut
  · simp [hs, Pi.single_apply]

end Multiscale.Chart


