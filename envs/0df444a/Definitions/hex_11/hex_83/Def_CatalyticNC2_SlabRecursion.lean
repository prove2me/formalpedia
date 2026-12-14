-- Prove2me | Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
-- name    : CatalyticNC2_SlabRecursion
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T08:37:56.207994+00:00
-- url     : https://prove2.me/theorems/1183174f-f714-51b5-a9e2-eca927bb8ca6
-- title:
--   The recursive slab translators, abstractly
-- statement:
--   This file gives an abstract model of the recursion across slabs: the translator of each slab runs the call schedule, and each of its source calls is a run of the translator of the slab below.
--
--   The **memory** holds, for every slab $\ell\ge 1$, a buffer $R_\ell$ and interior banks $Y_\ell^{(j)}$, all in one vector space $U$, and a counter of direct input scans. For a top level $d$, the output bank of slab $\ell$ is the buffer $R_{\ell+1}$ of the slab above.
--
--   The **translator of slab $0$** adds a fixed vector $h_0$ into $R_1$ and counts one scan.
--
--   The **translator of slab $\ell+1$** performs the full schedule for top level $d$ (the level-$d$ pass followed by the level-$(d-1)$ pass). Its step at level $j$ reads the bank $Y$ below level $j$, adds $A_{\ell+1,j}(Y,0)+A_{\ell+1,j}(Y,R_{\ell+1})$ into its bank $j$, runs the translator of slab $\ell$, and adds $A_{\ell+1,j}(Y,R_{\ell+1})$ into bank $j$ again, with the new content of $R_{\ell+1}$.
--
--   The **slab vectors** are $h_0$ and $h_{\ell+1}=T_{\ell+1,d}(h_\ell)$, where $T_{\ell,j}$ are the true values of slab $\ell$ at level $j$.
--
--   **Formalization Note** Buffers and banks share one type so that the output bank of a slab can be the buffer of the next. The operators $A_{\ell,j}$ and $T_{\ell,j}$ are arbitrary functions here; the hypotheses that make the recursion work are stated in the theorem that uses this file.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 9, proof of Theorem 1, paragraph "Recursive slab oracles and accounting"

import Mathlib
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule

namespace CatalyticNC2

/-- The memory of the whole simulation. For every slab `ℓ ≥ 1`, `buf ℓ` is the
writable buffer that the translator of slab `ℓ - 1` adds its values into and that
the translator of slab `ℓ` uses as its shared buffer `R`; `bank ℓ j` is the
interior bank of slab `ℓ` at level `j`. `calls` counts the direct input scans
made so far. -/
structure SlabMem (U : Type*) where
  buf : ℕ → U
  bank : ℕ → ℕ → U
  calls : ℕ

variable {U : Type*} [AddCommGroup U]

/-- The content of bank `j` of slab `ℓ` for top level `d`: an interior bank for
`j ≠ d`, and for `j = d` the output bank, which is the buffer of slab `ℓ + 1`. -/
def SlabMem.readBank (d ℓ j : ℕ) (m : SlabMem U) : U :=
  if j = d then m.buf (ℓ + 1) else m.bank ℓ j

/-- Add `u` into bank `j` of slab `ℓ` (for `j = d`: into the buffer of slab `ℓ + 1`). -/
def SlabMem.addBank (d ℓ j : ℕ) (u : U) (m : SlabMem U) : SlabMem U :=
  if j = d then { m with buf := Function.update m.buf (ℓ + 1) (m.buf (ℓ + 1) + u) }
  else { m with
    bank := Function.update m.bank ℓ (Function.update (m.bank ℓ) j (m.bank ℓ j + u)) }

/-- The recursive slab translators. The translator of slab `0` is a direct scan:
it adds the vector `h0` into `buf 1` (and is counted). The translator of slab
`ℓ + 1` runs the full schedule for top level `d`; its step at level `j` reads the
bank `Y` below, adds `A (ℓ+1) j Y 0 + A (ℓ+1) j Y R` into bank `j` (with `R` the
current `buf (ℓ+1)`), calls the translator of slab `ℓ`, and adds `A (ℓ+1) j Y R`
into bank `j` again, with the new `R`. -/
def translate (d : ℕ) (A : ℕ → ℕ → U → U → U) (h0 : U) : ℕ → SlabMem U → SlabMem U
  | 0, m =>
    { m with buf := Function.update m.buf 1 (m.buf 1 + h0), calls := m.calls + 1 }
  | ℓ + 1, m =>
    (fullSchedule d).foldl (fun m j =>
      let Y := m.readBank d (ℓ + 1) (j - 1)
      let m₁ := m.addBank d (ℓ + 1) j
        (A (ℓ + 1) j Y 0 + A (ℓ + 1) j Y (m.buf (ℓ + 1)))
      let m₂ := translate d A h0 ℓ m₁
      m₂.addBank d (ℓ + 1) j (A (ℓ + 1) j Y (m₂.buf (ℓ + 1)))) m

/-- The vector of slab `ℓ`: `h0` for slab `0`, and for slab `ℓ + 1` the top-level
true value `T (ℓ+1) d` of the vector of slab `ℓ`. -/
def slabVector (d : ℕ) (T : ℕ → ℕ → U → U) (h0 : U) : ℕ → U
  | 0 => h0
  | ℓ + 1 => T (ℓ + 1) d (slabVector d T h0 ℓ)

end CatalyticNC2


