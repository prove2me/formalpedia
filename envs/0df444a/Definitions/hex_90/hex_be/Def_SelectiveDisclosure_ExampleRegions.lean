-- Prove2me | Definitions.hex_90.hex_be.Def_SelectiveDisclosure_ExampleRegions
-- name    : SelectiveDisclosure_ExampleRegions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:38:29.22734+00:00
-- url     : https://prove2.me/theorems/90be4b94-785a-534e-90c0-cabbbbbe6de7
-- title:
--   Best-reply regions of the three worked examples and the disclosure rule "only the first realized outcome s"
-- statement:
--   The receiver's best-reply regions (probability of $\theta_1$): Section 3.2 example, actions $0,2,3,7/2$ on $[0,1/4]$, $[1/4,1/2]$, $[1/2,3/4]$, $[3/4,1]$; Section 4 and Appendix F examples, actions $0,2,3$ on $[0,1/3]$, $[1/3,2/3]$, $[2/3,1]$. `firstIdxOf s hs` is $\{i\}$ for the smallest index $i\ge1$ of an additional pair of $h_s$ with outcome $s$, and $\emptyset$ if there is none.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Example, p. 12 (PDF 13); Example, p. 15 (PDF 16); Appendix F, pp. 28-29 (PDF 29-30)

import Mathlib
import Definitions.hex_40.hex_74.Def_SelectiveDisclosure_SenderStrategy

namespace SelectiveDisclosure

/-- The receiver's best-reply regions in the example of Section 3.2 (arXiv:2601.05914v1, p. 12,
PDF 13), as intervals of the probability of `θ₁`, for the actions `0, 2, 3, 7/2` (indexed
`0, 1, 2, 3` in `Fin 4`): `[0, 1/4]`, `[1/4, 1/2]`, `[1/2, 3/4]`, `[3/4, 1]`. -/
def region32 : Fin 4 → Set ℝ :=
  ![Set.Icc 0 (1 / 4), Set.Icc (1 / 4) (1 / 2), Set.Icc (1 / 2) (3 / 4), Set.Icc (3 / 4) 1]

/-- The receiver's best-reply regions in the examples of Section 4 (p. 15, PDF 16) and Appendix F
(p. 29, PDF 30), for the actions `0, 2, 3` (indexed `0, 1, 2` in `Fin 3`): `[0, 1/3]`,
`[1/3, 2/3]`, `[2/3, 1]`. -/
def region3 : Fin 3 → Set ℝ := ![Set.Icc 0 (1 / 3), Set.Icc (1 / 3) (2 / 3), Set.Icc (2 / 3) 1]

/-- The disclosure set "only the first realized additional outcome equal to `s`": `{i}` for the
smallest index `i ≥ 1` of an additional pair of `hs` with outcome `s`, and `∅` if there is none. -/
def firstIdxOf {Θ : Type*} (s : ℕ) (hs : Hist Θ) : Finset ℕ :=
  if hs.tail.any (fun x => x.2 = s) then {hs.tail.findIdx (fun x => x.2 = s) + 1} else ∅

end SelectiveDisclosure


