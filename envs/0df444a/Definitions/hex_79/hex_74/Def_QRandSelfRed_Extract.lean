-- Prove2me | Definitions.hex_79.hex_74.Def_QRandSelfRed_Extract
-- name    : QRandSelfRed_Extract
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:23.009723+00:00
-- url     : https://prove2.me/theorems/7974bb8c-691d-5766-9847-15433fab9420
-- title:
--   One run of the recursive procedure Extract, driven by child lists and test answers (Section 4.3)
-- statement:
--   The procedure Extract (p. 27). `extractRun M lst test f v` is one run of Extract$(v,G)$ with recursion fuel $f$: if $\mathrm{wt}(v)\le1$ it appends $(v,Mv)$; otherwise it splits $v=v_0+v_1$ (halves of the support), takes the selected values $y_i=\mathrm{Select}(v_i,\mathrm{lst}(v_i))$ of the child lists, recurses on $v_0$ if `test v₀` answers No (`false`), else on $v_1$ if `test v₁` answers No, else appends $(v,y_0+y_1)$. It returns the appended pair, the number of recursive levels (calls of Extract) and the list of generated child vectors. The list $G$ is fixed during a run; each child vector occurs at most once, so a run is determined by the functions `lst` (the freshly generated child list for each child vector) and `test` (the answer of the restricted equality test).
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Section 4.3, p. 27

import Definitions.hex_ef.hex_5c.Def_QRandSelfRed_Warmup

/-!
# One run of `Extract` (Section 4.3)

arXiv:2609.39823v1, the recursive procedure `Extract` (p. 27) and Lemma 4.8 (p. 27).

`Extract(v, G)`: if `wt(v) ≤ 1`, compute `Mv` from `M` and append `(v, Mv)`. Otherwise split
`v = v_0 + v_1` (halves of the support, `splitLo`/`splitHi`), take the selected values
`y_i = Select(v_i, ℒ_i)` of the freshly generated child lists `ℒ_i`, and run the two
restricted equality tests "`y_i = Mv_i`?": recurse on `v_0` if the first test answers No,
else on `v_1` if the second answers No, else append `(v, y_0 + y_1)`.

`extractRun M lst test f v` is the run driven by given child lists `lst u` (the list generated
for the child vector `u`) and given test answers `test u` (`true` = Yes/accept, `false` =
No/reject). Each child vector occurs at most once along a run (the weight strictly decreases),
so the run is determined by these two functions. It returns the appended pair, the number of
recursive levels (calls of `Extract`, the initial one included), and the child vectors
generated along the run. The list `G` does not change during the run; `f` is recursion fuel
(`n` suffices).
-/

namespace QRandSelfRed

open Matrix

variable {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] {n : ℕ}

/-- A run of `Extract`: (appended pair, number of levels, generated child vectors). -/
def extractRun (M : Matrix (Fin n) (Fin n) 𝔽) (lst : (Fin n → 𝔽) → List (Fin n → 𝔽))
    (test : (Fin n → 𝔽) → Bool) :
    ℕ → (Fin n → 𝔽) → ((Fin n → 𝔽) × (Fin n → 𝔽)) × ℕ × List (Fin n → 𝔽)
  | 0, v => ((v, M *ᵥ v), 1, [])
  | f + 1, v =>
      if wt v ≤ 1 then ((v, M *ᵥ v), 1, [])
      else
        let v0 := splitLo v
        let v1 := splitHi v
        if test v0 = false then
          let r := extractRun M lst test f v0
          (r.1, r.2.1 + 1, [v0, v1] ++ r.2.2)
        else if test v1 = false then
          let r := extractRun M lst test f v1
          (r.1, r.2.1 + 1, [v0, v1] ++ r.2.2)
        else
          ((v, select M v0 (lst v0) + select M v1 (lst v1)), 1, [v0, v1])

end QRandSelfRed


