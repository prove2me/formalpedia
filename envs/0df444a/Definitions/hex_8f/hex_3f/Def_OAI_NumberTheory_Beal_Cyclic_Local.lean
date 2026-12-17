-- Prove2me | Definitions.hex_8f.hex_3f.Def_OAI_NumberTheory_Beal_Cyclic_Local
-- name    : OAI_NumberTheory_Beal_Cyclic_Local
-- status  : Definition
-- author  : @Tariolle
-- created : 2026-12-17T00:54:01.910194+00:00
-- url     : https://prove2.me/theorems/8f3f572e-250e-5ed7-aeaa-a0b3d5848b5c
-- title:
--   The cyclic local predicate (inactive, active and light places)
-- statement:
--   For a shape $s$, a prime $p$, a parameter $q$, a $p$-adic algebraic number $x$ and a real **gain**, the predicate $\operatorname{Local}_s(p,q,x,\text{gain})$ lists the local estimates available in the cyclic height inequality. With $\operatorname{wild}_s(p)=1$ if $p=n_s$ and $0$ otherwise, $\operatorname{vd}_s$ the determinant valuation, $\operatorname{vf}_s$ the content of a flag row and $\operatorname{depth}_s(p,\text{short},m)=m-\operatorname{wild}+\operatorname{vd}-2\operatorname{vf}$, it holds in one of three ways:
--
--   1. **inactive**: $x$ has an exact jet bound $(m, m-D)$ with $D\ge0$ and $\text{gain}\le\min\bigl(-\operatorname{vd},\ \operatorname{vd}-\operatorname{wild}-D+|m|/n_s\bigr)$;
--   2. **active**: for a sign $\varepsilon=\pm1$ (short or long flag), $x-\varepsilon$ has a jet bound $(m,m-1)$ with $\operatorname{vd}<m-\operatorname{wild}$, and for jet parameters $0\le d\le c$ bounded by the depth, $\text{gain}\le2\operatorname{vf}+\operatorname{score}(q,\text{weight},c,d)$, where
--   $$\operatorname{score}(q,\sigma,c,d)=\frac{2\bigl(e^{-\sigma/2}\sqrt q\,\sqrt{d(2c-d)}-c\bigr)}{q-1};$$
--   3. **light**: as in the active case but with $\text{gain}\le2\operatorname{vf}+\min(0,\operatorname{depth}-1)$.
--
--   It is the local predicate $\mathcal L$ fed into the global cyclic height inequality.
-- source:
--   https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Local.lean

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Definitions.hex_f2.hex_8a.Def_OAI_NumberTheory_Beal_Jets

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real

/-- Value of discriminating integer n. -/
def wild (s : Shape) (p : ℕ) : ℝ := if p = s.n then 1 else 0

/-- Value of determinant. -/
def vd (s : Shape) (p : ℕ) : ℝ :=
  match s with
  | .square => s.wild p
  | .hex => s.wild p / 2

/-- Value of content of a flag row (cyclic matrix at flag root). -/
def vf (s : Shape) (p : ℕ) (short : Bool) : ℝ :=
  if short then s.vd p else if s = .square then s.vd p / 2 else 0

/-- Depth in flag coordinates. -/
def depth (s : Shape) (p : ℕ) (short : Bool) (m : ℝ) : ℝ :=
  m - s.wild p + s.vd p - 2 * s.vf p short

/-- Active sign: short flags near +1. -/
def ε {R : Type*} [One R] [Neg R] (short : Bool) : R :=
  if short then 1 else -1

/-- Weight estimate per unit in jet parameters c,d. -/
def score (q σ c d : ℝ) : ℝ :=
  2 * (exp (-σ / 2) * sqrt q * sqrt (d * (2*c - d)) - c) / (q - 1)

/-- Local estimates available in cyclic height inequality. -/
inductive Local (s : Shape) (p : Nat.Primes) (q : ℝ) (x : PadicAlgCl p.val) (gain : ℝ) : Prop where
  | inactive {m D : ℝ} (h : JExact x m (m - D)) (hD : 0 ≤ D)
      (hg : gain ≤ min (-s.vd p.val)
        (s.vd p.val - s.wild p.val - D + |m|/s.n))
  | active (short : Bool) {m : ℝ} (c d : ℝ)
      (h : JBound (x - ε short) m (m - 1))
      (hm : s.vd p.val < m - s.wild p.val)
      (hc : c ≤ s.depth p.val short m)
      (hd : d ≤ s.depth p.val short m - 1)
      (hd0 : 0 ≤ d)
      (hdc : d ≤ c)
      (hg : gain ≤ 2 * s.vf p.val short + score q (s.weightLog short) c d)
  | light (short : Bool) {m : ℝ}
      (h : JBound (x - ε short) m (m - 1))
      (hm : s.vd p.val < m - s.wild p.val)
      (hg : gain ≤ 2 * s.vf p.val short + min 0 (s.depth p.val short m - 1))

theorem Local.mono {s : Shape} {p : Nat.Primes} {q : ℝ} {x : PadicAlgCl p.val} {g g' : ℝ}
    (h : Local s p q x g) (hle : g' ≤ g) : Local s p q x g' := by
  cases h with
  | inactive h hd hg => exact .inactive h hd (hle.trans hg)
  | active b c d h hm hc hd hd₀ hdc hg =>
      exact .active b c d h hm hc hd hd₀ hdc (hle.trans hg)
  | light b h hm hg => exact .light b h hm (hle.trans hg)

end OAI.NumberTheory.Beal.Cyclic.Shape


