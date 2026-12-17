-- Prove2me | Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
-- name    : Young_Hybrid_Prop53Shift
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:26:02.476404+00:00
-- url     : https://prove2.me/theorems/7ed8a5d1-626a-5ddd-9610-4870f0bc331d
-- title:
--   Young hybrid large sieve: Prop53Shift definitions
-- statement:
--   Definitions for module `Prop53Shift` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.mainF`: The main-term weight $w̃(1) (Q/rc) P(1) \nu _c(1) \delta _{kg}^{(c)}(1)$.
--   - `Young.Hybrid.shiftF`: The shift weight $(1/2\pi ) \int  w̃(\varepsilon +iy) (Q/rc)^{\varepsilon +iy} Z_{c,kg}(\varepsilon +iy) dy$.
--   - `Young.Hybrid.smallCond`: The conditions of a term of the shifted $S_{\le Y}$.
--   - `Young.Hybrid.smallPart`: $S_{\le Y}$ with the moduli sum replaced by $(c/\varphi (c)) F(r, c, g)$.
--   - `Young.Hybrid.phiLine`: $\Phi (y) = w̃(\varepsilon +iy) \zeta (\varepsilon +iy) P(\varepsilon +iy)$.
--   - `Young.Hybrid.lineB`: The bounded factor $(Q/rc)^s \nu _c(s) \delta _{kg}^{(c)}(s)$ on the line $s = \varepsilon  + iy$.
--   - `Young.Hybrid.shiftH`: The $y$-integrand $H(y)$ of the shifted integral, without $\Phi $.
--   - `Young.Hybrid.kappa`: The $c$-weight $\kappa _r(c) = 1[cr \le  Y, (c, k) = 1] (c/\varphi (c)) (Q/rc)^s \nu _c(s)$.
--   - `Young.Hybrid.sepForm`: The separated bilinear form for $(r, S)$ and the character $x$.
--   - `Young.Hybrid.sepTerm`: The term of the separated $H(y)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Prop53Shift.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# `S_{≤Y}` = residue term + shifted integral (blueprint, Prop. 5.3)

* `smoothSumSmall_split`: `S_{≤Y} = smallPart (main) + smallPart (shift)`, where `smallPart F`
  is the regrouped sum with `F r c g` in place of the evaluated moduli sum. The main term is
  the residue `w̃(1) (Q/rc) P(1) ν_c(1) δ_{kg}^{(c)}(1)`; the shift term is
  `(1/2π) ∫ w̃(ε+iy) (Q/rc)^{ε+iy} Z_{c,kg}(ε+iy) dy`.
* `integrable_phiLine`: `Φ(y) = w̃(ε+iy) ζ(ε+iy) P(ε+iy)` is integrable on `ℝ` for `0 < ε < 1`.
* `smallShift_eq`: the shift term is `(1/2π) ∫ Φ(y) H(y) dy`, where `H(y)` is a finite sum in
  which every factor other than `Φ` is bounded on the line.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

open Complex in
/-- The main-term weight `w̃(1) (Q/rc) P(1) ν_c(1) δ_{kg}^{(c)}(1)`. -/
noncomputable def mainF (w : YWeight) (Q : ℝ) (k r c g : ℕ) : ℂ :=
  mellinW w 1 * ((Q / (r * c) : ℝ) : ℂ) * (eProd 1 * nuFac c 1 * deltaFac c (k * g) 1)

open Complex in
/-- The shift weight `(1/2π) ∫ w̃(ε+iy) (Q/rc)^{ε+iy} Z_{c,kg}(ε+iy) dy`. -/
noncomputable def shiftF (w : YWeight) (Q ε : ℝ) (k r c g : ℕ) : ℂ :=
  1 / (2 * Real.pi) * ∫ y : ℝ, mellinW w (ε + y * I) * ((Q / (r * c) : ℝ) : ℂ) ^ (ε + y * I) *
    zCont c (k * g) (ε + y * I)

/-- The conditions of a term of the shifted `S_{≤Y}`. -/
def smallCond (Y : ℝ) (k r : ℕ) (x : Σ j : ℕ, DirichletCharacter ℂ j) (u v : ℕ × ℕ) : Prop :=
  ((x.1 * r : ℕ) : ℝ) ≤ Y ∧ orthCond (r * k) u v ∧
    Nat.Coprime x.1 (k * (u.1 * u.2 * v.1 * v.2)) ∧ ∀ p, p.Prime → p ∣ r → p ∣ k

open scoped Classical in
/-- `S_{≤Y}` with the moduli sum replaced by `(c/φ(c)) F(r, c, g)`. -/
noncomputable def smallPart (w : YWeight) (Q T N Y : ℝ) (k : ℕ) (α : ℕ × ℕ → ℂ)
    (F : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ r ∈ moduliW Q, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
    (if smallCond Y k r x u v then
      ((r * k : ℕ) : ℂ) * charPart α x u v *
        ((x.1 : ℂ) / (x.1.totient : ℂ) * F r x.1 (u.1 * u.2 * v.1 * v.2))
    else 0) * wHat w T (logRatio u v)





open Complex in
/-- `Φ(y) = w̃(ε+iy) ζ(ε+iy) P(ε+iy)`. -/
noncomputable def phiLine (w : YWeight) (ε y : ℝ) : ℂ :=
  mellinW w (ε + y * I) * riemannZeta (ε + y * I) * eProd (ε + y * I)









open Complex in
/-- The bounded factor `(Q/rc)^s ν_c(s) δ_{kg}^{(c)}(s)` on the line `s = ε + iy`. -/
noncomputable def lineB (Q ε : ℝ) (k r c g : ℕ) (y : ℝ) : ℂ :=
  ((Q / (r * c) : ℝ) : ℂ) ^ ((ε : ℂ) + y * I) * nuFac c (ε + y * I) * deltaFac c (k * g) (ε + y * I)





open scoped Classical in
open Complex in
/-- The `y`-integrand `H(y)` of the shifted integral, without `Φ`. -/
noncomputable def shiftH (w : YWeight) (Q T N Y ε : ℝ) (k : ℕ) (α : ℕ × ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ r ∈ moduliW Q, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
    (if smallCond Y k r x u v then
      ((r * k : ℕ) : ℂ) * charPart α x u v *
        ((x.1 : ℂ) / (x.1.totient : ℂ) * lineB Q ε k r x.1 (u.1 * u.2 * v.1 * v.2) y)
    else 0) * wHat w T (logRatio u v)



open scoped Classical in
open Complex in
/-- The `c`-weight `κ_r(c) = 1[cr ≤ Y, (c, k) = 1] (c/φ(c)) (Q/rc)^s ν_c(s)`. -/
noncomputable def kappa (Q Y ε : ℝ) (k r : ℕ) (y : ℝ) (c : ℕ) : ℂ :=
  if ((c * r : ℕ) : ℝ) ≤ Y ∧ Nat.Coprime c k then
    (c : ℂ) / (c.totient : ℂ) * (((Q / (r * c) : ℝ) : ℂ) ^ ((ε : ℂ) + y * I) * nuFac c (ε + y * I))
  else 0

open scoped Classical in
/-- The separated bilinear form for `(r, S)` and the character `x`. -/
noncomputable def sepForm (w : YWeight) (T N ε : ℝ) (k r : ℕ) (α : ℕ × ℕ → ℂ) (S : Finset ℕ)
    (y : ℝ) (x : Σ j : ℕ, DirichletCharacter ℂ j) : ℂ :=
  ∑ u ∈ pairs N, ∑ v ∈ pairs N,
    if orthCond (r * k) u v then
      twist (sepCoeff α k S (ε + y * Complex.I)) x u *
        conj (twist (sepCoeff' α k S (ε + y * Complex.I)) x v) * wHat w T (logRatio u v)
    else 0

open scoped Classical in
/-- The term of the separated `H(y)`. -/
noncomputable def sepTerm (w : YWeight) (Q T N Y ε : ℝ) (k : ℕ) (α : ℕ × ℕ → ℂ) (y : ℝ)
    (x : Σ j : ℕ, DirichletCharacter ℂ j) (r : ℕ) (S : Finset ℕ) (u v : ℕ × ℕ) : ℂ :=
  ((if ∀ p, p.Prime → p ∣ r → p ∣ k then ((r * k : ℕ) : ℂ) else 0) *
    ∏ p ∈ S, sepF (ε + y * Complex.I) p) * kappa Q Y ε k r y x.1 *
    (if orthCond (r * k) u v then
      twist (sepCoeff α k S (ε + y * Complex.I)) x u *
        conj (twist (sepCoeff' α k S (ε + y * Complex.I)) x v) * wHat w T (logRatio u v)
    else 0)





end Young.Hybrid


