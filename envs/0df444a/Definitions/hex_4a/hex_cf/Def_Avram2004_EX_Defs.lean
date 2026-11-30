-- Prove2me | Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
-- name    : Avram2004_EX_Defs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:43:27.14281+00:00
-- url     : https://prove2.me/theorems/4acf2271-4085-51c7-96fb-aba837616256
-- title:
--   Auxiliary functions for the reflected exit problem
-- statement:
--   Auxiliary functions for the proof of Theorem 1 of Avram, Kyprianou and Pistorius (2004). For a spectrally negative Lévy process $X$ with Laplace exponent $\psi$ and $q$-scale functions $W^{(q)}$:
--
--   1. $\mathcal W(q)=W^{(q)}$, the untilted scale function;
--   2. $\mathcal Z(q,v,x)=e^{vx}\bigl(1+(q-\psi(v))\int_0^x e^{-vy}W^{(q)}(y)\,dy\bigr)$, which equals $e^{vx}Z_v^{(q-\psi(v))}(x)$;
--   3. $w(q,v,x,T)=e^{-qT+v(x+X_T)}$ on $\{T<\infty\}$ and $0$ otherwise;
--   4. the untilted right-hand side of Theorem 1,
--   $$R(u,v,k,z)=e^{-vk}\Bigl(\mathcal Z(u,v,k-z)-W^{(u)}(k-z)\frac{v\mathcal Z(u,v,k)+(u-\psi(v))W^{(u)}(k)}{W^{(u)\prime}(k)}\Bigr);$$
--   5. the gap functional $e^{-qT_\varepsilon^+}\mathbf 1\{T^-_{\varepsilon-k}<T^+_\varepsilon<T^-_{-k}\}$ used to prove differentiability of $W^{(q)}$.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Ann. Appl. Probab. 14(1), 215-238; https://arxiv.org/abs/math/0402034

import Definitions.hex_6b.hex_a6.Def_Avram2004_EXL_U08
import Definitions.hex_5c.hex_b1.Def_Avram2004_Exit_IsSNLevy
import Definitions.hex_b3.hex_4e.Def_Avram2004_Exit_passageTimes
import Definitions.hex_e7.hex_2c.Def_Avram2004_Exit_reflected
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX

open Avram2004.Markov92562e40

noncomputable abbrev WW {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (q : ℝ) :
    ℝ → ℝ :=
  Shared.W P X 0 q

noncomputable def ZZ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (q v x : ℝ) : ℝ :=
  Real.exp (v * x) *
    (1 + (q - Shared.psi P X v) * ∫ y in (0 : ℝ)..x, Real.exp (-(v * y)) * WW P X q y)

noncomputable def wexp {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q v x : ℝ) (T : WithTop ℝ≥0) (ω : Ω) : ℝ :=
  match T with
  | none => 0
  | some t => Real.exp (-q * (t : ℝ) + v * (x + X t ω))

noncomputable def RHSu {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (u v k z : ℝ) : ℝ :=
  Real.exp (-(v * k)) *
    (ZZ P X u v (k - z) - WW P X u (k - z) *
      (v * ZZ P X u v k + (u - Shared.psi P X v) * WW P X u k) / deriv (WW P X u) k)

noncomputable def gapD {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q k ε : ℝ) (ω : Ω) : ℝ :=
  if Exit.Tminus 0 X (ε - k) ω < Exit.Tplus 0 X ε ω ∧ Exit.Tplus 0 X ε ω < Exit.Tminus 0 X (-k) ω
  then Exit.discount q (Exit.Tplus 0 X ε ω) else 0

end Avram2004.EX


