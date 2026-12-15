-- Prove2me | Definitions.hex_aa.hex_f7.Def_YuHalf_M530
-- name    : YuHalf_M530
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T19:39:38.05537+00:00
-- url     : https://prove2.me/theorems/aaf7255f-62ca-558a-97ce-163aef6e19cc

import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Definitions.hex_e7.hex_70.Def_QStab_Analysis_DFun
import Definitions.hex_ed.hex_83.Def_QStab_Cert_BulkData
import Definitions.hex_26.hex_85.Def_YuHalf_Cert_KernelEval
import Definitions.hex_77.hex_43.Def_YuHalf_Cert_JetSound
import Definitions.hex_b4.hex_bb.Def_QStab_Basic_Defs
import Definitions.hex_98.hex_c9.Def_QStab_Spec
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 10 of (M) and extended continuation of (C): definitions

Definitions for the continuation argument on `[1/4, 27/50]` (`(M)` Section 10,
`refs/M/qstability_below_one_v6.txt` l. 3210–3940; `(C)` Subsection "Extended continuation",
`refs/check/corrections_and_improvements.tex` l. 490–592; certificate program
`refs/check/programs/continuation.py`).

All notation local to Section 10 is placed in the namespace `QStab.Cont` so that `Cont.phi`
(`φ = -D'` on `(-1, 1)`) does not clash with `QStab.phi` (`1 - D/√2` from Section 7).

## Contents
* Scalar functions `sigmaP`, `sigmaM`, `phi`, `dphi`, `ddphi`, `d3phi`, `dF`, `ddF`, `wFun`,
  `eFun`, `s0`, `sOf`, `J`, `Fsup`, `F`, `PhiF` (`(M)` Section 10.1, l. 3300–3412; `(C)` l. 518–532).
* Constants `xstar`, `beta`, `pi0`, `C0`, `k0`, `etaCont`, `y1Cont`, `wMain`, `wTail`,
  `rhoMin`, `rhoMax` (`(M)` l. 3548, 3637; `(C)` l. 494, 505).
* Per-`ρ` scalar quantities `M`, `dM`, `K`, `PhiM`, `dPhiM`, `pstar`, `dpstar`, `alpha`, `dalpha`,
  `lam`, `dlam`, `qlo`, `mubar`, `cbar0`, `cbar`, `t1`, `t2` (`(M)` l. 3401, 3629, 3755–3772).
* Two-variable functions `PhiHat`, `Theta`, `Theta1`, `Theta2`, `R`, `R1`, `R2`, `Z`, `Z1`, `Z2`,
  `lM`, `Gamma`, `Gamma1`, `Gamma2`, `P0`, `P01`, `varpi`, `Pbeta`, `Qw`, `Qw1`, `Qw2`, `Q`,
  `XiMinus`, `XiPlus`, `XiMinus1`, `XiPlus1`, and partial `ρ`-derivatives (`(M)` l. 3522–3692;
  `(C)` l. 536–551).
* Cube-level operators and central-band functionals `energy`, `numOp`, `dT`, `maxL1`, `H0`, `V0`,
  `spreadW`, `c0Spread`, `cSpread` (`(M)` l. 3291–3297, 3416–3418, 3584–3586, 3703–3711).
* `ScalarHyp ρ`: the scalar hypotheses at correlation `ρ` consumed by the central-band proof and
  established by the certificate (`(C)` Lemma `continuationcert`, l. 498–501).
-/

namespace QStab.Cont

open Finset Real

/-! ## Scalar functions (`(M)` Section 10.1, l. 3300–3412) -/

/-- `σ_+(x) = (1 + x) / 2` (`(M)` l. 3302). -/
noncomputable def sigmaP (x : ℝ) : ℝ := (1 + x) / 2

/-- `σ_-(x) = (1 - x) / 2` (`(M)` l. 3302). -/
noncomputable def sigmaM (x : ℝ) : ℝ := (1 - x) / 2

/-- `φ(x) = -D'(x) = (σ_-(x)^{-1/2} - σ_+(x)^{-1/2}) / 4` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3306). -/
noncomputable def phi (x : ℝ) : ℝ :=
  (sigmaM x ^ (-(1 / 2 : ℝ)) - sigmaP x ^ (-(1 / 2 : ℝ))) / 4

/-- `φ'(x) = (σ_-(x)^{-3/2} + σ_+(x)^{-3/2}) / 16` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3306). -/
noncomputable def dphi (x : ℝ) : ℝ :=
  (sigmaM x ^ (-(3 / 2 : ℝ)) + sigmaP x ^ (-(3 / 2 : ℝ))) / 16

/-- `φ''(x) = 3 (σ_-(x)^{-5/2} - σ_+(x)^{-5/2}) / 64` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3310). -/
noncomputable def ddphi (x : ℝ) : ℝ :=
  3 * (sigmaM x ^ (-(5 / 2 : ℝ)) - sigmaP x ^ (-(5 / 2 : ℝ))) / 64

/-- `φ'''(x) = 15 (σ_-(x)^{-7/2} + σ_+(x)^{-7/2}) / 256` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3312). -/
noncomputable def d3phi (x : ℝ) : ℝ :=
  15 * (sigmaM x ^ (-(7 / 2 : ℝ)) + sigmaP x ^ (-(7 / 2 : ℝ))) / 256

/-- `F'(x) = √(φ'(x))` on `(-1, 1)` (`(M)` Lemma 10.3(i), l. 3326). -/
noncomputable def dF (x : ℝ) : ℝ := Real.sqrt (dphi x)

/-- `F''(x) = φ''(x) / (2 F'(x))` on `(-1, 1)` (`(M)` l. 3537). -/
noncomputable def ddF (x : ℝ) : ℝ := ddphi x / (2 * dF x)

/-- `w(x) = 1 / F'(x) = (φ'(x))^{-1/2}` on `(-1, 1)` (`(M)` Lemma 10.4, l. 3376). -/
noncomputable def wFun (x : ℝ) : ℝ := 1 / dF x

/-- The desingularised integrand `e(s) = 2 √(1 + s^6 (1 - s^4)^{-3/2})` (`(M)` Lemma 10.3(ii), l. 3330). -/
noncomputable def eFun (s : ℝ) : ℝ :=
  2 * Real.sqrt (1 + s ^ 6 * (1 - s ^ 4) ^ (-(3 / 2 : ℝ)))

/-- The upper endpoint `s_0 = 2^{-1/4} = √(√(1/2))` (`(M)` Lemma 10.3(ii), l. 3333). -/
noncomputable def s0 : ℝ := Real.sqrt (Real.sqrt (1 / 2))

/-- The substitution `s(x) = ((1 - x) / 2)^{1/4} = √(√((1 - x) / 2))` (`(M)` Lemma 10.3(ii), l. 3330). -/
noncomputable def sOf (x : ℝ) : ℝ := Real.sqrt (Real.sqrt ((1 - x) / 2))

/-- The primitive `J(t) = ∫_0^t e(s) ds` (`(C)` l. 520). -/
noncomputable def J (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, eFun s

/-- The limit value `F(1) = J(2^{-1/4}) = ∫_0^{2^{-1/4}} e(s) ds` (`(M)` Lemma 10.3(ii), l. 3338; `(C)` l. 521). -/
noncomputable def Fsup : ℝ := J s0

/-- `F(x) = ∫_0^x √(φ'(z)) dz` on `(-1, 1)` (`(M)` l. 3324). -/
noncomputable def F (x : ℝ) : ℝ := ∫ z in (0 : ℝ)..x, dF z

/-- `Φ(F(x)^2) = x φ(x) - F(x)^2` (`(M)` (10.3), l. 3397, composed with `v = F(x)^2`). -/
noncomputable def PhiF (x : ℝ) : ℝ := x * phi x - F x ^ 2

/-! ## Constants (`(M)` l. 3548, 3637; `(C)` l. 494, 505) -/

/-- `x_* = 23/25` (`(M)` l. 3637; `(C)` l. 494). -/
def xstar : ℚ := 23 / 25

/-- `β = 2/5` (`(M)` l. 3637; `(C)` l. 494). -/
def beta : ℚ := 2 / 5

/-- `π_0 = 3/250` (`(M)` l. 3638; `(C)` l. 494). -/
def pi0 : ℚ := 3 / 250

/-- `C_0 = 1/5` (`(M)` l. 3638; `(C)` l. 495). -/
def C0 : ℚ := 1 / 5

/-- `k_0 = 11/25` (`(M)` l. 3638; `(C)` l. 495). -/
def k0 : ℚ := 11 / 25

/-- Window padding `η = 1/50` (`(C)` l. 505). -/
def etaCont : ℚ := 1 / 50

/-- Tail cutoff `y_1 = 199/200` (`(M)` l. 3548; `(C)` l. 505). -/
def y1Cont : ℚ := 199 / 200

/-- Main weight `ϖ = 1 + β = 7/5` on `[0, x_*)` (`(M)` l. 3641; `(C)` l. 512). -/
def wMain : ℚ := 7 / 5

/-- Tail weight `ϖ = (1 + 1/β) π_0 = 21/500` on `[x_*, 1]` (`(M)` l. 3641; `(C)` l. 513). -/
def wTail : ℚ := 21 / 500

/-- Lower endpoint `ρ_{\min} = 1/4` of the extended continuation (`(C)` l. 500). -/
def rhoMin : ℚ := 1 / 4

/-- Upper endpoint `ρ_0 = 27/50` of the continuation (`(M)` l. 3225; `(C)` l. 500). -/
def rhoMax : ℚ := 27 / 50

/-! ## Per-`ρ` scalar quantities (`(M)` Lemma 10.5, l. 3401, l. 3629, Prop. 10.10, l. 3755–3772) -/

/-- `M(ρ) = F(ρ)^2` (`(M)` Lemma 10.5, l. 3401). -/
noncomputable def M (ρ : ℝ) : ℝ := F ρ ^ 2

/-- `M'(ρ) = 2 F(ρ) F'(ρ)` (`(C)` l. 545; `continuation.py` l. 91). -/
noncomputable def dM (ρ : ℝ) : ℝ := 2 * F ρ * dF ρ

/-- `K(ρ) = ρ φ(ρ)` (`(M)` Lemma 10.5, l. 3401). -/
noncomputable def K (ρ : ℝ) : ℝ := ρ * phi ρ

/-- `Φ(M(ρ)) = K(ρ) - M(ρ) = ρ φ(ρ) - F(ρ)^2` (`(M)` Lemma 10.5, l. 3405). -/
noncomputable def PhiM (ρ : ℝ) : ℝ := K ρ - M ρ

/-- `p_*(ρ) = (φ(ρ) + ρ φ'(ρ)) / (2 F(ρ) F'(ρ)) - 1 = Φ'(M(ρ))` (`(M)` Lemma 10.5, l. 3401). -/
noncomputable def pstar (ρ : ℝ) : ℝ := (phi ρ + ρ * dphi ρ) / dM ρ - 1

/-- `p_*'(ρ)` (`continuation.py` l. 93–94). -/
noncomputable def dpstar (ρ : ℝ) : ℝ :=
  (2 * dphi ρ + ρ * ddphi ρ) / dM ρ - (pstar ρ + 1) * (2 * dphi ρ + 2 * F ρ * ddF ρ) / dM ρ

/-- `(Φ(M))'(ρ) = p_*(ρ) M'(ρ)` (`(C)` l. 545; `continuation.py` l. 100). -/
noncomputable def dPhiM (ρ : ℝ) : ℝ := pstar ρ * dM ρ

/-- `α(ρ) = F(ρ) / ρ` (`(M)` l. 3629). -/
noncomputable def alpha (ρ : ℝ) : ℝ := F ρ / ρ

/-- `α'(ρ) = F'(ρ)/ρ - F(ρ)/ρ^2` (`continuation.py` l. 98). -/
noncomputable def dalpha (ρ : ℝ) : ℝ := dF ρ / ρ - F ρ / ρ ^ 2

/-- `λ(ρ) = 2 F(ρ) F'(ρ) / φ(ρ)` (`(M)` l. 3629). -/
noncomputable def lam (ρ : ℝ) : ℝ := dM ρ / phi ρ

/-- `λ'(ρ)` (`continuation.py` l. 96). -/
noncomputable def dlam (ρ : ℝ) : ℝ :=
  (2 * dphi ρ + 2 * F ρ * ddF ρ) / phi ρ - lam ρ * dphi ρ / phi ρ

/-- `q_{\rm lo}(ρ) = M(ρ) - Φ(M(ρ))` (`(M)` Prop. 10.10, l. 3755). -/
noncomputable def qlo (ρ : ℝ) : ℝ := M ρ - PhiM ρ

/-- `μ̄(ρ) = k_0 √(Φ(M) / (C_0 q_{\rm lo}))` (`(M)` Prop. 10.10, l. 3761; `continuation.py` l. 240). -/
noncomputable def mubar (ρ : ℝ) : ℝ :=
  (k0 : ℝ) * Real.sqrt (PhiM ρ / ((C0 : ℝ) * qlo ρ))

/-- `c̄_0(ρ) = 2√3 + 2μ̄(ρ)` (`(M)` Prop. 10.10, l. 3767). -/
noncomputable def cbar0 (ρ : ℝ) : ℝ := 2 * Real.sqrt 3 + 2 * mubar ρ

/-- `c̄(ρ) = (c̄_0(ρ) + √(c̄_0(ρ)^2 + 4)) / 2` (`(M)` Prop. 10.10, l. 3767). -/
noncomputable def cbar (ρ : ℝ) : ℝ := (cbar0 ρ + Real.sqrt (cbar0 ρ ^ 2 + 4)) / 2

/-- `t_1(ρ) = p_* / ((1 + p_*) q_{\rm lo} C_0)` (`(M)` Prop. 10.10, l. 3771). -/
noncomputable def t1 (ρ : ℝ) : ℝ := pstar ρ / ((1 + pstar ρ) * qlo ρ * (C0 : ℝ))

/-- `t_2(ρ) = p_* c̄^2 / (1 - p_*)` (`(M)` Prop. 10.10, l. 3771). -/
noncomputable def t2 (ρ : ℝ) : ℝ := pstar ρ * cbar ρ ^ 2 / (1 - pstar ρ)

/-! ## Two-variable functions and explicit derivatives (`(M)` l. 3522–3692; `(C)` l. 536–551) -/

/-- The piecewise-linear tangent minorant `Φ̂(v) = max(0, Φ(M) + p_*(v - M))` (`(M)` (10.6), l. 3522). -/
noncomputable def PhiHat (ρ v : ℝ) : ℝ := max 0 (PhiM ρ + pstar ρ * (v - M ρ))

/-- `Θ(ρ, x) = F(x)^2 - M(ρ)` (`(M)` l. 3631). -/
noncomputable def Theta (ρ x : ℝ) : ℝ := F x ^ 2 - M ρ

/-- `Θ'(x) = 2 F(x) F'(x)` (`(C)` l. 548). -/
noncomputable def Theta1 (x : ℝ) : ℝ := 2 * F x * dF x

/-- `Θ''(x) = 2 φ'(x) + 2 F(x) F''(x)` (`(C)` l. 548). -/
noncomputable def Theta2 (x : ℝ) : ℝ := 2 * dphi x + 2 * F x * ddF x

/-- `R(ρ, x) = F(x) - α(ρ) x` (`(M)` l. 3633). -/
noncomputable def R (ρ x : ℝ) : ℝ := F x - alpha ρ * x

/-- `R'(ρ, x) = F'(x) - α(ρ)` (`(C)` l. 549). -/
noncomputable def R1 (ρ x : ℝ) : ℝ := dF x - alpha ρ

/-- `R''(x) = F''(x)` (`(C)` l. 549). -/
noncomputable def R2 (x : ℝ) : ℝ := ddF x

/-- `Z(ρ, x) = λ(ρ) (D(x) - D(ρ))` (`(M)` l. 3633). -/
noncomputable def Z (ρ x : ℝ) : ℝ := lam ρ * (Spec.D x - Spec.D ρ)

/-- `Z'(ρ, x) = -λ(ρ) φ(x)` (`(C)` l. 550). -/
noncomputable def Z1 (ρ x : ℝ) : ℝ := -lam ρ * phi x

/-- `Z''(ρ, x) = -λ(ρ) φ'(x)` (`(C)` l. 550). -/
noncomputable def Z2 (ρ x : ℝ) : ℝ := -lam ρ * dphi x

/-- `l_M(ρ, y) = Φ(M) + p_*(F(y)^2 - M)` (`(M)` l. 3533). -/
noncomputable def lM (ρ y : ℝ) : ℝ := PhiM ρ + pstar ρ * Theta ρ y

/-- `Γ(ρ, y) = y φ(y) - (1 + p_*) F(y)^2 - Φ(M) + p_* M = Φ(F(y)^2) - l_M(y)` (`(M)` l. 3534). -/
noncomputable def Gamma (ρ y : ℝ) : ℝ :=
  y * phi y - (1 + pstar ρ) * F y ^ 2 - PhiM ρ + pstar ρ * M ρ

/-- `Γ'(ρ, y) = φ(y) + y φ'(y) - (1 + p_*) Θ'(y)` (`(M)` l. 3536). -/
noncomputable def Gamma1 (ρ y : ℝ) : ℝ := phi y + y * dphi y - (1 + pstar ρ) * Theta1 y

/-- `Γ''(ρ, y) = 2 φ'(y) + y φ''(y) - (1 + p_*) Θ''(y)` (`(M)` l. 3537). -/
noncomputable def Gamma2 (ρ y : ℝ) : ℝ := 2 * dphi y + y * ddphi y - (1 + pstar ρ) * Theta2 y

/-- `P_0(ρ, x) = Θ(ρ, x) - R(ρ, x)^2 + Z(ρ, x)` (`(M)` l. 3631). -/
noncomputable def P0 (ρ x : ℝ) : ℝ := Theta ρ x - R ρ x ^ 2 + Z ρ x

/-- `P_0'(ρ, x) = Θ'(x) - 2 R(ρ, x) R'(ρ, x) + Z'(ρ, x)` (`continuation.py` l. 171). -/
noncomputable def P01 (ρ x : ℝ) : ℝ := Theta1 x - 2 * R ρ x * R1 ρ x + Z1 ρ x

/-- The step weight `ϖ(x) = 1 + β = 7/5` for `|x| < x_*` and `(1 + 1/β) π_0 = 21/500` for `|x| ≥ x_*`
(`(M)` l. 3641). -/
noncomputable def varpi (x : ℝ) : ℝ := if |x| < (xstar : ℝ) then (wMain : ℝ) else (wTail : ℝ)

/-- `P_β(ρ, x) = Θ(ρ, x) - ϖ(x) R(ρ, x)^2 + Z(ρ, x)` (`(M)` l. 3643). -/
noncomputable def Pbeta (ρ x : ℝ) : ℝ := Theta ρ x - varpi x * R ρ x ^ 2 + Z ρ x

/-- `Q_w(ρ, x) = Θ(ρ, x) - w R(ρ, x)^2 + Z(ρ, x) - C_0 Θ(ρ, x)^2` with fixed weight `w` (`(C)` l. 541). -/
noncomputable def Qw (w ρ x : ℝ) : ℝ := Theta ρ x - w * R ρ x ^ 2 + Z ρ x - (C0 : ℝ) * Theta ρ x ^ 2

/-- `Q_w'(ρ, x)` with fixed weight `w` (`continuation.py` l. 152). -/
noncomputable def Qw1 (w ρ x : ℝ) : ℝ :=
  Theta1 x - 2 * w * R ρ x * R1 ρ x + Z1 ρ x - 2 * (C0 : ℝ) * Theta ρ x * Theta1 x

/-- `Q_w''(ρ, x)` with fixed weight `w` (`continuation.py` l. 154–155). -/
noncomputable def Qw2 (w ρ x : ℝ) : ℝ :=
  Theta2 x - 2 * w * (R1 ρ x ^ 2 + R ρ x * ddF x) + Z2 ρ x -
    2 * (C0 : ℝ) * (Theta1 x ^ 2 + Theta ρ x * Theta2 x)

/-- `Q(ρ, x) = P_β(ρ, x) - C_0 Θ(ρ, x)^2 = Q_{ϖ(x)}(ρ, x)` (`(M)` l. 3643). -/
noncomputable def Q (ρ x : ℝ) : ℝ := Qw (varpi x) ρ x

/-- `Ξ_+(ρ, x) = k_0 Θ(ρ, x) - R(ρ, x)` (called `Xm` in `continuation.py` l. 141; `(M)` l. 3692). -/
noncomputable def XiMinus (ρ x : ℝ) : ℝ := (k0 : ℝ) * Theta ρ x - R ρ x

/-- `Ξ_-(ρ, x) = k_0 Θ(ρ, x) + R(ρ, x)` (called `Xp` in `continuation.py` l. 143; `(M)` l. 3692). -/
noncomputable def XiPlus (ρ x : ℝ) : ℝ := (k0 : ℝ) * Theta ρ x + R ρ x

/-- `(Ξ_+)'(ρ, x) = k_0 Θ'(x) - R'(ρ, x)` (called `Xmx` in `continuation.py` l. 157). -/
noncomputable def XiMinus1 (ρ x : ℝ) : ℝ := (k0 : ℝ) * Theta1 x - R1 ρ x

/-- `(Ξ_-)'(ρ, x) = k_0 Θ'(x) + R'(ρ, x)` (called `Xpx` in `continuation.py` l. 159). -/
noncomputable def XiPlus1 (ρ x : ℝ) : ℝ := (k0 : ℝ) * Theta1 x + R1 ρ x

/-- Partial `ρ`-derivative `∂_ρ Γ = -p_*' Θ` (`(C)` l. 537; `continuation.py` l. 179). -/
noncomputable def dGamma_rho (ρ y : ℝ) : ℝ := -dpstar ρ * Theta ρ y

/-- Partial `ρ`-derivative `∂_ρ l_M = p_*' Θ` (`(C)` l. 538; `continuation.py` l. 181). -/
noncomputable def dlM_rho (ρ y : ℝ) : ℝ := dpstar ρ * Theta ρ y

/-- Partial `ρ`-derivative `∂_ρ Q_w = 2 w R α' x + λ' (D(x) - D(ρ)) + 2 C_0 Θ M'`
(`(C)` l. 541–542; `continuation.py` l. 183–185). -/
noncomputable def dQw_rho (w ρ x : ℝ) : ℝ :=
  2 * w * R ρ x * dalpha ρ * x + dlam ρ * (Spec.D x - Spec.D ρ) + 2 * (C0 : ℝ) * Theta ρ x * dM ρ

/-- Partial `ρ`-derivative `∂_ρ (P_0 - Φ(M)/π_0)` (`continuation.py` l. 187–188). -/
noncomputable def dP_rho (ρ x : ℝ) : ℝ :=
  2 * R ρ x * dalpha ρ * x + dlam ρ * (Spec.D x - Spec.D ρ) - dPhiM ρ / (pi0 : ℝ)

/-- Partial `ρ`-derivative `∂_ρ (k_0 Θ - R) = -k_0 M' + α' x` (`continuation.py` l. 190). -/
noncomputable def dXiMinus_rho (ρ x : ℝ) : ℝ := -(k0 : ℝ) * dM ρ + dalpha ρ * x

/-- Partial `ρ`-derivative `∂_ρ (k_0 Θ + R) = -k_0 M' - α' x` (`continuation.py` l. 192). -/
noncomputable def dXiPlus_rho (ρ x : ℝ) : ℝ := -(k0 : ℝ) * dM ρ - dalpha ρ * x

/-! ## Cube-level functionals (`(M)` Section 10.2, l. 3291–3297, 3416–3418; Section 10.5, l. 3584–3711) -/

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Dirichlet-type energy `E(u) = ∑_i E[∂_i u ∂_i φ(u)]` (`(M)` Section 10.2, l. 3417).
Since `∂_i u(x) = sgn(x_i) · secD i u x` and `sgn(x_i)^2 = 1`, `∂_i u · ∂_i v = secD i u · secD i v`. -/
noncomputable def energy (u : (ι → Bool) → ℝ) : ℝ :=
  ∑ i : ι, E (fun x => secD i u x * secD i (fun y => phi (u y)) x)

/-- The number operator `N u (x) = ∑_S |S| û(S) χ_S(x)` (`(M)` (10.2), l. 3292–3296). -/
noncomputable def numOp (u : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S : Finset ι, (S.card : ℝ) * fc u S * chi S x

/-- The `ρ`-derivative of the noise operator: `(∂_ρ T_ρ f)(x) = ∑_S |S| ρ^{|S|-1} f̂(S) χ_S(x)`. -/
noncomputable def dT (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S : Finset ι, (S.card : ℝ) * ρ ^ (S.card - 1) * fc f S * chi S x

/-- `l(g) = max_i ĝ({i})^2` (`(M)` Section 10.5, l. 3584; `0` if `ι` is empty). -/
noncomputable def maxL1 (g : (ι → Bool) → ℝ) : ℝ :=
  Finset.fold max 0 (fun i : ι => fc g {i} ^ 2) Finset.univ

/-- `H_0(g) = Var g - w_1(g)`, the Fourier weight of `g` above degree `1` (`(M)` l. 3586). -/
noncomputable def H0 (g : (ι → Bool) → ℝ) : ℝ := Var g - W1 g

/-- `V_0(ρ, g) = E[(g^2 - M(ρ))^2]` (`(M)` l. 3586). -/
noncomputable def V0 (ρ : ℝ) (g : (ι → Bool) → ℝ) : ℝ :=
  E (fun x => (g x ^ 2 - M ρ) ^ 2)

/-- `W(g) = 2 (w_1(g)^2 - ∑_i ĝ({i})^4)` (`(M)` Lemma 10.14, l. 3703). -/
noncomputable def spreadW (g : (ι → Bool) → ℝ) : ℝ :=
  2 * (W1 g ^ 2 - ∑ i : ι, fc g {i} ^ 4)

/-- `c_0(g) = 2√3 + 2|E g| / √(w_1(g))` (`(M)` Lemma 10.14, l. 3710). -/
noncomputable def c0Spread (g : (ι → Bool) → ℝ) : ℝ :=
  2 * Real.sqrt 3 + 2 * |E g| / Real.sqrt (W1 g)

/-- `c(g) = (c_0(g) + √(c_0(g)^2 + 4)) / 2` (`(M)` Lemma 10.14, l. 3710). -/
noncomputable def cSpread (g : (ι → Bool) → ℝ) : ℝ :=
  (c0Spread g + Real.sqrt (c0Spread g ^ 2 + 4)) / 2

end Cube

/-! ## Scalar hypothesis bundle (`(M)` Lemmas 10.9, 10.12, 10.13, Prop. 10.10; `(C)` Lemma `continuationcert`) -/

/-- The scalar hypotheses at correlation `ρ` established by the certificate (`(C)` Lemma
`continuationcert`, l. 498–501) and consumed by the central-band proof (`(M)` Section 10.5). -/
structure ScalarHyp (ρ : ℝ) : Prop where
  /-- `0 ≤ p_*(ρ)` (`(M)` Lemma 10.9, l. 3518). -/
  pstar_nonneg : 0 ≤ pstar ρ
  /-- `p_*(ρ) < 1` (`(M)` Lemma 10.9, l. 3518). -/
  pstar_lt_one : pstar ρ < 1
  /-- `Φ(M(ρ)) > 0` (`(M)` Lemma 10.9, l. 3518). -/
  PhiM_pos : 0 < PhiM ρ
  /-- `q_{\rm lo}(ρ) = M(ρ) - Φ(M(ρ)) > 0` (`(M)` Prop. 10.10, l. 3758). -/
  qlo_pos : 0 < qlo ρ
  /-- Spread absorption condition `t_1(ρ) + t_2(ρ) < 2` (`(M)` Prop. 10.10, l. 3773). -/
  absorb : t1 ρ + t2 ρ < 2
  /-- Tangent inequality `Γ(ρ, y) ≥ 0` on `[0, 1)` (`(M)` Lemma 10.9, l. 3534–3558). -/
  tangent : ∀ y ∈ Set.Ico (0 : ℝ) 1, 0 ≤ Gamma ρ y
  /-- Tail bound `(V1)`: `Φ(M)/π_0 ≤ P_0(ρ, x)` on `[x_*, 1)` (`(M)` Lemma 10.12, l. 3652). -/
  V1 : ∀ x ∈ Set.Ico (xstar : ℝ) 1, PhiM ρ / (pi0 : ℝ) ≤ P0 ρ x
  /-- Positivity `(V2)`: `Q(ρ, x) > 0` on `[0, 1) \ {ρ}` (`(M)` Lemma 10.12, l. 3654). -/
  V2 : ∀ x ∈ Set.Ico (0 : ℝ) 1, x ≠ ρ → 0 < Q ρ x
  /-- Mean bound `|R(ρ, x)| ≤ k_0 |Θ(ρ, x)|` on `[0, 1)` (`(M)` Lemma 10.13, l. 3690). -/
  KA : ∀ x ∈ Set.Ico (0 : ℝ) 1, |R ρ x| ≤ (k0 : ℝ) * |Theta ρ x|

end QStab.Cont
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 10 continuation: generic calculus and expectation lemmas

General-purpose calculus and finite-expectation lemmas used across Section 10:
* Second-derivative and first-derivative sign propagation from an interior zero (`pos_of_deriv2_pos`,
  `sign_of_deriv_pos`), used on the correlation windows `[b, y_1]` and `[b, c]` in Lemmas 10.9,
  10.12, and 10.13 (`(M)` l. 3552, 3657, 3694; `(C)` l. 556–562).
* Hermite–Hadamard (midpoint/trapezoid) and monotone endpoint enclosures for interval integrals
  (`hermite_hadamard_subinterval`, `integral_mono_endpoints`), used for the quadrature enclosure of
  `J(t) = ∫_0^t e(s) ds` (`(M)` Remark 10.15, l. 3877; `(C)` l. 523–529).
* Jensen's inequality on the discrete cube (`jensen_cube`), used in Lemma 10.11 (`(M)` l. 3610).
* The split Cauchy–Schwarz inequality (`weighted_cs_split`), used in Lemma 10.12 (`(M)` l. 3676–3683).
* The quadratic inequality bound (`quad_root_bound`), used in Lemma 10.14 (`(M)` l. 3743–3747).
-/

namespace QStab.Cont

open Set Real

/-! ## Derivative sign propagation on windows (`(M)` l. 3552, 3657, 3694; `(C)` l. 556–562) -/

/-- If `g(ρ) = g'(ρ) = 0` at `ρ ∈ [a, b]` and `g'' > 0` on `[a, b]`, then `g(x) > 0` for all
`x ∈ [a, b] \ {ρ}` (`(M)` Lemmas 10.9 and 10.12, l. 3552, 3657; `(C)` l. 556–560).

Proof plan: apply `strictMonoOn_of_deriv_pos` to `g'` on `[a, b]` (using `convex_Icc`), obtaining
`g' < 0` on `[a, ρ)` and `g' > 0` on `(ρ, b]`, then apply `strictAntiOn_of_deriv_neg` /
`strictMonoOn_of_deriv_pos` to `g` on `[a, ρ]` and `[ρ, b]`. -/
theorem pos_of_deriv2_pos {g g' g'' : ℝ → ℝ} {a b ρ : ℝ} (hρ : ρ ∈ Icc a b)
    (hg0 : g ρ = 0) (hg'0 : g' ρ = 0)
    (hd1 : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hd2 : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hpos : ∀ x ∈ Icc a b, 0 < g'' x) :
    ∀ x ∈ Icc a b, x ≠ ρ → 0 < g x := by
  have hcont_g : ContinuousOn g (Icc a b) := fun z hz => (hd1 z hz).continuousAt.continuousWithinAt
  have hcont_g' : ContinuousOn g' (Icc a b) := fun z hz => (hd2 z hz).continuousAt.continuousWithinAt
  have hmono_g' : StrictMonoOn g' (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hcont_g' fun z hz => by
      have hz' : z ∈ Icc a b := interior_subset hz
      rw [(hd2 z hz').deriv]
      exact hpos z hz'
  intro x hx hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn g (Icc a ρ) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc a ρ)
        (hcont_g.mono (Icc_subset_Icc_right hρ.2)) fun z hz => ?_
      rw [interior_Icc] at hz
      have hz_ab : z ∈ Icc a b := ⟨hz.1.le, hz.2.le.trans hρ.2⟩
      rw [(hd1 z hz_ab).deriv, ← hg'0]
      exact hmono_g' hz_ab hρ hz.2
    rw [← hg0]
    exact hanti ⟨hx.1, hlt.le⟩ ⟨hρ.1, le_rfl⟩ hlt
  · have hmono : StrictMonoOn g (Icc ρ b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc ρ b)
        (hcont_g.mono (Icc_subset_Icc_left hρ.1)) fun z hz => ?_
      rw [interior_Icc] at hz
      have hz_ab : z ∈ Icc a b := ⟨hρ.1.trans hz.1.le, hz.2.le⟩
      rw [(hd1 z hz_ab).deriv, ← hg'0]
      exact hmono_g' hρ hz_ab hz.1
    rw [← hg0]
    exact hmono ⟨le_rfl, hρ.2⟩ ⟨hgt.le, hx.2⟩ hgt

/-- Nonnegative corollary of `pos_of_deriv2_pos`: `g(x) ≥ 0` on the whole interval `[a, b]`. -/
theorem nonneg_of_deriv2_pos {g g' g'' : ℝ → ℝ} {a b ρ : ℝ} (hρ : ρ ∈ Icc a b)
    (hg0 : g ρ = 0) (hg'0 : g' ρ = 0)
    (hd1 : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hd2 : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hpos : ∀ x ∈ Icc a b, 0 < g'' x) :
    ∀ x ∈ Icc a b, 0 ≤ g x := by
  intro x hx
  rcases eq_or_ne x ρ with rfl | hne
  · linarith
  · exact (pos_of_deriv2_pos hρ hg0 hg'0 hd1 hd2 hpos x hx hne).le

/-- If `g(ρ) = 0` at `ρ ∈ [a, b]` and `g' > 0` on `[a, b]`, then `g < 0` on `[a, ρ)` and `g > 0` on
`(ρ, b]` (`(M)` Lemma 10.13, l. 3694; `(C)` l. 561).

Proof plan: `strictMonoOn_of_deriv_pos` on `Icc a b`. -/
theorem sign_of_deriv_pos {g g' : ℝ → ℝ} {a b ρ : ℝ} (hρ : ρ ∈ Icc a b)
    (hg0 : g ρ = 0) (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hpos : ∀ x ∈ Icc a b, 0 < g' x) :
    (∀ x ∈ Ico a ρ, g x < 0) ∧ (∀ x ∈ Ioc ρ b, 0 < g x) := by
  have hcont : ContinuousOn g (Icc a b) := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun z hz => by
      have hz' : z ∈ Icc a b := interior_subset hz
      rw [(hd z hz').deriv]
      exact hpos z hz'
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [← hg0]
    exact hmono ⟨hx.1, hx.2.le.trans hρ.2⟩ hρ hx.2
  · rw [← hg0]
    exact hmono hρ ⟨hρ.1.trans hx.1.le, hx.2⟩ hx.1

/-! ## Quadrature enclosures (`(C)` l. 523–529) -/

/-- Hermite–Hadamard midpoint and trapezoid bounds on `[a, b]` for a continuous convex function `f`
(`(M)` Remark 10.15, l. 3877; `(C)` l. 524–525). -/
theorem hermite_hadamard_subinterval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hconv : ConvexOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b)) :
    f ((a + b) / 2) * (b - a) ≤ (∫ s in a..b, f s) ∧
      (∫ s in a..b, f s) ≤ (f a + f b) / 2 * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hf : IntervalIntegrable f MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hmaps : Set.MapsTo (fun s : ℝ => a + b - s) (Icc a b) (Icc a b) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcont_refl : ContinuousOn (fun s => f (a + b - s)) (Icc a b) :=
    hcont.comp (continuous_const.sub continuous_id).continuousOn hmaps
  have hf_refl : IntervalIntegrable (fun s => f (a + b - s)) MeasureTheory.volume a b :=
    hcont_refl.intervalIntegrable_of_Icc hab
  have hrefl_int : (∫ s in a..b, f (a + b - s)) = ∫ s in a..b, f s := by
    rw [intervalIntegral.integral_comp_sub_left f (a + b)]
    have h1 : a + b - b = a := by ring
    have h2 : a + b - a = b := by ring
    rw [h1, h2]
  have hsum_int : (∫ s in a..b, (f s + f (a + b - s))) = 2 * (∫ s in a..b, f s) := by
    rw [intervalIntegral.integral_add hf hf_refl, hrefl_int, two_mul]
  have hmid_pt : ∀ s ∈ Icc a b, 2 * f ((a + b) / 2) ≤ f s + f (a + b - s) := by
    intro s hs
    have hs' : a + b - s ∈ Icc a b := hmaps hs
    have h := hconv.2 hs hs' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at h
    have heq : 1 / 2 * s + 1 / 2 * (a + b - s) = (a + b) / 2 := by ring
    rw [heq] at h
    linarith
  have htrap_pt : ∀ s ∈ Icc a b, f s + f (a + b - s) ≤ f a + f b := by
    intro s hs
    have hba : 0 < b - a := sub_pos.mpr hlt
    set t := (b - s) / (b - a)
    set u := (s - a) / (b - a)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs.2) hba.le
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hs.1) hba.le
    have htu : t + u = 1 := by
      dsimp [t, u]
      rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have h1 := hconv.2 ha_mem hb_mem ht hu htu
    have h2 := hconv.2 ha_mem hb_mem hu ht (by linarith)
    simp only [smul_eq_mul] at h1 h2
    have heq1 : t * a + u * b = s := by
      dsimp [t, u]
      field_simp [hba.ne']
      ring
    have heq2 : u * a + t * b = a + b - s := by
      dsimp [t, u]
      field_simp [hba.ne']
      ring
    rw [heq1] at h1
    rw [heq2] at h2
    have h3 : (t + u) * f a + (u + t) * f b = f a + f b := by
      rw [htu, add_comm u t, htu, one_mul, one_mul]
    linarith
  have hlo := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hf.add hf_refl) hmid_pt
  have hhi := intervalIntegral.integral_mono_on hab (hf.add hf_refl)
    intervalIntegrable_const htrap_pt
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  rw [hsum_int] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Endpoint enclosure for the integral of a monotone continuous function on `[a, b]`
(`(C)` l. 528). -/
theorem integral_mono_endpoints {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn f (Icc a b)) (hcont : ContinuousOn f (Icc a b)) :
    f a * (b - a) ≤ (∫ s in a..b, f s) ∧ (∫ s in a..b, f s) ≤ f b * (b - a) := by
  have hf : IntervalIntegrable f MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hlo := intervalIntegral.integral_mono_on hab intervalIntegrable_const hf
    (fun s hs => hmono ⟨le_rfl, hab⟩ hs hs.1)
  have hhi := intervalIntegral.integral_mono_on hab hf intervalIntegrable_const
    (fun s hs => hmono hs ⟨hab, le_rfl⟩ hs.2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-! ## Cube expectation and algebraic inequalities (`(M)` l. 3610, 3676–3683, 3743–3747) -/

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Jensen's inequality for the uniform expectation `E` on the cube: if `Φ` is convex on `ℝ`, then
`Φ (E X) ≤ E (Φ ∘ X)` (`(M)` Lemma 10.11, l. 3610).

Proof plan: apply `ConvexOn.map_sum_le` with uniform weights `2^{-|ι|}`. -/
theorem jensen_cube {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ univ Φ) (X : (ι → Bool) → ℝ) :
    Φ (E X) ≤ E (fun x => Φ (X x)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hw0 : ∀ x ∈ (Finset.univ : Finset (ι → Bool)), (0 : ℝ) ≤ 1 / (2 : ℝ) ^ Fintype.card ι :=
    fun _ _ => by positivity
  have hw1 : ∑ x ∈ (Finset.univ : Finset (ι → Bool)), (1 / (2 : ℝ) ^ Fintype.card ι) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel h2pos.ne'
  have h := hΦ.map_sum_le hw0 hw1 (fun x _ => mem_univ (X x))
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  simpa only [E, one_div_mul_eq_div] using h

/-- The split Cauchy–Schwarz inequality of `(M)` Lemma 10.12 (l. 3676–3683):
for any event `A = {x | P x}` with complement measure `E[1_{A^c}] ≤ π_0` and any `β > 0`,
`(E X)^2 ≤ E[(1_A (1 + β) + 1_{A^c} (1 + 1/β) π_0) X^2]`. -/
theorem weighted_cs_split (P : (ι → Bool) → Prop) [DecidablePred P] (X : (ι → Bool) → ℝ)
    {β π_0 : ℝ} (hβ : 0 < β) (hπ : E (fun x => if P x then (0 : ℝ) else 1) ≤ π_0) :
    (E X) ^ 2 ≤ E (fun x => (if P x then 1 + β else (1 + 1 / β) * π_0) * X x ^ 2) := by
  let XA : (ι → Bool) → ℝ := fun x => if P x then X x else 0
  let XB : (ι → Bool) → ℝ := fun x => if P x then 0 else X x
  let IB : (ι → Bool) → ℝ := fun x => if P x then 0 else 1
  have hsplit : X = fun x => XA x + XB x := by
    funext x; dsimp [XA, XB]; split_ifs <;> ring
  have hEX : E X = E XA + E XB := by rw [hsplit, E_add]
  have hquad : (E XA + E XB) ^ 2 ≤ (1 + β) * (E XA) ^ 2 + (1 + 1 / β) * (E XB) ^ 2 := by
    have h0 : 0 ≤ β * (E XA - 1 / β * E XB) ^ 2 := mul_nonneg hβ.le (sq_nonneg _)
    have hid : (1 + β) * (E XA) ^ 2 + (1 + 1 / β) * (E XB) ^ 2 - (E XA + E XB) ^ 2 =
        β * (E XA - 1 / β * E XB) ^ 2 := by
      field_simp [hβ.ne']
      ring
    linarith
  have hcs_E (u v : (ι → Bool) → ℝ) :
      (E (fun x => u x * v x)) ^ 2 ≤ E (fun x => u x ^ 2) * E (fun x => v x ^ 2) := by
    simp only [E]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  have hA : (E XA) ^ 2 ≤ E (fun x => XA x ^ 2) := by
    have h1 := hcs_E XA (fun _ => 1)
    simp only [mul_one, one_pow, E_const] at h1
    exact h1
  have hB : (E XB) ^ 2 ≤ E (fun x => XB x ^ 2) * π_0 := by
    have h1 : E XB = E (fun x => XB x * IB x) := by
      congr 1; funext x; dsimp [XB, IB]; split_ifs <;> ring
    have h2 := hcs_E XB IB
    rw [← h1] at h2
    have h3 : (fun x => IB x ^ 2) = IB := by
      funext x; dsimp [IB]; split_ifs <;> ring
    rw [h3] at h2
    have hXB_nn : 0 ≤ E (fun x => XB x ^ 2) :=
      div_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _) (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_left hπ hXB_nn)
  have hβ1 : 0 ≤ 1 + β := by linarith
  have hβ2 : 0 ≤ 1 + 1 / β := by positivity
  have hcomb : (1 + β) * E (fun x => XA x ^ 2) + (1 + 1 / β) * (E (fun x => XB x ^ 2) * π_0) =
      E (fun x => (if P x then 1 + β else (1 + 1 / β) * π_0) * X x ^ 2) := by
    rw [show (1 + 1 / β) * (E (fun x => XB x ^ 2) * π_0) =
        ((1 + 1 / β) * π_0) * E (fun x => XB x ^ 2) by ring,
      ← E_smul, ← E_smul, ← E_add]
    congr 1; funext x; dsimp [XA, XB]; split_ifs <;> ring
  calc (E X) ^ 2 = (E XA + E XB) ^ 2 := by rw [hEX]
    _ ≤ (1 + β) * (E XA) ^ 2 + (1 + 1 / β) * (E XB) ^ 2 := hquad
    _ ≤ (1 + β) * E (fun x => XA x ^ 2) + (1 + 1 / β) * (E (fun x => XB x ^ 2) * π_0) :=
      add_le_add (mul_le_mul_of_nonneg_left hA hβ1) (mul_le_mul_of_nonneg_left hB hβ2)
    _ = E (fun x => (if P x then 1 + β else (1 + 1 / β) * π_0) * X x ^ 2) := hcomb

end Cube

/-- The quadratic inequality step at the end of `(M)` Lemma 10.14 (l. 3743–3747):
if `z, A, B, c_0 ≥ 0` and `z^2 ≤ (A + c_0 B) z + B^2`, then
`z ≤ A + ((c_0 + √(c_0^2 + 4)) / 2) B`. -/
theorem quad_root_bound {z A B c0 : ℝ} (hz : 0 ≤ z) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc0 : 0 ≤ c0)
    (h : z ^ 2 ≤ (A + c0 * B) * z + B ^ 2) :
    z ≤ A + (c0 + Real.sqrt (c0 ^ 2 + 4)) / 2 * B := by
  have _ := hz
  set S := Real.sqrt (c0 ^ 2 + 4)
  have hS_pos : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = c0 ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hc0_le_S : c0 ≤ S := by
    rw [← Real.sqrt_sq hc0]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1 : (2 * z - (A + c0 * B)) ^ 2 ≤ (A + c0 * B) ^ 2 + 4 * B ^ 2 := by nlinarith
  have h2 : (A + c0 * B) ^ 2 + 4 * B ^ 2 ≤ (A + S * B) ^ 2 := by
    have h3 : (A + S * B) ^ 2 - ((A + c0 * B) ^ 2 + 4 * B ^ 2) =
        B ^ 2 * (S ^ 2 - (c0 ^ 2 + 4)) + 2 * A * B * (S - c0) := by ring
    have h4 : 0 ≤ 2 * A * B * (S - c0) := by
      have : 0 ≤ S - c0 := sub_nonneg.mpr hc0_le_S
      positivity
    rw [hS_sq, sub_self, mul_zero, zero_add] at h3
    linarith
  have h3 : (2 * z - (A + c0 * B)) ^ 2 ≤ (A + S * B) ^ 2 := h1.trans h2
  have hR_nonneg : 0 ≤ A + S * B := by positivity
  have h4 : 2 * z - (A + c0 * B) ≤ A + S * B := by
    by_contra! hlt
    nlinarith
  linarith

end QStab.Cont
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 10: Fourier identities on the discrete cube, Dirichlet energy, and equality characterization

Contracts for the cube-level identities used in `(M)` Section 10 (`refs/M/qstability_below_one_v6.txt`,
l. 3291–3297, 3607–3621, 3790–3797):
* `(10.2)` (l. 3295–3297): `E[∂_i u ∂_i v] = ∑_{S ∋ i} û(S) v̂(S)` and
  `E[u N v] = ∑_i E[∂_i u ∂_i v] = ∑_S |S| û(S) v̂(S)`.
* Fourier expressions for `Var g` and `H_0(g) = Var g - w_1(g)` (`Var_eq_sum_fc_sq`, `H0_eq_sum_fc_sq`,
  `H0_nonneg`), and the lower bound `Var g + H_0(g) ≤ ∑_i E[(∂_i g)^2]` (`(M)` Lemma 10.11, l. 3607).
* Properties of `maxL1 g = max_i ĝ({i})^2` (`fc_singleton_sq_le_maxL1`, `exists_fc_singleton_sq_eq_maxL1`,
  `maxL1_le_W1`).
* The equality-case characterization of `(M)` Proposition 10.10 (l. 3790–3797): if `f` is balanced
  Boolean, `0 < ρ < 1`, and `|T_ρ f(x)| = ρ` for all `x`, then `f` is a dictator (`isDictator_of_abs_T_eq`).
-/

namespace QStab.Cont

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Coordinate differences and the number operator (`(M)` (10.2), l. 3291–3297) -/

private def maskAt (i : ι) : ι → Bool := fun j => decide (j = i)

private noncomputable def partialD (i : ι) (u : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (u x - u (reflectMask (maskAt i) x)) / 2

omit [Fintype ι] in
private lemma secD_eq_sgn_mul_partialD (i : ι) (u : (ι → Bool) → ℝ) (x : ι → Bool) :
    secD i u x = sgn (x i) * partialD i u x := by
  unfold secD partialD
  cases hx : x i
  · have h1 : Function.update x i true = reflectMask (maskAt i) x := by
      funext j; by_cases hj : j = i <;> simp [Function.update, reflectMask, maskAt, hj, hx]
    have h2 : Function.update x i false = x := by
      funext j; by_cases hj : j = i <;> simp [Function.update, hj, hx]
    rw [h1, h2]
    simp [sgn]
    ring
  · have h1 : Function.update x i true = x := by
      funext j; by_cases hj : j = i <;> simp [Function.update, hj, hx]
    have h2 : Function.update x i false = reflectMask (maskAt i) x := by
      funext j; by_cases hj : j = i <;> simp [Function.update, reflectMask, maskAt, hj, hx]
    rw [h1, h2]
    simp [sgn]

omit [Fintype ι] in
private lemma secD_mul_secD (i : ι) (u v : (ι → Bool) → ℝ) (x : ι → Bool) :
    secD i u x * secD i v x = partialD i u x * partialD i v x := by
  rw [secD_eq_sgn_mul_partialD, secD_eq_sgn_mul_partialD]
  have hs : sgn (x i) * sgn (x i) = 1 := by cases x i <;> simp [sgn]
  calc (sgn (x i) * partialD i u x) * (sgn (x i) * partialD i v x)
      = (sgn (x i) * sgn (x i)) * (partialD i u x * partialD i v x) := by ring
    _ = partialD i u x * partialD i v x := by rw [hs, one_mul]

omit [Fintype ι] in
private lemma chi_reflectMask_maskAt (i : ι) (S : Finset ι) (x : ι → Bool) :
    chi S (reflectMask (maskAt i) x) = (if i ∈ S then -1 else 1) * chi S x := by
  have hfactor : ∀ j : ι,
      sgn (reflectMask (maskAt i) x j) = (if j = i then -1 else 1) * sgn (x j) := by
    intro j
    unfold reflectMask maskAt
    by_cases hj : j = i <;> cases x j <;> simp [hj, sgn]
  unfold chi
  simp only [hfactor, Finset.prod_mul_distrib]
  congr 1
  by_cases hi : i ∈ S
  · rw [if_pos hi, ← Finset.mul_prod_erase S _ hi, if_pos rfl]
    have h1 : ∏ j ∈ S.erase i, (if j = i then (-1 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    rw [h1, mul_one]
  · rw [if_neg hi]
    exact Finset.prod_eq_one fun j hj => if_neg (ne_of_mem_of_not_mem hj hi)

private lemma fc_partialD (i : ι) (u : (ι → Bool) → ℝ) (S : Finset ι) :
    fc (partialD i u) S = if i ∈ S then fc u S else 0 := by
  have hrefl : E (fun x => u (reflectMask (maskAt i) x) * chi S x) =
      (if i ∈ S then -1 else 1) * fc u S := by
    rw [← E_comp_reflectMask (maskAt i) (fun x => u (reflectMask (maskAt i) x) * chi S x)]
    simp only [reflectMask_reflectMask, chi_reflectMask_maskAt]
    have heq : (fun x => u x * ((if i ∈ S then -1 else 1) * chi S x)) =
        fun x => (if i ∈ S then -1 else 1) * (u x * chi S x) := by
      funext x; ring
    rw [heq, E_smul]
    rfl
  unfold fc partialD
  have hlin : (fun x => (u x - u (reflectMask (maskAt i) x)) / 2 * chi S x) =
      fun x => (1 / 2 : ℝ) * (u x * chi S x) +
        (-1 / 2 : ℝ) * (u (reflectMask (maskAt i) x) * chi S x) := by
    funext x; ring
  rw [hlin, E_add, E_smul, E_smul, hrefl]
  change (1 / 2 : ℝ) * fc u S + (-1 / 2 : ℝ) * ((if i ∈ S then -1 else 1) * fc u S) =
    if i ∈ S then fc u S else 0
  split_ifs <;> ring

/-- `E[∂_i u ∂_i v] = ∑_{S ∋ i} û(S) v̂(S)` (`(M)` l. 3293–3296). -/
theorem E_secD_mul (i : ι) (u v : (ι → Bool) → ℝ) :
    E (fun x => secD i u x * secD i v x) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S), fc u S * fc v S := by
  simp only [secD_mul_secD, plancherel, fc_partialD, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

/-- `E[(∂_i g)^2] = ∑_{S ∋ i} ĝ(S)^2` (`(M)` l. 3613). -/
theorem E_secD_sq (i : ι) (g : (ι → Bool) → ℝ) :
    E (fun x => secD i g x ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S), fc g S ^ 2 := by
  have h := E_secD_mul i g g
  simp only [← sq] at h ⊢
  exact h

/-- `ĝ({i})^2 ≤ E[(∂_i g)^2]` (`(M)` Lemma 10.11 proof, l. 3613). -/
theorem fc_singleton_sq_le_E_secD_sq (i : ι) (g : (ι → Bool) → ℝ) :
    fc g {i} ^ 2 ≤ E (fun x => secD i g x ^ 2) := by
  rw [E_secD_sq]
  have hmem : ({i} : Finset ι) ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S) := by
    simp
  exact Finset.single_le_sum (fun S _ => sq_nonneg (fc g S)) hmem

/-- `∑_i E[∂_i u ∂_i v] = ∑_S |S| û(S) v̂(S)` (`(M)` (10.2), l. 3296). -/
theorem sum_E_secD_mul (u v : (ι → Bool) → ℝ) :
    ∑ i : ι, E (fun x => secD i u x * secD i v x) =
      ∑ S : Finset ι, (S.card : ℝ) * fc u S * fc v S := by
  simp only [E_secD_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h : (∑ i : ι, if i ∈ S then fc u S * fc v S else 0) =
      (∑ i : ι, if i ∈ S then (1 : ℝ) else 0) * (fc u S * fc v S) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [h, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  ring

/-- Integration by parts on the cube: `E[u N v] = ∑_i E[∂_i u ∂_i v]` (`(M)` (10.2), l. 3296). -/
theorem E_mul_numOp (u v : (ι → Bool) → ℝ) :
    E (fun x => u x * numOp v x) = ∑ i : ι, E (fun x => secD i u x * secD i v x) := by
  rw [sum_E_secD_mul]
  have h : (fun x => u x * numOp v x) =
      fun x => ∑ S : Finset ι, ((S.card : ℝ) * fc v S) * (u x * chi S x) := by
    funext x
    unfold numOp
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h, E_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [E_smul]
  change (S.card : ℝ) * fc v S * fc u S = (S.card : ℝ) * fc u S * fc v S
  ring

/-- `E(u) = E[φ(u) N u]` (`(M)` Lemma 10.6 proof, l. 3437). -/
theorem energy_eq_E_phi_numOp (u : (ι → Bool) → ℝ) :
    energy u = E (fun x => phi (u x) * numOp u x) := by
  rw [E_mul_numOp, energy]
  exact Finset.sum_congr rfl fun i _ => by congr 1; funext x; ring

/-! ## Variance, `H_0`, and `maxL1` (`(M)` Section 10.5, l. 3584–3621) -/

/-- Parseval identity for the variance: `Var g = ∑_{S ≠ ∅} ĝ(S)^2`. -/
theorem Var_eq_sum_fc_sq (g : (ι → Bool) → ℝ) :
    Var g = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S ≠ ∅), fc g S ^ 2 := by
  unfold Var
  have h1 : E (fun x => g x ^ 2) = ∑ S : Finset ι, fc g S ^ 2 := by
    simpa only [sq] using plancherel g g
  rw [h1, ← fc_empty g, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι)),
    add_sub_cancel_left]
  congr 1
  ext S
  simp [and_comm]

private lemma W1_eq_sum_card_one (g : (ι → Bool) → ℝ) :
    W1 g = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 1), fc g S ^ 2 := by
  unfold W1
  refine Finset.sum_bij (fun i _ => ({i} : Finset ι)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    simp
  · intro i _ j _ h
    exact Finset.singleton_injective h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hS
    obtain ⟨i, rfl⟩ := hS
    exact ⟨i, Finset.mem_univ i, rfl⟩

/-- `H_0(g) = Var g - w_1(g) = ∑_{|S| ≥ 2} ĝ(S)^2` (`(M)` l. 3586). -/
theorem H0_eq_sum_fc_sq (g : (ι → Bool) → ℝ) :
    H0 g = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => 2 ≤ S.card), fc g S ^ 2 := by
  unfold H0
  rw [Var_eq_sum_fc_sq, W1_eq_sum_card_one]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h0 : S = ∅
  · subst h0; simp
  · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    by_cases h1 : S.card = 1
    · simp [h0, h1]
    · have h2 : 2 ≤ S.card := by omega
      simp [h0, h1, h2]

/-- `H_0(g) ≥ 0`. -/
theorem H0_nonneg (g : (ι → Bool) → ℝ) : 0 ≤ H0 g := by
  rw [H0_eq_sum_fc_sq]
  exact Finset.sum_nonneg fun S _ => sq_nonneg (fc g S)

/-- `Var g + H_0(g) ≤ ∑_i E[(∂_i g)^2]` (`(M)` Lemma 10.11 proof, l. 3607:
`∑_i E[(∂_i g)^2] = ∑_S |S| ĝ(S)^2 ≥ w_1 + 2 H_0 = Var g + H_0`). -/
theorem Var_add_H0_le_sum_E_secD_sq (g : (ι → Bool) → ℝ) :
    Var g + H0 g ≤ ∑ i : ι, E (fun x => secD i g x ^ 2) := by
  have hrhs : (∑ i : ι, E (fun x => secD i g x ^ 2)) =
      ∑ S : Finset ι, (S.card : ℝ) * fc g S ^ 2 := by
    simpa only [sq, mul_assoc] using sum_E_secD_mul g g
  rw [hrhs, Var_eq_sum_fc_sq, H0_eq_sum_fc_sq]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  have hsq : 0 ≤ fc g S ^ 2 := sq_nonneg (fc g S)
  by_cases h0 : S = ∅
  · subst h0; simp
  · have hpos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    by_cases h2 : 2 ≤ S.card
    · have hc : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2
      simp only [if_pos h0, if_pos h2]
      nlinarith
    · have hc : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hpos
      simp only [if_pos h0, if_neg h2, add_zero]
      nlinarith

/-- For every `i`, `ĝ({i})^2 ≤ maxL1 g`. -/
theorem fc_singleton_sq_le_maxL1 (g : (ι → Bool) → ℝ) (i : ι) :
    fc g {i} ^ 2 ≤ maxL1 g := by
  unfold maxL1
  exact (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

/-- When `ι` is nonempty, `maxL1 g` is attained at some coordinate `i_*`
(`(M)` Lemma 10.11 proof, l. 3609). -/
theorem exists_fc_singleton_sq_eq_maxL1 [Nonempty ι] (g : (ι → Bool) → ℝ) :
    ∃ i : ι, maxL1 g = fc g {i} ^ 2 := by
  obtain ⟨i0, _, hi0⟩ :=
    Finset.exists_max_image Finset.univ (fun i : ι => fc g {i} ^ 2) Finset.univ_nonempty
  refine ⟨i0, le_antisymm ?_ (fc_singleton_sq_le_maxL1 g i0)⟩
  unfold maxL1
  exact (Finset.fold_max_le _).mpr ⟨sq_nonneg _, fun j hj => hi0 j hj⟩

/-- `maxL1 g ≤ w_1(g)`. -/
theorem maxL1_le_W1 (g : (ι → Bool) → ℝ) : maxL1 g ≤ W1 g := by
  unfold maxL1 W1
  exact (Finset.fold_max_le _).mpr
    ⟨Finset.sum_nonneg fun i _ => sq_nonneg _,
      fun i hi => Finset.single_le_sum (f := fun j : ι => fc g {j} ^ 2) (fun j _ => sq_nonneg _) hi⟩

/-- On a cube supporting a balanced Boolean function, the coordinate set `ι` is nonempty. -/
theorem nonempty_of_isBoolean_balanced {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) :
    Nonempty ι := by
  by_contra hne
  have : IsEmpty ι := not_nonempty_iff.mp hne
  have hE : E f = f default := by
    simp only [E, Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  rcases hB default with h1 | h1 <;> rw [hE, h1] at hbal <;> norm_num at hbal

/-! ## Equality-case characterization (`(M)` Proposition 10.10, l. 3790–3797) -/

/-- `(M)` Lemma 10.6 bullet 1 (l. 3422): for balanced Boolean `f` and `ρ ∈ (0, 1)`,
`|T_ρ f(x)| < 1` for all `x`.

Proof plan: since `E f = 0` and `f` takes values in `{±1}`, `f` takes both values `1` and `-1`.
For `ρ ∈ (0, 1)`, every kernel weight `∏_i kfac ρ (x i) (y i)` is strictly positive and their sum is `1`,
so the convex combination `T_ρ f(x)` lies strictly between `-1` and `1`. -/
theorem abs_T_lt_one {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (x : ι → Bool) :
    |T ρ f x| < 1 := by
  have hk_pos : ∀ a b : Bool, 0 < kfac ρ a b := by
    intro a b
    unfold kfac
    split_ifs <;> linarith [hρ.1, hρ.2]
  have hK_pos : ∀ y : ι → Bool, 0 < ∏ i, kfac ρ (x i) (y i) :=
    fun y => Finset.prod_pos fun i _ => hk_pos _ _
  have hex_neg : ∃ y, f y = -1 := by
    by_contra! h
    have hf1 : f = fun _ => (1 : ℝ) := by
      funext y
      rcases hB y with h1 | h1
      · exact h1
      · exact absurd h1 (h y)
    rw [hf1, E_const] at hbal
    norm_num at hbal
  have hex_pos : ∃ y, f y = 1 := by
    by_contra! h
    have hfm1 : f = fun _ => (-1 : ℝ) := by
      funext y
      rcases hB y with h1 | h1
      · exact absurd h1 (h y)
      · exact h1
    rw [hfm1, E_const] at hbal
    norm_num at hbal
  obtain ⟨y_neg, hy_neg⟩ := hex_neg
  obtain ⟨y_pos, hy_pos⟩ := hex_pos
  have hle1 : ∀ y : ι → Bool,
      (∏ i, kfac ρ (x i) (y i)) * f y ≤ ∏ i, kfac ρ (x i) (y i) := by
    intro y
    have hfy : f y ≤ 1 := by rcases hB y with h1 | h1 <;> linarith
    nlinarith [hK_pos y]
  have hge1 : ∀ y : ι → Bool,
      -(∏ i, kfac ρ (x i) (y i)) ≤ (∏ i, kfac ρ (x i) (y i)) * f y := by
    intro y
    have hfy : -1 ≤ f y := by rcases hB y with h1 | h1 <;> linarith
    nlinarith [hK_pos y]
  have hhi : T ρ f x < 1 := by
    unfold T
    rw [← kernel_sum_one ρ x]
    refine Finset.sum_lt_sum (fun y _ => hle1 y) ⟨y_neg, Finset.mem_univ _, ?_⟩
    rw [hy_neg]
    linarith [hK_pos y_neg]
  have hlo : -1 < T ρ f x := by
    unfold T
    rw [← kernel_sum_one ρ x, ← Finset.sum_neg_distrib]
    refine Finset.sum_lt_sum (fun y _ => hge1 y) ⟨y_pos, Finset.mem_univ _, ?_⟩
    rw [hy_pos]
    linarith [hK_pos y_pos]
  exact abs_lt.mpr ⟨hlo, hhi⟩

/-- `(M)` Proposition 10.10 equality case (l. 3790–3797): if `f` is balanced and Boolean,
`0 < ρ < 1`, and `|T_ρ f(x)| = ρ` for every `x`, then `f` is a dictator `±x_j`.

Proof plan: by Parseval, `∑_{k ≥ 1} W_k(f) = 1` (since `f̂(∅) = E f = 0`) and
`∑_{k ≥ 1} ρ^{2k} W_k(f) = E[(T_ρ f)^2] = ρ^2`, hence `∑_{k ≥ 2} (ρ^2 - ρ^{2k}) W_k(f) = 0`.
Since `0 < ρ < 1`, `W_k(f) = 0` for all `k ≥ 2`, so `f = ∑_i c_i x_i` with `∑_i c_i^2 = 1`.
Then `secD i f x = c_i` is constant and takes values in `{-1, 0, 1}`, so `c_{i_*} = ±1`
for some `i_*` and `f = ±x_{i_*}` by `eq_sgn_of_fc_singleton_eq_one`. -/
theorem isDictator_of_abs_T_eq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hd : ∀ x, |T ρ f x| = ρ) :
    IsDictator f := by
  have hsq_pt : ∀ x, T ρ f x ^ 2 = ρ ^ 2 := fun x => by
    rw [← sq_abs (T ρ f x), hd x]
  have hET2 : E (fun x => T ρ f x ^ 2) = ρ ^ 2 := by
    simp only [hsq_pt, E_const]
  have hET2_fc : E (fun x => T ρ f x ^ 2) = ∑ S : Finset ι, (ρ ^ 2) ^ S.card * fc f S ^ 2 := by
    have h1 := plancherel (T ρ f) (T ρ f)
    simp only [← sq] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fc_T, mul_pow, pow_right_comm]
  have hfc0 : fc f ∅ = 0 := by rw [fc_empty, hbal]
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ.1
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2]
  have hterm_nn : ∀ S ∈ (Finset.univ : Finset (Finset ι)),
      0 ≤ (ρ ^ 2 - (ρ ^ 2) ^ S.card) * fc f S ^ 2 := by
    intro S _
    by_cases h0 : S = ∅
    · subst h0; simp [hfc0]
    · have h1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have hpow : (ρ ^ 2) ^ S.card ≤ (ρ ^ 2) ^ 1 :=
        pow_le_pow_of_le_one hρ2_pos.le hρ2_lt.le h1
      rw [pow_one] at hpow
      exact mul_nonneg (sub_nonneg.mpr hpow) (sq_nonneg _)
  have hsum_zero : ∑ S : Finset ι, (ρ ^ 2 - (ρ ^ 2) ^ S.card) * fc f S ^ 2 = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_fc_sq_of_isBoolean hB, mul_one, ← hET2_fc, hET2, sub_self]
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero
  have hfc_ne1 : ∀ S : Finset ι, S.card ≠ 1 → fc f S = 0 := by
    intro S hS
    by_cases h0 : S = ∅
    · subst h0; exact hfc0
    · have h1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have h2 : 2 ≤ S.card := by omega
      have hpow : (ρ ^ 2) ^ S.card < (ρ ^ 2) ^ 1 :=
        pow_lt_pow_right_of_lt_one₀ hρ2_pos hρ2_lt (by omega)
      rw [pow_one] at hpow
      have htz := hterm_zero S (Finset.mem_univ S)
      have hsq0 : fc f S ^ 2 = 0 := by
        rcases mul_eq_zero.mp htz with hsub | hsq
        · linarith
        · exact hsq
      exact sq_eq_zero_iff.mp hsq0
  have hsecD_const : ∀ (i : ι) (x : ι → Bool), secD i f x = fc f {i} := by
    intro i x
    rw [secD_eq_sgn_mul_partialD, fourier_expansion (partialD i f) x]
    have hsum_single : (∑ S : Finset ι, fc (partialD i f) S * chi S x) =
        fc (partialD i f) {i} * chi {i} x := by
      refine Finset.sum_eq_single ({i} : Finset ι) (fun S _ hSne => ?_)
        (fun h => absurd (Finset.mem_univ _) h)
      rw [fc_partialD]
      split_ifs with hi
      · have hcard : S.card ≠ 1 := by
          intro hc1
          obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc1
          simp only [Finset.mem_singleton] at hi
          subst hi
          exact hSne rfl
        rw [hfc_ne1 S hcard, zero_mul]
      · exact zero_mul _
    rw [hsum_single, fc_partialD, if_pos (Finset.mem_singleton_self i), chi_singleton]
    have hs : sgn (x i) * sgn (x i) = 1 := by cases x i <;> simp [sgn]
    calc sgn (x i) * (fc f {i} * sgn (x i)) = fc f {i} * (sgn (x i) * sgn (x i)) := by ring
      _ = fc f {i} := by rw [hs, mul_one]
  have hex_S : ∃ S : Finset ι, fc f S ≠ 0 := by
    by_contra! hall
    have h1 := sum_fc_sq_of_isBoolean hB
    simp [hall] at h1
  obtain ⟨S, hS_nz⟩ := hex_S
  have hScard1 : S.card = 1 := by
    by_contra hc
    exact hS_nz (hfc_ne1 S hc)
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hScard1
  have hsec_val : fc f {i} = 1 ∨ fc f {i} = -1 := by
    have h := (hsecD_const i (fun _ => true)).symm
    unfold secD at h
    rcases hB (Function.update (fun _ => true) i true) with h1 | h1 <;>
      rcases hB (Function.update (fun _ => true) i false) with h2 | h2
    · exfalso; apply hS_nz; rw [h, h1, h2]; ring
    · left; rw [h, h1, h2]; ring
    · right; rw [h, h1, h2]; ring
    · exfalso; apply hS_nz; rw [h, h1, h2]; ring
  rcases hsec_val with h1 | hm1
  · exact ⟨i, Or.inl (eq_sgn_of_fc_singleton_eq_one hB h1)⟩
  · refine ⟨i, Or.inr ?_⟩
    have hB_neg : IsBoolean (fun x => -f x) := by
      intro x
      rcases hB x with hx | hx <;> [right; left] <;> linarith
    have hfc_neg : fc (fun x => -f x) {i} = 1 := by
      unfold fc
      have heq : (fun x => -f x * chi {i} x) = fun x => (-1 : ℝ) * (f x * chi {i} x) := by
        funext x; ring
      rw [heq, E_smul]
      change (-1 : ℝ) * fc f {i} = 1
      linarith
    have h := eq_sgn_of_fc_singleton_eq_one hB_neg hfc_neg
    intro x
    linarith [h x]

end QStab.Cont


