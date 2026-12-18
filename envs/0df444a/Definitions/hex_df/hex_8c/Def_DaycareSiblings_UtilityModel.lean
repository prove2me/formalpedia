-- Prove2me | Definitions.hex_df.hex_8c.Def_DaycareSiblings_UtilityModel
-- name    : DaycareSiblings_UtilityModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:34.934837+00:00
-- url     : https://prove2.me/theorems/df8c299d-675c-5ad9-92fb-0e3adcce912b
-- title:
--   The utility model, equation (1), and the trip-chain distance
-- statement:
--   The **child flow utility** is $u_{c,0}=0$ and, for $d\neq0$,
--   $$u_{c,d}=\alpha_{G(c)}+\alpha_d+Z_f'\beta+X_d'(\Pi W_c+\Sigma\nu_f),$$
--   where $\Sigma=\mathrm{diag}(\sigma_{\rm staff},\sigma_{\rm capacity})$ and $W_c$ indicates a child aged two or younger.
--
--   For a two-child family with children $c,c'$:
--   $$u_{f,(d,d')}=V_{f,(d,d')}(\nu_f)+\varepsilon_{f,(d,d')},\qquad V_{f,(d,d')}=u_{c,d}+u_{c',d'}-\kappa\,d_{f,d,d'}-\bar\Gamma_f\,\mathbb 1\{d\ne d',d\ne0,d'\ne0\}.$$
--   Here $\bar\Gamma_f=\gamma_0+\gamma_{\rm employed}\mathbb 1\{\text{mother employed}\}+\gamma_{\rm leave}\mathbb 1\{\text{parental leave}\}$. The **trip-chain distance** $d_{f,d,d'}$ is $0$ if $d=d'=0$, $d_{f,d'}$ if $d=0\ne d'$, $d_{f,d}$ if $d\ne0=d'$, and $\min\{d_{f,d}+d_{d,d'},\,d_{f,d'}+d_{d',d}\}$ if $d,d'\neq0$. Home distances satisfy $d_{f,0}=0$. The child-level comparison term of Assumption 3 is $u_{c,d}-\kappa d_{f,d}$.
--
--   **Formalization Note.** The parameters are arbitrary reals. The paper's normalizations ($\alpha_0=0$, pooled ages four and five, common $\alpha_d$ within kindergartens and within nonlicensed daycares) are restrictions of this parameter space. The shocks enter as a function $\varepsilon:\mathcal D\times\mathcal D\to\mathbb R$.
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Section 5.1, equation (1), p. 14–15

import Mathlib

/-!
# The utility model, equation (1)

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, Section 5.1, pp. 13–15 (PDF 14–16).

Child-level flow utility (p. 14):
`u_{c,d} = α_{G(c)} + α_d + Z_f′β + X_d′(Π W_c + Σ ν_f)` for `d ≠ 0`, `u_{c,0} = 0`,
with `Σ = diag(σ_staff, σ_capacity)`, `Π = (π_staff, π_capacity)′`, `W_c = 𝕀{c aged two or younger}`.

Two-child family (p. 15):
`u_{f,(d,d′)} = u_{c,d} + u_{c′,d′} − κ d_{f,d,d′} − Γ̄_f 𝕀{d ≠ d′, d ≠ 0, d′ ≠ 0} + ε_{f,(d,d′)}`,
`Γ̄_f = γ_0 + γ_employed 𝕀{mother employed} + γ_leave 𝕀{parental leave}`, and the trip-chain distance
`d_{f,d,d′}` below.
-/

namespace DaycareSiblings

/-- The preference parameters `ϑ` (p. 14–15): age effects `α_g`, facility effects `α_d`, household
coefficients `β ∈ ℝ^k`, interactions `Π = (π_staff, π_capacity)`, random-coefficient scales
`Σ = diag(σ_staff, σ_capacity)`, distance coefficient `κ`, and split-cost coefficients
`γ_0, γ_employed, γ_leave`. -/
structure Params (D : Type*) (k : ℕ) where
  αGrade : Fin 6 → ℝ
  αFac : D → ℝ
  β : Fin k → ℝ
  piCoef : Fin 2 → ℝ
  sigma : Fin 2 → ℝ
  κ : ℝ
  γ0 : ℝ
  γEmployed : ℝ
  γLeave : ℝ

/-- Facility-side observables: parental care `0`, the characteristics `X_d ∈ ℝ²` (log staff, log
capacity, standardized) and the facility-to-facility distances `d_{d,d′}` (km). -/
structure Environment (D : Type*) where
  parental : D
  X : D → Fin 2 → ℝ
  facDist : D → D → ℝ

/-- Household observables: `Z_f ∈ ℝ^k`, the indicators "mother employed" and "parental leave", and
the home-to-facility distances `d_{f,d}` (km) with `d_{f,0} = 0` (parental care involves no
commuting, p. 14). -/
structure Household (D : Type*) (k : ℕ) (E : Environment D) where
  Z : Fin k → ℝ
  motherEmployed : Bool
  parentalLeave : Bool
  homeDist : D → ℝ
  homeDist_parental : homeDist E.parental = 0

/-- Child observables: grade `G(c)`, the indicator `W_c` of being aged two or younger, and the
current assignment `D̄(c)` (its outside option). -/
structure Child (D : Type*) where
  grade : Fin 6
  infant : Bool
  current : D

/-- `W_c = 𝕀{child c is aged two or younger}`. -/
def Child.W {D : Type*} (ch : Child D) : ℝ := if ch.infant then 1 else 0

/-- A two-child family `f` with children `c` (`child₁`) and `c′` (`child₂`). -/
structure TwoChildFamily (D : Type*) (k : ℕ) (E : Environment D) where
  hh : Household D k E
  child₁ : Child D
  child₂ : Child D

variable {D : Type*} [DecidableEq D] {k : ℕ}

/-- The **child flow utility** `u_{c,d}(ν)` (p. 14): `0` for parental care, otherwise
`α_{G(c)} + α_d + Z_f′β + X_d′(Π W_c + Σ ν)` with `Σ = diag(σ)`. -/
noncomputable def childUtility (θ : Params D k) (E : Environment D) (hh : Household D k E)
    (ch : Child D) (d : D) (ν : Fin 2 → ℝ) : ℝ :=
  if d = E.parental then 0 else
    θ.αGrade ch.grade + θ.αFac d + ∑ i, hh.Z i * θ.β i +
      ∑ i, E.X d i * (θ.piCoef i * ch.W + θ.sigma i * ν i)

/-- The **trip-chain distance** `d_{f,d,d′}` (p. 15): `0` if `d = d′ = 0`; `d_{f,d′}` if `d = 0 ≠ d′`;
`d_{f,d}` if `d ≠ 0 = d′`; `min{d_{f,d} + d_{d,d′}, d_{f,d′} + d_{d′,d}}` if `d, d′ ≠ 0`.
Here `homeDist = d_{f,·}`, `facDist = d_{·,·}` and `parental = 0`. -/
noncomputable def tripChain (homeDist : D → ℝ) (facDist : D → D → ℝ) (parental : D) (d d' : D) : ℝ :=
  if d = parental then (if d' = parental then 0 else homeDist d')
  else if d' = parental then homeDist d
  else min (homeDist d + facDist d d') (homeDist d' + facDist d' d)

/-- The split-assignment cost `Γ̄_f = γ_0 + γ_employed 𝕀{mother employed} + γ_leave 𝕀{parental leave}`
(p. 15). -/
noncomputable def splitCost {E : Environment D} (θ : Params D k) (hh : Household D k E) : ℝ :=
  θ.γ0 + θ.γEmployed * (if hh.motherEmployed then 1 else 0) +
    θ.γLeave * (if hh.parentalLeave then 1 else 0)

/-- The **systematic utility** `V_{f,(d,d′)}(ν)` of a two-child family, equation (1) (p. 15):
`u_{c,d} + u_{c′,d′} − κ d_{f,d,d′} − Γ̄_f 𝕀{d ≠ d′, d ≠ 0, d′ ≠ 0}`. -/
noncomputable def systematicUtility2 (θ : Params D k) (E : Environment D) (fam : TwoChildFamily D k E)
    (ν : Fin 2 → ℝ) (δ : D × D) : ℝ :=
  childUtility θ E fam.hh fam.child₁ δ.1 ν + childUtility θ E fam.hh fam.child₂ δ.2 ν
    - θ.κ * tripChain fam.hh.homeDist E.facDist E.parental δ.1 δ.2
    - splitCost θ fam.hh *
        (if δ.1 ≠ δ.2 ∧ δ.1 ≠ E.parental ∧ δ.2 ≠ E.parental then 1 else 0)

/-- The **family utility** `u_{f,(d,d′)} = V_{f,(d,d′)}(ν) + ε_{f,(d,d′)}` of a two-child family,
equation (1), given the random coefficient `ν` and the tuple shocks `ε : D × D → ℝ`. -/
noncomputable def familyUtility2 (θ : Params D k) (E : Environment D) (fam : TwoChildFamily D k E)
    (ν : Fin 2 → ℝ) (ε : D × D → ℝ) (δ : D × D) : ℝ :=
  systematicUtility2 θ E fam ν δ + ε δ

/-- The child-level comparison term `u_{c,d} − κ d_{f,d}` of Assumption 3 and Section 6.3 (p. 22). -/
noncomputable def childNetUtility (θ : Params D k) (E : Environment D) (hh : Household D k E)
    (ch : Child D) (ν : Fin 2 → ℝ) (d : D) : ℝ :=
  childUtility θ E hh ch d ν - θ.κ * hh.homeDist d

end DaycareSiblings


