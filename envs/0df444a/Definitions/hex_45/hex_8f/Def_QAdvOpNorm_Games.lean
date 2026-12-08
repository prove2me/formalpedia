-- Prove2me | Definitions.hex_45.hex_8f.Def_QAdvOpNorm_Games
-- name    : QAdvOpNorm_Games
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:25.062717+00:00
-- url     : https://prove2.me/theorems/458f073b-7c57-5a92-8121-9d94d4416dce
-- title:
--   The PRG game, Yao's box, the OWF game and the permutation inversion game as purified games
-- statement:
--   - **PRG** (Def. 5.1, decision, QROM $[N]\to[M]$): coins $b,x,y$; challenge $H(x)$ if $b=0$, $y$ if $b=1$; Query $=H$; win iff the output bit equals $b$ ($T_{\mathrm{Sample}}=1$, $T_{\mathrm{Verify}}=0$).
--   - **Yao's box** (Def. 5.5, decision, $H:[N]\to\{0,1\}$): challenge $x$; $\mathrm{Query}^H(x,x')=H(x')$ for $x'\ne x$ and $1$ for $x'=x$; win iff $b=H(x)$ ($T_{\mathrm{Sample}}=0$, $T_{\mathrm{Verify}}=1$).
--   - **OWF** (Def. 5.9, search, $[N]\to[M]$): challenge $y=H(x)$; Query $=H$; win iff the output $x'\in[N]$ has $H(x')=y$ (⊥ loses) ($T_{\mathrm{Sample}}=T_{\mathrm{Verify}}=1$).
--   - **Permutation inversion** (Def. 5.13, search, $H\in S_N$): challenge $y\in[N]$; Query $=H$; win iff $H(x)=y$ ($T_{\mathrm{Sample}}=0$, $T_{\mathrm{Verify}}=1$).
--
--   **Formalization Note** Coins are uniform superpositions in the challenger register; an oracle value is written into a register by a phase query on the uniform superposition followed by the inverse QFT (the standard query in phase form). The printed operators $E^H_{PRG}=\frac12(B_{img}-B_{unif})$, $E^H_{YB}$, $E^H_{OWF}$, $E^H_{PermInv}$ are the Theorem 3.3 operators of these games.
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Definitions 5.1, 5.5, 5.9, 5.13, pp. 24–28

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix

/-!
The PRG game (Definition 5.1, p. 24), Yao's box (Definition 5.5, p. 26), the OWF game
(Definition 5.9, p. 27) and the permutation inversion game (Definition 5.13, p. 28) of Hhan, Jo,
Liu, arXiv:2609.37467v1, as purified games (`QAdvOpNorm.Game`).

Conventions. Sampling coins are purified as uniform superpositions in the challenger register.
Oracle values are written into a register with one phase query: the register starts in the uniform
superposition `M^{−1/2} Σ_u |u⟩`, the phase query `(x, u)` turns it into
`M^{−1/2} Σ_u ω_M^{u H(x)} |u⟩`, and the inverse Fourier transform `dftInv` maps this to
`|H(x)⟩` (the standard query `|x⟩|0⟩ ↦ |x⟩|H(x)⟩` in phase form, Lemma 2.1). The adversary's
`Query` register is a pair `(x′, u)` queried in phase form.
-/

namespace QAdvOpNorm

/-- The inverse quantum Fourier transform on `Z_m`: `⟨v| F† |u⟩ = m^{−1/2} ω_m^{−uv}`, so that
`F† (m^{−1/2} Σ_u ω_m^{uv} |u⟩) = |v⟩`. -/
noncomputable def dftInv (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  fun v u => ((Real.sqrt (m : ℝ))⁻¹ : ℂ) * star (omega m ((u : ℕ) * (v : ℕ)))

/-- The PRG game `G_PRG` (Definition 5.1, p. 24), a decision game in the QROM with
`H : [N] → [M]`. Challenger register `(b, x, y) ∈ {0,1} × [N] × [M]` (uniform coins); public
register `(challenge, answer bit b′, Query register (x′, u))`.
`Sample^H` outputs `H(x)` if `b = 0` and `y` if `b = 1` (one query); `Query^H(·, x′) = H(x′)`;
`Verify` accepts iff `b′ = b` (no query). -/
noncomputable def prg (N M : ℕ) (hN : 0 < N) (hM : 0 < M) : Game (qromSpace N M hN hM) where
  kind := .decision
  C := Fin 2 × Fin N × Fin M
  Pub := Fin M × Fin 2 × (Fin N × Fin M)
  init := fun r => unifAmp (Fin 2 × Fin N × Fin M) * unifAmp (Fin M) *
    (if r.2.2.1 = 0 ∧ r.2.2.2 = (⟨0, hN⟩, ⟨0, hM⟩) then 1 else 0)
  TS := 1
  TV := 0
  sample :=
    { U := fun i => if i = 0 then
          Matrix.diagonal fun r => if r.1.1 = 1 then omega M ((r.2.1 : ℕ) * (r.1.2.2 : ℕ)) else 1
        else fun r c => if r.1 = c.1 ∧ r.2.2 = c.2.2 then dftInv M r.2.1 c.2.1 else 0
      q := fun _ r => (r.1.2.1, if r.1.1 = 0 then r.2.1 else ⟨0, hM⟩) }
  iface := { U := fun _ => 1, q := fun _ r => r.2.2.2 }
  verify := { U := fun _ => 1, q := fun _ _ => (⟨0, hN⟩, ⟨0, hM⟩) }
  win := fun r => decide (r.1.1 = r.2.2.1)

/-- Yao's box `G_YB` (Definition 5.5, p. 26), a decision game in the QROM with
`H : [N] → {0, 1}` (`M = 2`). Challenger register `(x, scratch)`, `x ∈ [N]` uniform; public register
`(challenge x, answer bit b, Query register (x′, u))`. `Sample^H(x) = x` (no query);
`Query^H(x, x′) = H(x′)` for `x′ ≠ x` and `Query^H(x, x) = 1` (phase `(−1)^u`, no query);
`Verify^H(x, b)` accepts iff `b = H(x)` (one query). -/
noncomputable def yaoBox (N : ℕ) (hN : 0 < N) : Game (qromSpace N 2 hN two_pos) where
  kind := .decision
  C := Fin N × Fin 2
  Pub := Fin N × Fin 2 × (Fin N × Fin 2)
  init := fun r => unifAmp (Fin N) * unifAmp (Fin 2) *
    (if r.2.1 = r.1.1 ∧ r.2.2.1 = 0 ∧ r.2.2.2 = (⟨0, hN⟩, 0) then 1 else 0)
  TS := 0
  TV := 1
  sample := { U := fun _ => 1, q := fun _ _ => (⟨0, hN⟩, (0 : Fin 2)) }
  iface :=
    { U := fun i => if i = 0 then
          Matrix.diagonal fun r => if r.2.2.2.1 = r.1.1 ∧ r.2.2.2.2 = 1 then -1 else 1
        else 1
      q := fun _ r => if r.2.2.2.1 = r.1.1 then (r.2.2.2.1, (0 : Fin 2)) else r.2.2.2 }
  verify :=
    { U := fun i => if i = 0 then 1
        else fun r c => if r.1.1 = c.1.1 ∧ r.2 = c.2 then dftInv 2 r.1.2 c.1.2 else 0
      q := fun _ r => (r.1.1, r.1.2) }
  win := fun r => decide (r.1.2 = r.2.2.1)

/-- The OWF game `G_OWF` (Definition 5.9, p. 27), a search game in the QROM with
`H : [N] → [M]`. Challenger register `(x, y, scratch)`, `x ∈ [N]` uniform; public register
`(challenge y, answer x′ ∈ [N] ∪ {⊥}, Query register (x′, u))`. `Sample^H(x)` outputs and retains
`y = H(x)` (one query); `Query^H = H`; `Verify^H((x, y), x′)` accepts iff `x′ ∈ [N]` and
`y = H(x′)` (one query). -/
noncomputable def owf (N M : ℕ) (hN : 0 < N) (hM : 0 < M) : Game (qromSpace N M hN hM) where
  kind := .search
  C := Fin N × Fin M × Fin M
  Pub := Fin M × Option (Fin N) × (Fin N × Fin M)
  init := fun r => unifAmp (Fin N) * unifAmp (Fin M) * unifAmp (Fin M) *
    (if r.2.1 = ⟨0, hM⟩ ∧ r.2.2.1 = none ∧ r.2.2.2 = (⟨0, hN⟩, ⟨0, hM⟩) then 1 else 0)
  TS := 1
  TV := 1
  sample :=
    { U := fun i => if i = 0 then 1
        else (fun r c => if r.1 = c.1 ∧ r.2.2 = c.2.2 ∧ r.2.1 = c.2.1 + c.1.2.1 then 1 else 0) *
          (fun r c => if r.1.1 = c.1.1 ∧ r.1.2.2 = c.1.2.2 ∧ r.2 = c.2 then
            dftInv M r.1.2.1 c.1.2.1 else 0)
      q := fun _ r => (r.1.1, r.1.2.1) }
  iface := { U := fun _ => 1, q := fun _ r => r.2.2.2 }
  verify :=
    { U := fun i => if i = 0 then 1
        else fun r c => if r.1.1 = c.1.1 ∧ r.1.2.1 = c.1.2.1 ∧ r.2 = c.2 then
          dftInv M r.1.2.2 c.1.2.2 else 0
      q := fun _ r => match r.2.2.1 with
        | some x' => (x', r.1.2.2)
        | none => (⟨0, hN⟩, ⟨0, hM⟩) }
  win := fun r => r.2.2.1.isSome && decide (r.1.2.2 = r.1.2.1)

/-- The permutation inversion game `G_PermInv` (Definition 5.13, p. 28), a search game in the
QRPM with `H ∈ S_N`. Challenger register `(y, scratch)`, `y ∈ [N]` uniform; public register
`(challenge y, answer x, Query register (x′, u))`. `Sample^H(y) = y` (no query); `Query^H = H`;
`Verify^H(y, x)` accepts iff `y = H(x)` (one query). -/
noncomputable def permInv (N : ℕ) (hN : 0 < N) : Game (qrpmSpace N hN) where
  kind := .search
  C := Fin N × Fin N
  Pub := Fin N × Fin N × (Fin N × Fin N)
  init := fun r => unifAmp (Fin N) * unifAmp (Fin N) *
    (if r.2.1 = r.1.1 ∧ r.2.2.1 = ⟨0, hN⟩ ∧ r.2.2.2 = (⟨0, hN⟩, ⟨0, hN⟩) then 1 else 0)
  TS := 0
  TV := 1
  sample := { U := fun _ => 1, q := fun _ _ => (⟨0, hN⟩, ⟨0, hN⟩) }
  iface := { U := fun _ => 1, q := fun _ r => r.2.2.2 }
  verify :=
    { U := fun i => if i = 0 then 1
        else fun r c => if r.1.1 = c.1.1 ∧ r.2 = c.2 then dftInv N r.1.2 c.1.2 else 0
      q := fun _ r => (r.2.2.1, r.1.2) }
  win := fun r => decide (r.1.2 = r.1.1)

end QAdvOpNorm


