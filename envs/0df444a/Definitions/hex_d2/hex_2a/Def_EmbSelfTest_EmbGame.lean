-- Prove2me | Definitions.hex_d2.hex_2a.Def_EmbSelfTest_EmbGame
-- name    : EmbSelfTest_EmbGame
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:08.446311+00:00
-- url     : https://prove2.me/theorems/d22a2249-7af1-523b-9da5-4012a9917491
-- title:
--   Feige's game, the tilted CHSH variant and the embezzlement game G_emb (Definitions 3.1, 3.4, 3.8)
-- statement:
--   Answers $\{0,1,\perp\}$.
--   - **Feige's game** $G_F$: $X_F=Y_F=\{0,1\}$, $A_F=B_F=\{0,1,\perp\}$, $\pi(x,y)=\tfrac14$, and $V_F(a,b,x,y)=1$ if $(a,b)=(\perp,x)$ or $(a,b)=(y,\perp)$, else $0$.
--   - **Tilted CHSH variant** $G_{tCHSH}(\alpha)$: all sets $\{0,1\}$, $\pi(x,y)=\tfrac14$, $V(a,b\mid x,y)=(-1)^{a\oplus b-xy}-\delta_{x=y=0}\,\beta(-1)^b$, where $\alpha\in(0,1]$ and $\beta\in[0,2)$ are related by an angle $\varphi\in(0,\pi/4]$ with $\sin2\varphi=\sqrt{4-\beta^2}/\sqrt{4+\beta^2}$ and $\alpha=\tan\varphi$. For $\alpha=1/\sqrt2$: $\beta=2/\sqrt{17}$.
--   - **The game $G_{emb}$**: $X_{emb}=Y_{emb}=\{(0,F),(1,F),(0,tCHSH),(1,tCHSH)\}$, $A_{emb}=B_{emb}=\{0,1,\perp\}$; three parts of probability $\tfrac13$ each: (a) questions $(x,F),(y,F)$ (each pair with probability $\tfrac1{12}$), scored by $V_F$; (b) questions $(x,tCHSH),(y,tCHSH)$ (each $\tfrac1{12}$), scored by $\tilde V(a,b\mid x,y)=V_{tCHSH(1/\sqrt2)}(a,b\mid x,y)$ if $a,b\in\{0,1\}$ and $-2$ if $a=\perp$ or $b=\perp$; (c) Alice gets $(0,F)$ and Bob $(0,tCHSH)$ (probability $\tfrac13$), score $1$ if both or neither answer $0$, else $0$.
--
--   **Formalization Note** $\{0,1,\perp\}$ is `Option (Fin 2)` with `none` $=\perp$; the questions of $G_{emb}$ are `Fin 2 × Sub`, `Sub = {F, tCHSH}`. $(-1)^{a\oplus b-xy}=(-1)^{a+b+xy}$. The tilted CHSH game is defined for a parameter $\beta$ (`tchshGame β`) and used at $\beta=2/\sqrt{17}$ (`tchshHalf`); the $\alpha$–$\beta$ relation is recorded in the docstring ($\tan\varphi=1/\sqrt2$ gives $\sin2\varphi=2\sqrt2/3=\sqrt{4-\beta^2}/\sqrt{4+\beta^2}$ iff $\beta=2/\sqrt{17}$). The score of $G_{emb}$ on question pairs of probability $0$ is set to $0$; it does not enter any expected score.
-- source:
--   Connor Paddock, Simon Schmidt, A commuting operator self-test for exact entanglement embezzlement, arXiv:2609.38083v2, Definition 3.1 p. 12, Definition 3.4 p. 13, Definition 3.8 p. 16

import Mathlib
import Definitions.hex_f2.hex_03.Def_EmbSelfTest_Games

/-!
Feige's game `G_F`, the tilted CHSH variant `G_tCHSH(α)` and Coladangelo's embezzlement game
`G_emb` (Paddock–Schmidt, arXiv:2609.38083v2, Definition 3.1 p. 12, Definition 3.4 p. 13,
Definition 3.8 p. 16).

Conventions.
* The answer set `{0, 1, ⊥}` is `Ans = Option (Fin 2)`: `some 0`, `some 1` are the bits and
  `none` is `⊥`.
* The question set `{(0, F), (1, F), (0, tCHSH), (1, tCHSH)}` of `G_emb` is `EQ = Fin 2 × Sub`
  with `Sub = {F, tCHSH}`; so `|X_emb| = |Y_emb| = 4` and `|A_emb| = |B_emb| = 3`.
* `(-1)^{a ⊕ b - xy}` (integer exponent in `{-1, 0, 1}`) equals `(-1)^{a + b + xy}` with a
  natural-number exponent.
-/

namespace EmbSelfTest

/-- The answer set `{0, 1, ⊥}`: `some i` is the bit `i`, `none` is `⊥`. -/
abbrev Ans := Option (Fin 2)

/-- The two subgames of `G_emb`: Feige's game `F` and the tilted CHSH game `tCHSH`. -/
inductive Sub
  | F
  | tCHSH
  deriving DecidableEq

instance : Fintype Sub := ⟨{Sub.F, Sub.tCHSH}, fun s => by cases s <;> simp⟩

/-- The question set `X_emb = Y_emb = {(0, F), (1, F), (0, tCHSH), (1, tCHSH)}`. -/
abbrev EQ := Fin 2 × Sub

/-- Feige's predicate (Definition 3.1): `V_F(a, b, x, y) = 1` if `(a, b) = (⊥, x)` or
`(a, b) = (y, ⊥)` (questions read as bits in `{0, 1} ⊂ {0, 1, ⊥}`), and `0` otherwise. -/
def feigeV (a b : Ans) (x y : Fin 2) : ℝ :=
  if (a = none ∧ b = some x) ∨ (a = some y ∧ b = none) then 1 else 0

/-- Feige's game `G_F` (Definition 3.1, p. 12): `X_F = Y_F = {0, 1}`, `A_F = B_F = {0, 1, ⊥}`,
uniform questions `π(x, y) = 1/4`, predicate `V_F`. -/
noncomputable def feigeGame : Game (Fin 2) (Fin 2) Ans Ans where
  μ := fun _ _ => 1 / 4
  μ_nonneg := fun _ _ => by norm_num
  μ_sum := by simp; norm_num
  V := feigeV

/-- The score of the tilted CHSH variant (Definition 3.4):
`V(a, b | x, y) = (-1)^{a ⊕ b - xy} - δ_{x = y = 0} β (-1)^b`. -/
noncomputable def tchshV (β : ℝ) (a b x y : Fin 2) : ℝ :=
  (-1 : ℝ) ^ (a.val + b.val + x.val * y.val) - (if x = 0 ∧ y = 0 then β * (-1 : ℝ) ^ b.val else 0)

/-- The tilted CHSH variant `G_tCHSH` with tilt parameter `β` (Definition 3.4, p. 13): all
question and answer sets `{0, 1}`, uniform questions `π(x, y) = 1/4`, score `tchshV β`. In the
paper the game is indexed by `α ∈ (0, 1]`, related to `β ∈ [0, 2)` by an angle
`φ ∈ (0, π/4]` with `sin 2φ = √(4 - β²)/√(4 + β²)` and `α = tan φ`. -/
noncomputable def tchshGame (β : ℝ) : Game (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  μ := fun _ _ => 1 / 4
  μ_nonneg := fun _ _ => by norm_num
  μ_sum := by simp; norm_num
  V := tchshV β

/-- The tilt `β = 2/√17` of `G_tCHSH(1/√2)` (p. 13): for `α = tan φ = 1/√2`,
`sin 2φ = 2 tan φ/(1 + tan² φ) = 2√2/3 = √(4 - β²)/√(4 + β²)` exactly when `β = 2/√17`. -/
noncomputable def tchshBeta : ℝ := 2 / Real.sqrt 17

/-- `G_tCHSH(1/√2)`, the tilted CHSH variant with `β = 2/√17` (p. 13). -/
noncomputable def tchshHalf : Game (Fin 2) (Fin 2) (Fin 2) (Fin 2) := tchshGame tchshBeta

/-- The question distribution of `G_emb` (Definition 3.8): the three parts (a), (b), (c) have
probability `1/3` each, so `µ((x, F), (y, F)) = 1/12`, `µ((x, tCHSH), (y, tCHSH)) = 1/12`,
`µ((0, F), (0, tCHSH)) = 1/3`, and `µ = 0` on every other pair. -/
noncomputable def embMu (q r : EQ) : ℝ :=
  match q.2, r.2 with
  | .F, .F => 1 / 12
  | .tCHSH, .tCHSH => 1 / 12
  | .F, .tCHSH => if q.1 = 0 ∧ r.1 = 0 then 1 / 3 else 0
  | .tCHSH, .F => 0

/-- The score of `G_emb` (Definition 3.8): (a) `V_F` on Feige pairs; (b) on tilted CHSH pairs
`Ṽ(a, b | x, y) = V_tCHSH(1/√2)(a, b | x, y)` if `a, b ∈ {0, 1}` and `-2` if `a = ⊥` or
`b = ⊥`; (c) on `((0, F), (0, tCHSH))` score `1` if both or neither answer `0`, else `0`. On the
pairs of probability `0` the score is set to `0` (it does not enter the expected score). -/
noncomputable def embV (a b : Ans) (q r : EQ) : ℝ :=
  match q.2, r.2 with
  | .F, .F => feigeV a b q.1 r.1
  | .tCHSH, .tCHSH =>
    match a, b with
    | some a', some b' => tchshV tchshBeta a' b' q.1 r.1
    | _, _ => -2
  | .F, .tCHSH =>
    if q.1 = 0 ∧ r.1 = 0 then (if (a = some 0 ↔ b = some 0) then 1 else 0) else 0
  | .tCHSH, .F => 0

/-- Coladangelo's embezzlement game `G_emb` in the version of Definition 3.8 (p. 16). -/
noncomputable def embGame : Game EQ EQ Ans Ans where
  μ := embMu
  μ_nonneg := by
    intro q r
    rcases q with ⟨x, _ | _⟩ <;> rcases r with ⟨y, _ | _⟩ <;> simp only [embMu] <;>
      (try split_ifs) <;> norm_num
  μ_sum := by
    have h : (Finset.univ : Finset Sub) = {Sub.F, Sub.tCHSH} := rfl
    simp only [Fintype.sum_prod_type, h]
    simp [Fin.sum_univ_two, embMu]
    norm_num
  V := embV

end EmbSelfTest


