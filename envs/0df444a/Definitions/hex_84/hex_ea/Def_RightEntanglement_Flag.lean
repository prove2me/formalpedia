-- Prove2me | Definitions.hex_84.hex_ea.Def_RightEntanglement_Flag
-- name    : RightEntanglement_Flag
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:36:37.179116+00:00
-- url     : https://prove2.me/theorems/84ea14e1-40c7-57bf-ba35-663a33fa830f
-- title:
--   Suitable base games, the flagged game $G_{\mathrm{flag}}$, the state $|\psi_c\rangle$ and tracial rigidity
-- statement:
--   Let $G$ be a game with data: $d$, projective measurements $P^q_a$ (Alice) and $Q^r_b$ (Bob, unconjugated: Bob physically measures $\overline{Q^r_b}$) on $\mathbb C^d$, questions $r_x\in Y$, $q_y\in X$, answers $b_x$, $a_y$ and unit vectors $w_x$, $v_y$ ($x,y\in\{0,1\}$). $|\Phi_d\rangle=d^{-1/2}\sum_j|j,j\rangle$.
--
--   $G$ is **suitable at $c$** if $0<c<1$; $(\Phi_d,P,\overline Q)$ wins $G$ with probability one; every finite-dimensional perfect strategy for $G$ with a pure shared state self-tests $\Phi_d$ and the measurements $P$, $\overline Q$ (on the Schmidt supports, up to unitaries and an auxiliary factor); $Q^{r_x}_{b_x}=|w_x\rangle\langle w_x|$, $P^{q_y}_{a_y}=|v_y\rangle\langle v_y|$, and $\langle w_x|v_y\rangle=c(-1)^{xy}$ (58).
--
--   The **flagged game** $G_{\mathrm{flag}}$ adds $\perp$ to every base question and bridge questions $T_0,T_1$ (Alice), $U_0,U_1$ (Bob), with answer sets $\{\pm1\}\sqcup(B\setminus\{b_x\})$ and $\{\pm1\}\sqcup(A\setminus\{a_y\})$. Base pairs: $(\perp,\perp)$ wins, exactly one $\perp$ loses, nonflag answers are tested by $G$. At $(T_x,r_x)$: a sign wins iff $b\in\{\perp,b_x\}$, a nonsign answer wins iff it equals Bob's base answer; $(q_y,U_y)$ symmetrically. At $(T_x,U_y)$: two signs win iff $ab=(-1)^{xy}$, a nonsign answer wins. All other cells are free. Any full-support distribution $\pi'$.
--
--   $|\psi_c\rangle=(c|\perp,\perp\rangle+\sum_j|j,j\rangle)/\sqrt{c^2+d}$ on $\mathbb C|\perp\rangle\oplus\mathbb C^d$ (59).
--
--   **Tracial rigidity** of $G$: for every unital C\*-algebra with a faithful tracial state $\tau$, all POVMs $\{E^q_a\}$, $\{F^r_b\}$ in it winning $G$ with tracial probability one, and every faithful representation on a Hilbert space $H$, there are a Hilbert space $K$ of any dimension and one unitary $U:H\cong\mathbb C^d\otimes K$ with $UE^q_aU^{-1}=P^q_a\otimes I_K$ and $UF^r_bU^{-1}=Q^r_b\otimes I_K$.
--
--   **Formalization Note** The flagged game uses fixed answer types in which an answer outside the question's answer set always loses, the paper's own convention for fixed answer sets in Appendix C; values and perfect strategies on the Schmidt supports are unchanged.
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Appendix C, pp. 23-24, Eqs. (58)-(59); Theorem 16, p. 24

import Definitions.hex_f2.hex_54.Def_RightEntanglement_Tracial
import Definitions.hex_8c.hex_a3.Def_RightEntanglement_HilbertOps
import Definitions.hex_50.hex_5e.Def_RightEntanglement_SelfTest
import Definitions.hex_b0.hex_02.Def_RightEntanglement_FMS

open scoped Matrix

namespace RightEntanglement

/-!
# Suitable base games, the flagged game `G_flag` and the state `ψ_c`

L. Mančinska, arXiv:2610.06512v1, Appendix C, pp. 23-24, Eqs. (58)-(59), and the hypothesis of
Theorem 16 (p. 24).

* `FlagData`: the data of a suitable base game: the dimension `d`, the canonical projective
  measurements `P^q_a` (Alice) and `Q^r_b` (Bob, in the unconjugated picture: Bob physically measures
  `conj Q^r_b`), the distinguished questions `r_x ∈ Y`, `q_y ∈ X`, answers `b_x`, `a_y`, and unit
  vectors `w_x`, `v_y` (`x, y ∈ {0, 1}`).
* `maxEntState d = |Φ_d⟩ = d^{-1/2} ∑_j |j, j⟩`.
* `Suitable G D c` (conditions (i), (ii)): `0 < c < 1`; `(Φ_d, P, conj Q)` is a projective strategy
  winning `G` with probability one; every finite-dimensional perfect strategy for `G` with a pure
  shared state and arbitrary POVMs is, on its Schmidt supports, `Φ_d ⊗ aux` with measurements
  `P ⊗ I_J`, `conj Q ⊗ I_J` (exact self-test, `SelfTest`); `Q^{r_x}_{b_x} = |w_x⟩⟨w_x|`,
  `P^{q_y}_{a_y} = |v_y⟩⟨v_y|` and `⟨w_x|v_y⟩ = c (−1)^{xy}` (58). `r_0 = r_1` and `q_0 = q_1` are
  allowed, and `w_0 ⊥ w_1` is not required. That `G` is pseudo-telepathy (`ω*(G) = 1`, no classical
  perfect strategy) follows: the canonical strategy is perfect, and (ii) with `c < 1` forces `d ≥ 2`,
  so a perfect strategy has Schmidt rank `≥ 2` by the self-test.
* `flagGame G D π'`: questions `X ⊔ {T_0, T_1}` and `Y ⊔ {U_0, U_1}` (`Sum.inr x` is the bridge
  question `T_x`, resp. `U_y`), distribution `π'`. Alice's answers are `Option A ⊕ (ℤˣ ⊕ B)`:
  `inl none = ⊥`, `inl (some a)` a base answer (valid on base questions), `inr (inl s)` a sign and
  `inr (inr b)` a nonsign bridge answer (valid on `T_x` iff `b ≠ b_x`). Bob's answers are symmetric.
  Rules: base pairs `(⊥, ⊥)` win, exactly one `⊥` loses, two nonflag answers are tested by `G`;
  at `(T_x, r_x)` signs win with `b ∈ {⊥, b_x}` and a nonsign answer wins iff it equals Bob's base
  answer; `(q_y, U_y)` symmetrically; at `(T_x, U_y)` two signs win iff `ab = (−1)^{xy}`, a nonsign
  answer wins; all other cells are free.
* `psiC d c = |ψ_c⟩ = (c|⊥,⊥⟩ + ∑_j |j, j⟩)/√(c² + d)` on `H_c = ℂ|⊥⟩ ⊕ ℂ^d` (59).
* `TracialRigid G D`: the self-testing rigidity extends to perfect tracial realizations of `G`: for
  every unital C*-algebra with a faithful tracial state, all POVMs `{E^q_a}`, `{F^r_b}` in it winning
  `G` with tracial probability one and every faithful representation on a Hilbert space `H`, there are
  a Hilbert space `K` (any dimension) and one unitary `U : H ≅ ℂ^d ⊗ K` with
  `U E^q_a U⁻¹ = P^q_a ⊗ I_K` and `U F^r_b U⁻¹ = Q^r_b ⊗ I_K`.

**Formalization Note.** The flagged game uses fixed answer types; an answer outside the
question's answer set always loses. The paper's own convention for fixed answer sets in Appendix C
("By adding answers that always lose if necessary", p. 23) is the same, and it changes neither the
values nor the perfect strategies on their Schmidt supports. In `TracialRigid` Bob's canonical
effects are `Q^r_b` (the unconjugated picture: `p = τ(E F)` with Bob's effects transposed, Section
2.1, and p. 24 "w Bob's unconjugated directions").
-/

/-- The data of a suitable base game (Appendix C (i)-(ii)). -/
structure FlagData (X Y A B : Type) where
  d : ℕ
  P : X → A → Matrix (Fin d) (Fin d) ℂ
  Q : Y → B → Matrix (Fin d) (Fin d) ℂ
  r : Fin 2 → Y
  q : Fin 2 → X
  bsel : Fin 2 → B
  asel : Fin 2 → A
  w : Fin 2 → Fin d → ℂ
  v : Fin 2 → Fin d → ℂ

/-- `|Φ_d⟩ = d^{-1/2} ∑_j |j, j⟩`. -/
noncomputable def maxEntState (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt d)⁻¹ : ℂ) else 0

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- `G` is a suitable base game at `c` with data `D` (Appendix C (i)-(ii), Eq. (58)). -/
def Suitable (G : Game X Y A B) (D : FlagData X Y A B) (c : ℝ) : Prop :=
  0 < c ∧ c < 1 ∧
  (∀ x, IsProjPOVM (D.P x)) ∧ (∀ y, IsProjPOVM (D.Q y)) ∧
  winProbOf G (maxEntState D.d) D.P (fun y b => conjEff (D.Q y b)) = 1 ∧
  (∀ (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) X Y A B), winProb G S = 1 →
    SelfTest S (maxEntState D.d) D.P (fun y b => conjEff (D.Q y b))) ∧
  (∀ x, D.Q (D.r x) (D.bsel x) = ketBra (D.w x)) ∧ (∀ y, D.P (D.q y) (D.asel y) = ketBra (D.v y)) ∧
  (∀ x, IsUnitVec (D.w x)) ∧ (∀ y, IsUnitVec (D.v y)) ∧
  ∀ x y, star (D.w x) ⬝ᵥ D.v y = (c : ℂ) * signC (sxy x y)

variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- Valid answers of Alice in `G_flag`. -/
def validA (D : FlagData X Y A B) : X ⊕ Fin 2 → Option A ⊕ (ℤˣ ⊕ B) → Bool
  | .inl _, .inl _ => true
  | .inr _, .inr (.inl _) => true
  | .inr x, .inr (.inr b) => decide (b ≠ D.bsel x)
  | _, _ => false

/-- Valid answers of Bob in `G_flag`. -/
def validB (D : FlagData X Y A B) : Y ⊕ Fin 2 → Option B ⊕ (ℤˣ ⊕ A) → Bool
  | .inl _, .inl _ => true
  | .inr _, .inr (.inl _) => true
  | .inr y, .inr (.inr a) => decide (a ≠ D.asel y)
  | _, _ => false

/-- The rules of `G_flag` on valid answers. -/
def flagRule (G : Game X Y A B) (D : FlagData X Y A B) :
    X ⊕ Fin 2 → Y ⊕ Fin 2 → Option A ⊕ (ℤˣ ⊕ B) → Option B ⊕ (ℤˣ ⊕ A) → Bool
  | .inl x, .inl y, .inl oa, .inl ob =>
      match oa, ob with
      | none, none => true
      | some a, some b => G.V x y a b
      | _, _ => false
  | .inr x, .inl y, .inr ea, .inl ob =>
      if y = D.r x then
        match ea with
        | .inl _ => decide (ob = none ∨ ob = some (D.bsel x))
        | .inr b' => decide (ob = some b')
      else true
  | .inl x, .inr y, .inl oa, .inr eb =>
      if x = D.q y then
        match eb with
        | .inl _ => decide (oa = none ∨ oa = some (D.asel y))
        | .inr a' => decide (oa = some a')
      else true
  | .inr x, .inr y, .inr ea, .inr eb =>
      match ea, eb with
      | .inl s, .inl t => decide (s * t = sxy x y)
      | _, _ => true
  | _, _, _, _ => false

/-- The flagged game `G_flag` with question distribution `π'` (Appendix C). -/
def flagGame (G : Game X Y A B) (D : FlagData X Y A B) (π' : X ⊕ Fin 2 → Y ⊕ Fin 2 → ℝ) :
    Game (X ⊕ Fin 2) (Y ⊕ Fin 2) (Option A ⊕ (ℤˣ ⊕ B)) (Option B ⊕ (ℤˣ ⊕ A)) where
  π := π'
  V q r a b := validA D q a && validB D r b && flagRule G D q r a b

/-- `|ψ_c⟩ = (c|⊥,⊥⟩ + ∑_j |j, j⟩)/√(c² + d)` on `H_c = ℂ|⊥⟩ ⊕ ℂ^d` (59). -/
noncomputable def psiC (d : ℕ) (c : ℝ) : Option (Fin d) × Option (Fin d) → ℂ := fun p =>
  match p with
  | (none, none) => ((c / Real.sqrt (c ^ 2 + d) : ℝ) : ℂ)
  | (some j, some j') => if j = j' then ((1 / Real.sqrt (c ^ 2 + d) : ℝ) : ℂ) else 0
  | _ => 0

/-- The tracial-rigidity hypothesis of Theorem 16. -/
def TracialRigid (G : Game X Y A B) (D : FlagData X Y A B) : Prop :=
  ∀ (𝔄 : Type) [CStarAlgebra 𝔄] (τ : 𝔄 →ₗ[ℂ] ℂ) (E : X → A → 𝔄) (F : Y → B → 𝔄),
    IsTracialState τ → IsFaithfulState τ → (∀ x, IsPOVMIn (E x)) → (∀ y, IsPOVMIn (F y)) →
    tracialWinOf G τ E F = 1 →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ρ : 𝔄 →⋆ₐ[ℂ] (H →L[ℂ] H)), Function.Injective ρ →
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (U : H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin D.d => K)),
        (∀ x a, IntertwinesAmpl U (ρ (E x a)) (D.P x a)) ∧
        (∀ y b, IntertwinesAmpl U (ρ (F y b)) (D.Q y b))

end RightEntanglement


