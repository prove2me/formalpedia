-- Prove2me | Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore
-- name    : FluidGreedyMatching_CliqueBomb_FLCore
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:28:47.899342+00:00
-- url     : https://prove2.me/theorems/9767de90-f61d-47be-95f6-38fe3667bc67
-- title:
--   Fluid-limit proof vocabulary for MRG on the clique Double-Bomb
-- statement:
--   Shared vocabulary for a fully discrete proof of the fluid limit of MRG on the clique Double-Bomb $S^K_n(1)$.
--
--   1. **Expectation under a PMF.** For a probability mass function $\mu$ on a finite type and $f$ real-valued, $\mathbb E_\mu f=\sum_x \mu(x)f(x)$ (a finite sum). Basic rules (point mass, bind, map, linearity, monotonicity) are included as helper lemmas.
--   2. **Iterated law.** For a Markov kernel $P$ and a start state $x$, $P^t(x,\cdot)$ is the law after $t$ steps; the MRG run law equals the iterated MRG step kernel started from (all vertices active, no edges), and $t+s$ steps factor through $t$ steps (Chapman–Kolmogorov). The expected MRG matching size is the expectation of $|M_{|V|}|$ under the run law.
--   3. **Reachable-state invariant** of a Double-Bomb state: every active hub of $X$ (resp. $Y$) has its antenna active, every selected edge has both endpoints inactive, and $2|M|+|U|\le 4n+2m$.
--   4. **Exact drift.** For the counter vector $c=(H_X,H_Y,W_X,W_Y,N_{11},N_{10},N_{01},|M|)$ with $U$ the active mass $H_X+H_Y+W_X+W_Y+2N_{11}+N_{10}+N_{01}$, $d_X=1+k(H_X-1)+H_Y+N_{11}+N_{10}$, $d_Y=1+k(H_Y-1)+H_X+N_{11}+N_{01}$ ($k=1$ with hub cliques, $0$ without), the exact expected one-step increment of MRG while both hub classes are nonempty, e.g.
--   $$\mathbb E[\Delta H_X]=\frac1U\Big(-2H_X-\frac{kH_X(H_X-1)}{d_X}-\frac{H_XH_Y}{d_Y}-\frac{N_{11}H_X}{H_X+1}-N_{10}\Big).$$
--   5. **Limiting drift** $F(z)=g(z)/u(z)$ with $g$ the log-time rates of Eq. (5.2), $\eta_X=kh_X+h_Y+n_{11}+n_{10}$, $\eta_Y=kh_Y+h_X+n_{11}+n_{01}$.
--   6. **Working box** $\{z: 0\le z_i\le 3,\ h_X,h_Y\ge e\}$.
--   7. **Explicit symmetric trajectory** at $\sigma=\kappa=1$, parametrized by $r=q/h\ge1$ (Section 5.3): $h(r)$ is the hub density $r^{-2}\sqrt{\gamma(r)/7}\,e^{(\theta(r)-\theta(1))/\sqrt3}$, $q=rh$, antennas $w=(\gamma(r)/(7r^2))^{1/3}=e^{-s(r)}$, intact pairs $q^2$, lonely satellites $q-q^2$ on each side, and matching mass $\int_1^r$ of the exact integrand of Eq. (5.4).
--
--   These objects let the probabilistic part be proved as a second-moment comparison of the count chain with the deterministic trajectory, entirely with finite sums.
-- source:
--   Mukherjee, Fluid Limits and Upper Bounds for Randomized Greedy Matching, STOC 2027 #492, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/492.pdf, Section 2.2, Lemma 3.1 (proof), Lemma 5.1 (Eq. 5.2, Table 3), Section 5.3 (Eq. 5.4)

import Mathlib
import Definitions.hex_47.hex_5e.Def_FluidGreedyMatching_CliqueBomb_DoubleBomb
import Definitions.hex_5e.hex_ad.Def_FluidGreedyMatching_CliqueBomb_ExactConstant

set_option autoImplicit false

namespace FluidGreedyMatching.CliqueBomb

noncomputable section

/-- Expectation of a real function under a PMF on a finite type (a finite sum). -/
def pexp {α : Type} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x, (μ x).toReal * f x

/-- The law of a Markov chain with kernel `step` started at `x`, after `t` steps. -/
def iterLaw {α : Type} (step : α → PMF α) (x : α) : ℕ → PMF α
  | 0 => PMF.pure x
  | t + 1 => (iterLaw step x t).bind step

theorem pexp_pure {α : Type} [Fintype α] [DecidableEq α] (x : α) (f : α → ℝ) :
    pexp (PMF.pure x) f = f x := by
  unfold pexp
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · intro h; exact absurd (Finset.mem_univ x) h

theorem pexp_bind {α β : Type} [Fintype α] [Fintype β] (μ : PMF α) (k : α → PMF β)
    (f : β → ℝ) : pexp (μ.bind k) f = pexp μ (fun x => pexp (k x) f) := by
  unfold pexp
  simp only [PMF.bind_apply, tsum_fintype]
  have hfin : ∀ y x, μ x * (k x) y ≠ ⊤ := fun y x =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  simp_rw [ENNReal.toReal_sum (fun x _ => hfin _ x), ENNReal.toReal_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))

theorem pexp_map {α β : Type} [Fintype α] [Fintype β] (μ : PMF α) (g : α → β)
    (f : β → ℝ) : pexp (μ.map g) f = pexp μ (fun x => f (g x)) := by
  classical
  rw [← PMF.bind_pure_comp, pexp_bind]
  simp only [Function.comp, pexp_pure]

theorem pexp_add {α : Type} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    pexp μ (fun x => f x + g x) = pexp μ f + pexp μ g := by
  unfold pexp; rw [← Finset.sum_add_distrib]; congr 1; funext x; ring

theorem pexp_const_mul {α : Type} [Fintype α] (μ : PMF α) (a : ℝ) (f : α → ℝ) :
    pexp μ (fun x => a * f x) = a * pexp μ f := by
  unfold pexp; rw [Finset.mul_sum]; congr 1; funext x; ring

theorem pexp_const {α : Type} [Fintype α] (μ : PMF α) (a : ℝ) :
    pexp μ (fun _ => a) = a := by
  unfold pexp
  rw [← Finset.sum_mul]
  have h : ∑ x, (μ x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top μ x)]
    have := μ.tsum_coe; rw [tsum_fintype] at this; rw [this]; simp
  rw [h, one_mul]

theorem pexp_mono {α : Type} [Fintype α] (μ : PMF α) (f g : α → ℝ)
    (h : ∀ x, μ x ≠ 0 → f x ≤ g x) : pexp μ f ≤ pexp μ g := by
  unfold pexp
  refine Finset.sum_le_sum (fun x _ => ?_)
  by_cases hx : μ x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (h x hx) ENNReal.toReal_nonneg

theorem iterLaw_add {α : Type} (step : α → PMF α) (x : α) (t s : ℕ) :
    iterLaw step x (t + s) = (iterLaw step x t).bind (fun y => iterLaw step y s) := by
  induction s with
  | zero => simp [iterLaw]
  | succ s ih =>
    rw [← add_assoc, iterLaw, ih, PMF.bind_bind]
    rfl

theorem runLaw_eq_iterLaw {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (rule : NeighborRule V) (t : ℕ) :
    runLaw G rule t = iterLaw (stepLaw G rule) (Finset.univ, ∅) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runLaw, iterLaw, ih]

theorem expectedSize_eq_pexp {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    expectedSize G = pexp (runLaw G none (Fintype.card V)) (fun S => (S.2.card : ℝ)) := by
  unfold expectedSize outputLaw
  rw [← pexp_map (runLaw G none (Fintype.card V)) Prod.snd (fun M => (M.card : ℝ))]
  rfl

/-- Reachable-state invariant of MRG on a Double-Bomb: every active hub has its
antenna active, selected edges have no active endpoint, and a vertex count. -/
def BombInv {n m : ℕ} (S : RunState (BombVertex n m)) : Prop :=
  (∀ i : Fin n, (Sum.inl ((0 : Fin 4), i) : BombVertex n m) ∈ S.1 →
      (Sum.inl ((2 : Fin 4), i) : BombVertex n m) ∈ S.1) ∧
  (∀ i : Fin n, (Sum.inl ((1 : Fin 4), i) : BombVertex n m) ∈ S.1 →
      (Sum.inl ((3 : Fin 4), i) : BombVertex n m) ∈ S.1) ∧
  (∀ e ∈ S.2, ∀ v ∈ e, v ∉ S.1) ∧
  2 * S.2.card + S.1.card ≤ 4 * n + 2 * m

/-- Exact expected one-step increment of the eight counters (count scale), valid
while both hub classes are nonempty. Coordinates (HX,HY,WX,WY,N11,N10,N01,|M|). -/
def exactDrift (κ : Bool) (c : Vec 8) : Vec 8 :=
  let k : ℝ := if κ then 1 else 0
  let U := activeMass c
  let dX := 1 + k * (c 0 - 1) + c 1 + c 4 + c 5
  let dY := 1 + k * (c 1 - 1) + c 0 + c 4 + c 6
  ![(-2 * c 0 - k * c 0 * (c 0 - 1) / dX - c 0 * c 1 / dY - c 4 * c 0 / (c 0 + 1) - c 5) / U,
    (-2 * c 1 - k * c 1 * (c 1 - 1) / dY - c 0 * c 1 / dX - c 4 * c 1 / (c 1 + 1) - c 6) / U,
    (-(c 0 / dX) - c 2) / U,
    (-(c 1 / dY) - c 3) / U,
    (-(c 0 * c 4 / dX) - c 1 * c 4 / dY - 2 * c 4) / U,
    (c 1 * c 4 / dY + c 4 * c 1 / (c 1 + 1) - c 0 * c 5 / dX - c 5) / U,
    (c 0 * c 4 / dX + c 4 * c 0 / (c 0 + 1) - c 1 * c 6 / dY - c 6) / U,
    (2 * c 0 + 2 * c 1 + 2 * c 4 + c 5 + c 6) / U]

/-- The limiting step-time drift `g(z)/u(z)` of Eq. (5.2), rescaled counts. -/
def limDrift (κ : Bool) (z : Vec 8) : Vec 8 :=
  let k : ℝ := if κ then 1 else 0
  let u := activeMass z
  let ηX := k * z 0 + z 1 + z 4 + z 5
  let ηY := k * z 1 + z 0 + z 4 + z 6
  ![(-2 * z 0 - k * z 0 ^ 2 / ηX - z 0 * z 1 / ηY - z 4 - z 5) / u,
    (-2 * z 1 - k * z 1 ^ 2 / ηY - z 0 * z 1 / ηX - z 4 - z 6) / u,
    -(z 2) / u,
    -(z 3) / u,
    -(z 4 * (2 + z 0 / ηX + z 1 / ηY)) / u,
    (z 4 * (1 + z 1 / ηY) - z 5 * (1 + z 0 / ηX)) / u,
    (z 4 * (1 + z 0 / ηX) - z 6 * (1 + z 1 / ηY)) / u,
    (2 * z 0 + 2 * z 1 + 2 * z 4 + z 5 + z 6) / u]

/-- The working box: nonnegative coordinates at most 3, hub densities at least e. -/
def inBox (e : ℝ) (z : Vec 8) : Prop :=
  (∀ i, 0 ≤ z i ∧ z i ≤ 3) ∧ e ≤ z 0 ∧ e ≤ z 1

/-- The symmetric fluid trajectory of the clique Double-Bomb at σ = 1, parametrized by
the ratio r = q/h ≥ 1 (Section 5.3): hubs h(r), antennas e^{-s(r)}, intact pairs q²,
lonely satellites q - q², and the matching mass ∫₁ʳ of the exact integrand. -/
def trajR (r : ℝ) : Vec 8 :=
  let h := hubAsRatio r
  let q := r * hubAsRatio r
  let w := (gamma r / (7 * r ^ 2)) ^ ((1 : ℝ) / 3)
  ![h, h, w, w, q ^ 2, q - q ^ 2, q - q ^ 2, ∫ x in (1 : ℝ)..r, exactIntegrand x]

end
end FluidGreedyMatching.CliqueBomb


