-- Prove2me | Definitions.hex_5d.hex_16.Def_PoincareFormalization_HurewiczMap
-- name    : PoincareFormalization_HurewiczMap
-- status  : Definition
-- author  : @ichxorya
-- created : 2026-12-14T04:25:39.074486+00:00
-- url     : https://prove2.me/theorems/5d16bc9e-f7f5-5937-9069-80a65b8da0e8
-- title:
--   Geometric Hurewicz map via cube-to-sphere quotient
-- statement:
--   This definition introduces the explicit geometric Hurewicz map from cube-based homotopy groups to integral singular homology via the cube-to-sphere quotient.
--
--   Let $n \ge 1$ be an integer, let $I^n = [0, 1]^n$ be the unit $n$-cube with boundary $\partial I^n$, and let $S^n = \{z \in \mathbb{R}^{n+1} : \|z\|_2 = 1\}$ be the standard unit $n$-sphere with north-pole basepoint $s_0 = (0, \dots, 0, 1)$. Composing the radial homeomorphism $\Psi_n : I^n \to \overline{B}^n(0, 1) \subset \mathbb{R}^n$ from the centered cube onto the closed Euclidean unit ball with the spherical wrapping map $\Phi_n(w) = (2\sqrt{1 - \|w\|_2^2}\, w,\; 2\|w\|_2^2 - 1)$ yields a canonical map
--
--   $$
--   q_n : (I^n, \partial I^n) \longrightarrow (S^n, s_0)
--   $$
--
--   that collapses $\partial I^n$ to $s_0$. Given a pointed topological space $(X, x)$ and a fixed homology class $\alpha \in H_n(S^n; \mathbb{Z})$, the geometric Hurewicz map
--
--   $$
--   h_{\alpha} : \pi_n(X, x) \longrightarrow H_n(X; \mathbb{Z})
--   $$
--
--   associates to a homotopy class $\xi = [\gamma] \in \pi_n(X, x)$ (represented by a cube loop $\gamma : (I^n, \partial I^n) \to (X, x)$ descending through $q_n$ to a continuous map $f : S^n \to X$ with $f \circ q_n = \gamma$) the pushed-forward singular homology class $f_*(\alpha) \in H_n(X; \mathbb{Z})$.
--
--   This construction connects Mathlib's cube-loop homotopy groups $\pi_n(X, x)$ directly to induced maps on integral singular homology $H_n(-; \mathbb{Z})$, providing the shared interface needed to state and apply the absolute Hurewicz theorem in algebraic and 3-manifold topology.
--
--   **Formalization Note** In Lean, `SphereN n` denotes the Euclidean unit $n$-sphere, `northPole n` is $(0, \dots, 0, 1)$, `cubeToSphere n hn` implements $q_n$ for `1 ≤ n`, and `hurewiczMap n hn α` maps `HomotopyGroup.Pi n X x` to `SP4Homology.H n X` via the factoring relation `HurewiczRel`.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press, 2002 (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §4.2, p. 366 (Theorem 4.32, geometric definition of the Hurewicz map h([f]) = f_*(α)) and p. 370

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_f0.hex_6e.Def_SP4Homology
import Definitions.hex_10.hex_aa.Def_SP4HomologyMap

set_option autoImplicit false

open scoped Topology
open CategoryTheory

namespace PoincareFormalization

/-- Standard unit `n`-sphere in `ℝ^{n+1}`. -/
abbrev SphereN (n : ℕ) : Type :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- Basepoint `(0, …, 0, 1)` on the unit `n`-sphere. -/
noncomputable def northPole (n : ℕ) : SphereN n :=
  ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩

/-- Centered cube vector `v_i = 2 u_i - 1 ∈ [-1, 1]^n` in `ℝ^n`. -/
noncomputable def cubeCenteredVec (n : ℕ) (u : Fin n → unitInterval) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => 2 * (u i : ℝ) - 1)

/-- Sup-norm `max_i |2 u_i - 1| ∈ [0, 1]` on the `n`-cube (`n ≥ 1`). -/
noncomputable def cubeSupNorm (n : ℕ) (hn : 1 ≤ n) (u : Fin n → unitInterval) : ℝ :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  Finset.univ.sup' Finset.univ_nonempty (fun i => |cubeCenteredVec n u i|)

/-- Radial homeomorphism from the `n`-cube `[0, 1]^n` onto the closed Euclidean unit ball in `ℝ^n`. -/
noncomputable def cubeToBall (n : ℕ) (hn : 1 ≤ n) (u : Fin n → unitInterval) :
    EuclideanSpace ℝ (Fin n) :=
  let v := cubeCenteredVec n u
  if v = 0 then 0 else (cubeSupNorm n hn u / ‖v‖) • v

/-- Map from `ℝ^n` to `ℝ^{n+1}` wrapping the closed unit ball onto `S^n` and collapsing `∂B^n` to `northPole n`. -/
noncomputable def ballToSphereVec (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
    (Fin.snoc (fun i => 2 * Real.sqrt (1 - ‖w‖ ^ 2) * w i) (2 * ‖w‖ ^ 2 - 1))

lemma cubeSupNorm_nonneg (n : ℕ) (hn : 1 ≤ n) (u : Fin n → unitInterval) :
    0 ≤ cubeSupNorm n hn u := by
  let i₀ : Fin n := ⟨0, hn⟩
  have : Nonempty (Fin n) := ⟨i₀⟩
  exact le_trans (abs_nonneg (cubeCenteredVec n u i₀))
    (Finset.le_sup' (fun i => |cubeCenteredVec n u i|) (Finset.mem_univ i₀))

lemma cubeSupNorm_le_one (n : ℕ) (hn : 1 ≤ n) (u : Fin n → unitInterval) :
    cubeSupNorm n hn u ≤ 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => abs_le.mpr ?_
  change -1 ≤ 2 * (u i : ℝ) - 1 ∧ 2 * (u i : ℝ) - 1 ≤ 1
  exact ⟨by linarith [(u i).2.1], by linarith [(u i).2.2]⟩

lemma norm_cubeToBall (n : ℕ) (hn : 1 ≤ n) (u : Fin n → unitInterval) :
    ‖cubeToBall n hn u‖ = cubeSupNorm n hn u := by
  dsimp [cubeToBall]
  split_ifs with hv
  · rw [norm_zero]
    refine le_antisymm (cubeSupNorm_nonneg n hn u) ?_
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
    rw [hv]
    simp
  · rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (cubeSupNorm_nonneg n hn u) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]

@[simp]
lemma ballToSphereVec_castSucc (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (ballToSphereVec n w).ofLp i.castSucc = 2 * Real.sqrt (1 - ‖w‖ ^ 2) * w.ofLp i :=
  by simp [ballToSphereVec]

@[simp]
lemma ballToSphereVec_last (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    (ballToSphereVec n w).ofLp (Fin.last n) = 2 * ‖w‖ ^ 2 - 1 :=
  by simp [ballToSphereVec]

lemma norm_ballToSphereVec_of_le_one (n : ℕ) {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ ≤ 1) :
    ‖ballToSphereVec n w‖ = 1 := by
  have h1 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hsq : ‖ballToSphereVec n w‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin n, ‖(ballToSphereVec n w).ofLp i.castSucc‖ ^ 2 =
        4 * (Real.sqrt (1 - ‖w‖ ^ 2)) ^ 2 * ∑ i : Fin n, ‖w.ofLp i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ballToSphereVec_castSucc]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    have hlast : ‖(ballToSphereVec n w).ofLp (Fin.last n)‖ ^ 2 = (2 * ‖w‖ ^ 2 - 1) ^ 2 := by
      rw [ballToSphereVec_last]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hsum, hlast, Real.sq_sqrt h1, ← PiLp.norm_sq_eq_of_L2]
    ring
  nlinarith [norm_nonneg (ballToSphereVec n w)]

/-- Quotient map `q_n : [0, 1]^n → S^n` collapsing `∂([0, 1]^n)` to `northPole n`. -/
noncomputable def cubeToSphere (n : ℕ) (hn : 1 ≤ n) (u : Fin n → unitInterval) : SphereN n :=
  ⟨ballToSphereVec n (cubeToBall n hn u), by
    rw [mem_sphere_zero_iff_norm]
    exact norm_ballToSphereVec_of_le_one n
      ((norm_cubeToBall n hn u).trans_le (cubeSupNorm_le_one n hn u))⟩

/-- Relation characterizing the geometric Hurewicz image of a homotopy class `ξ ∈ π_n(X, x)`:
`ξ` is represented by a cube loop `γ` factoring through `cubeToSphere n hn` via `f : C(S^n, X)`
with `f_*(α) = c`. -/
def HurewiczRel (n : ℕ) (hn : 1 ≤ n) {X : Type} [TopologicalSpace X] {x : X}
    (α : SP4Homology.H n (SphereN n)) (ξ : HomotopyGroup.Pi n X x)
    (c : SP4Homology.H n X) : Prop :=
  ∃ (γ : GenLoop (Fin n) X x) (f : C(SphereN n, X)),
    (⟦γ⟧ : HomotopyGroup.Pi n X x) = ξ ∧
    (∀ u : Fin n → unitInterval, f (cubeToSphere n hn u) = γ u) ∧
    (SP4Homology.map n f).hom α = c

open Classical in
/-- The geometric Hurewicz map `h : π_n(X, x) → H_n(X; ℤ)` associated with a homology class
`α ∈ H_n(S^n; ℤ)` (Hatcher, *Algebraic Topology*, §4.2, p. 366 & p. 370). -/
noncomputable def hurewiczMap (n : ℕ) (hn : 1 ≤ n) {X : Type} [TopologicalSpace X] {x : X}
    (α : SP4Homology.H n (SphereN n)) (ξ : HomotopyGroup.Pi n X x) : SP4Homology.H n X :=
  if h : ∃ c : SP4Homology.H n X, HurewiczRel n hn α ξ c then Classical.choose h else 0

end PoincareFormalization


