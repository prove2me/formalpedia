-- Prove2me | Definitions.hex_89.hex_f5.Def_CollectivityEntanglement_Induction
-- name    : CollectivityEntanglement_Induction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:31:40.300875+00:00
-- url     : https://prove2.me/theorems/89f5e626-9df2-5cb6-89d5-47e2abf35dda
-- title:
--   The closed induction: regular hierarchies, constants, stopping scale and cut geometry
-- statement:
--   $\kappa$, $\sigma_0$ (S.488), $z$ (S.489), $C_\nu$ (S.495), $C_g$ (S.507), $A_g$, $R_g$, $Q$, $R_q$, $C_{\rm ind}$, $K$ (S.533)-(S.537); regular exact hierarchies (S.490) and the stopping rule (S.492); crossing sites $C_s(A)$ (S.556) and the cut condition (S.557); $C_{\rm ent}$, $\mathfrak a$ (S.623)-(S.624) and the summary quantity of (S.626)-(S.627); the cell union of a cut, its boundary covering (Corollary 18, Theorems 3-4) and finite-face boundaries; $\eta_\alpha$ (S.686) and the dyadic hierarchy of the proof of Theorem 4 ((S.649), (S.690)-(S.691)); the universal polylogarithmic bound negated in Corollary 19.
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Note 8, Eqs. (S.488)-(S.537), pp. 53-58 (PDF 68-73); Note 9, Eqs. (S.556)-(S.557), p. 60 (PDF 75); Theorem 2, p. 66 (PDF 81); Corollary 18, p. 68 (PDF 83); Theorems 3-4, pp. 69-73 (PDF 84-88); Corollary 19, p. 77 (PDF 92)

import Mathlib
import Definitions.hex_10.hex_8d.Def_CollectivityEntanglement_Transport

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace CollectivityEntanglement

/-!
# The closed induction: regular hierarchies, constants, stopping scale and cut geometry

D. Kim and T. Kuwahara, arXiv:2609.36113v2, Supplementary Note 8, Eqs. (S.488)-(S.495),
(S.507), (S.533)-(S.537), pp. 53-58 (PDF 68-73); Note 9, Eqs. (S.556)-(S.557), (S.567), p. 60-61
(PDF 75-76); Theorem 2, Eqs. (S.621)-(S.627), p. 66 (PDF 81); Corollary 18 and Theorems 3-4,
pp. 68-73 (PDF 83-88), Eqs. (S.649), (S.686), (S.690)-(S.691).

**Formalization Note.** Natural logarithms; `log(en)` is `Real.log (Real.exp 1 * n)`. The cutoff
`z` of Eq. (S.489) is a natural number. A *regular exact blocking hierarchy* (Eq. (S.490)) is a
skeleton with exact tilings, `c_b [n^{(s)}]^ν ≤ b_{s+1} = ℓ_{s+1}^D ≤ [n^{(s)}]^ν` and the constant
cutoff `z_t = z` at every step. The stopping rule of Eq. (S.492) is that the depth is the first
stage `s_fin` with `n^{(s_fin)} ≤ T_n`. The crossing sites `C_s(A)` (Eq. (S.556)) are the stage-`s`
sites whose microscopic descendant blocks meet both `A` and `A^c`.

For the purely geometric hypotheses of Corollary 18 and Theorems 3-4, `A` is identified with the
union of its closed unit cells `x + [0,1]^D` in `ℝ^D` (for periodic boundaries: with all their
translates by `ℓ ℤ^D`, i.e. the cell union on the torus `ℝ^D / ℓℤ^D` lifted to `ℝ^D`); its boundary
is the topological frontier of this set in `ℝ^D`, and "covered by `N` axis-aligned cubes of side `r`"
means that the frontier lies in the union of `N` closed cubes `c + [0, r]^D` (for periodic
boundaries: with all their translates by `ℓℤ^D`). The side `r` ranges over the integers
`1 ≤ r ≤ ℓ`.
-/

open Classical

/-- `log(en)`, natural logarithm. -/
def logen (n : ℝ) : ℝ := Real.log (Real.exp 1 * n)

/-- `κ := max{1/2, 1 − 2β}` (Eq. (S.488)). -/
def kappaInd (D : ℕ) (α : ℝ) : ℝ := max (1 / 2) (1 - 2 * beta D α)

/-- `σ₀ := β(1 − κ) − ν/2` (Eq. (S.488)). -/
def sigma0 (D : ℕ) (α ν : ℝ) : ℝ := beta D α * (1 - kappaInd D α) - ν / 2

/-- The cutoff `z := max{1, ⌈16(p + 5)/σ₀⌉}` (Eq. (S.489)). -/
def zInd (D : ℕ) (α ν p : ℝ) : ℕ := max 1 ⌈16 * (p + 5) / sigma0 D α ν⌉₊

/-- `C_ν := 1 + [−log(1 − ν/2)]^{−1}` (Eq. (S.495)). -/
def Cnu (ν : ℝ) : ℝ := 1 + 1 / (-Real.log (1 - ν / 2))

/-- `C_g := max{1, 2z + (1 + 17/√2)√z, C_{D,α} z (8 + c_int)}` (Eq. (S.507)). -/
def Cg (D : ℕ) (α : ℝ) (z : ℕ) : ℝ :=
  max 1 (max (2 * z + (1 + 17 / Real.sqrt 2) * Real.sqrt z) (CDalpha D α * z * (8 + cint D α)))

/-- `A_g := max{1, µ₀ḡ/∆, J_K/∆}` (Eq. (S.533)). -/
def Ag (J μ0 gbar Δ : ℝ) : ℝ := max 1 (max (μ0 * gbar / Δ) (JK J μ0 / Δ))

/-- `R_g := max{2C_g, c_int z, 1}` (Eq. (S.533)). -/
def Rg (D : ℕ) (α : ℝ) (z : ℕ) : ℝ := max (2 * Cg D α z) (max (cint D α * z) 1)

/-- `Q := max{1, C_mic, 2 C_rob² (J_K/∆)² A_g}` (Eq. (S.534)). -/
def Qind (D d : ℕ) (α J μ0 gbar Δ : ℝ) : ℝ :=
  max 1 (max (Cmic D d α J μ0 gbar Δ) (2 * Crob D d α ^ 2 * (JK J μ0 / Δ) ^ 2 * Ag J μ0 gbar Δ))

/-- `R_q := max{1, (c_rob z)² R_g}` (Eq. (S.534)). -/
def Rq (D : ℕ) (α : ℝ) (z : ℕ) : ℝ := max 1 ((crob D α * z) ^ 2 * Rg D α z)

/-- `C_ind := max{2, A_g, R_g, Q, R_q, 2z, log d}` (Eq. (S.535)). -/
def Cind (D d : ℕ) (α J μ0 gbar Δ : ℝ) (z : ℕ) : ℝ :=
  max 2 (max (Ag J μ0 gbar Δ) (max (Rg D α z) (max (Qind D d α J μ0 gbar Δ)
    (max (Rq D α z) (max (2 * z) (Real.log d))))))

/-- The stopping exponent `K` of Eq. (S.537), with `C₆ = C_ind`, `c_hop = C_ind^{3/2}`,
`B_hop = 1`. -/
def Kstop (D d : ℕ) (α J μ0 gbar Δ ν : ℝ) (z : ℕ) : ℝ :=
  let C := Cind D d α J μ0 gbar Δ z
  1 + max (2 * (Cnu ν * Real.log C + 1) / ((1 - ν) * (2 * beta D α - ν)))
    (max (2 * (1 + Cnu ν * Real.log (C ^ ((3 : ℝ) / 2)) + 1) / ((1 - ν) * sigma0 D α ν))
      ((Cnu ν * Real.log C + 1) / (1 - ν)))

/-- `C_ent := (C_ν + 1)[C_ν + 1 + 2(1 + C_ν³)(2zC_ind + 1)(1 + 9C_A C_ind/(C_ind − 1))]`
(Eq. (S.623)). -/
def Cent (Cn Ci CA : ℝ) (z : ℕ) : ℝ :=
  (Cn + 1) * (Cn + 1 + 2 * (1 + Cn ^ 3) * (2 * z * Ci + 1) * (1 + 9 * CA * Ci / (Ci - 1)))

/-- `a := K + 2 + C_ν log(2zC_ind²)` (Eq. (S.624)). -/
def aExp (Cn Ci K : ℝ) (z : ℕ) : ℝ := K + 2 + Cn * Real.log (2 * z * Ci ^ 2)

/-- The parameter combination `1 + ḡ/∆ + µ₀J/∆ + (J/∆)²ḡ/∆ + (µ₀J/∆)² max{1, ḡ/∆, µ₀J/∆}` of
Eqs. (S.626)-(S.627). -/
def Gsum (J μ0 gbar Δ : ℝ) : ℝ :=
  1 + gbar / Δ + μ0 * J / Δ + (J / Δ) ^ 2 * (gbar / Δ) +
    (μ0 * J / Δ) ^ 2 * max 1 (max (gbar / Δ) (μ0 * J / Δ))

namespace Skeleton

variable {D ℓΛ : ℕ} (S : Skeleton D ℓΛ)

/-- A regular exact blocking hierarchy (Eq. (S.490)) with the constant cutoff `z`: exact tilings,
`c_b [n^{(s)}]^ν ≤ b_{s+1} = ℓ_{s+1}^D ≤ [n^{(s)}]^ν` and `z_{s+1} = z` for every step `s < depth`. -/
def IsRegular (ν cb : ℝ) (z : ℕ) : Prop :=
  S.IsExact ∧ ∀ s, s < S.depth →
    cb * (S.nS s : ℝ) ^ ν ≤ ((S.ell (s + 1) ^ D : ℕ) : ℝ) ∧
    ((S.ell (s + 1) ^ D : ℕ) : ℝ) ≤ (S.nS s : ℝ) ^ ν ∧ S.z (s + 1) = z

/-- The depth is the first stage whose number of effective sites is at most `T` (Eq. (S.492)). -/
def StopsAt (T : ℝ) : Prop :=
  (∀ s, s < S.depth → T < (S.nS s : ℝ)) ∧ (S.nS S.depth : ℝ) ≤ T

/-- The crossing sites `C_s(A) := {v ∈ Λ^{(s)} : D_{0←s}(v) ∩ A ≠ ∅, D_{0←s}(v) ∩ A^c ≠ ∅}`
(Eq. (S.556)). -/
def crossing (s : ℕ) (A : Finset (S.Site 0)) : Finset (S.Site s) :=
  Finset.univ.filter fun v => (S.desc 0 s v ∩ A).Nonempty ∧ (S.desc 0 s v \ A).Nonempty

/-- The geometric cut condition `|C_s(A)| ≤ C_A [n^{(s)}]^θ` for `1 ≤ s ≤ s_fin` (Eq. (S.557)). -/
def CutCond (A : Finset (S.Site 0)) (CA θ : ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ S.depth → ((S.crossing s A).card : ℝ) ≤ CA * (S.nS s : ℝ) ^ θ

end Skeleton

/-- The closed unit cell `x + [0,1]^D ⊆ ℝ^D` of a site, translated by `ℓ m`. -/
def unitCell {D ℓ : ℕ} (x : Site D ℓ) (m : Fin D → ℤ) : Set (Fin D → ℝ) :=
  {y | ∀ k, ((x k : ℕ) : ℝ) + ℓ * m k ≤ y k ∧ y k ≤ ((x k : ℕ) : ℝ) + ℓ * m k + 1}

/-- The union of the unit cells of `A` (open boundaries), or of all their `ℓℤ^D`-translates
(periodic boundaries). -/
def cellUnion (bc : BC) {D ℓ : ℕ} (A : Finset (Site D ℓ)) : Set (Fin D → ℝ) :=
  match bc with
  | BC.open_ => ⋃ x ∈ A, unitCell x 0
  | BC.periodic => ⋃ x ∈ A, ⋃ m : Fin D → ℤ, unitCell x m

/-- The closed axis-aligned cube `c + [0, r]^D`. -/
def axisCube {D : ℕ} (c : Fin D → ℝ) (r : ℝ) : Set (Fin D → ℝ) := {y | ∀ k, c k ≤ y k ∧ y k ≤ c k + r}

/-- The boundary of the cell union of `A` is covered by at most `N` axis-aligned cubes of side `r`
(for periodic boundaries: up to translations by `ℓℤ^D`). -/
def BoundaryCoveredBy (bc : BC) {D ℓ : ℕ} (A : Finset (Site D ℓ)) (r N : ℝ) : Prop :=
  ∃ C : Finset (Fin D → ℝ), (C.card : ℝ) ≤ N ∧
    frontier (cellUnion bc A) ⊆
      match bc with
      | BC.open_ => ⋃ c ∈ C, axisCube c r
      | BC.periodic => ⋃ c ∈ C, ⋃ m : Fin D → ℤ, axisCube (fun k => c k + ℓ * m k) r

/-- The covering hypothesis of Corollary 18: for every integer `1 ≤ r ≤ ℓ` the boundary of the cell
union of `A` is covered by at most `C_A (ℓ/r)^{Dθ}` cubes of side `r`. With `θ = (D−1)/D` this is
the regular codimension-one cut of Theorems 3-4. -/
def CoverCond (bc : BC) {D ℓ : ℕ} (A : Finset (Site D ℓ)) (CA θ : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ ℓ → BoundaryCoveredBy bc A r (CA * ((ℓ : ℝ) / r) ^ (D * θ))

/-- `η_α := (2α − D − 1)/(D − 1)` (Eq. (S.686)). -/
def etaAlpha (D : ℕ) (α : ℝ) : ℝ := (2 * α - D - 1) / ((D : ℝ) - 1)

/-- The stopping exponent `t := η_α + ε/2` of the proof of Theorem 4 (Eq. (S.690)). -/
def tSuper (D : ℕ) (α ε : ℝ) : ℝ := etaAlpha D α + ε / 2

/-- The block exponent `ν` of Eq. (S.691):
`ν := ¼ min{1, ε/t, δ, β, 2βδ, Dε}` with `a := η_α + ε/4`, `δ := θ(1 − η_α/a)`, `θ = (D−1)/D`. -/
def nuSuper (D : ℕ) (α ε : ℝ) : ℝ :=
  let θ : ℝ := ((D : ℝ) - 1) / D
  let a := etaAlpha D α + ε / 4
  let δ := θ * (1 - etaAlpha D α / a)
  (1 / 4) * min 1 (min (ε / tSuper D α ε) (min δ (min (beta D α) (min (2 * beta D α * δ) (D * ε)))))

/-- The dyadic hierarchy of Eq. (S.649) with exponent `ν`, stopped at the first stage with
`n^{(s)} ≤ n^t`: exact tilings with `ℓ_{s+1} = 2^{⌊ν log₂([n^{(s)}]^{1/D})⌋}`. -/
def Skeleton.IsDyadic {D ℓΛ : ℕ} (S : Skeleton D ℓΛ) (ν t : ℝ) : Prop :=
  S.IsExact ∧
  (∀ s, s < S.depth → S.ell (s + 1) = 2 ^ ⌊ν * Real.logb 2 ((S.nS s : ℝ) ^ ((1 : ℝ) / D))⌋₊) ∧
  S.StopsAt ((nSites D ℓΛ : ℝ) ^ t)

/-- An axis-aligned `(D−1)`-dimensional rectangle: coordinate `k₀` equal to `c`, the other coordinates
in `[lo_k, hi_k]`. -/
def axisFace {D : ℕ} (k0 : Fin D) (c : ℝ) (lo hi : Fin D → ℝ) : Set (Fin D → ℝ) :=
  {y | y k0 = c ∧ ∀ k, k ≠ k0 → lo k ≤ y k ∧ y k ≤ hi k}

/-- A finite-face regular boundary (Corollary 18): the boundary of the cell union of `A` lies in the
union of at most `N` axis-aligned `(D−1)`-dimensional rectangles of extent at most `ℓ` in every
direction (for periodic boundaries: with their `ℓℤ^D`-translates). A face is
`(k₀, c, lo, hi)`. -/
def FiniteFaceBoundary (bc : BC) {D ℓ : ℕ} (A : Finset (Site D ℓ)) (N : ℕ) : Prop :=
  ∃ F : Finset (Fin D × ℝ × (Fin D → ℝ) × (Fin D → ℝ)), F.card ≤ N ∧
    (∀ f ∈ F, ∀ k, f.2.2.1 k ≤ f.2.2.2 k ∧ f.2.2.2 k - f.2.2.1 k ≤ ℓ) ∧
    frontier (cellUnion bc A) ⊆
      match bc with
      | BC.open_ => ⋃ f ∈ F, axisFace f.1 f.2.1 f.2.2.1 f.2.2.2
      | BC.periodic => ⋃ f ∈ F, ⋃ m : Fin D → ℤ,
          axisFace f.1 (f.2.1 + ℓ * m f.1) (fun k => f.2.2.1 k + ℓ * m k)
            (fun k => f.2.2.2 k + ℓ * m k)

/-- A universal polylogarithmic entropy bound for regular codimension-one cuts at exponent `α`
(Corollary 19): for all admissible fixed microscopic parameters and covering constant `C_A` there
are `C, a, n₀` with `S_A(|Ω⟩) ≤ C log(en)^a` for every `n ≥ n₀`, every Hamiltonian obeying the
microscopic assumptions and every cut satisfying the covering hypothesis of Theorem 3. -/
def UniversalPolylogRegularCut (D : ℕ) (α : ℝ) : Prop :=
  ∀ (d : ℕ) (J μ0 gbar Δ CA : ℝ), 2 ≤ d → 0 ≤ J → 1 ≤ μ0 → 0 < Δ → 0 ≤ CA →
    ∃ (C a : ℝ) (n0 : ℕ), ∀ (bc : BC) (ℓ : ℕ), n0 ≤ nSites D ℓ →
      ∀ (h : TwoLocal (microDims D ℓ d)) (Ω : Vec (microDims D ℓ d)) (E : ℝ),
        MicroAssump bc α J μ0 gbar Δ h Ω E →
        ∀ A : Finset (Site D ℓ), CoverCond bc A CA (((D : ℝ) - 1) / D) →
          entEntropy Ω A ≤ C * logen (nSites D ℓ) ^ a

end CollectivityEntanglement


