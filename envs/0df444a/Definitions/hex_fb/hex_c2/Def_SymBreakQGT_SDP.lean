-- Prove2me | Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP
-- name    : SymBreakQGT_SDP
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:53.671306+00:00
-- url     : https://prove2.me/theorems/fbc2e62a-1945-52b0-9b1e-f795560a02b5
-- title:
--   Eigen-decompositions, SDP data J_ρ, m_ρ, C, K, σ, Ω, B (E.27)-(E.30) and r_SDP (E.32)-(E.35)
-- statement:
--   # Eigen-decompositions and the SDP data of a state (Appendix E 2)
--
--   Yamaguchi–Tajima, arXiv:2609.11926v3, Eqs. (E.27)-(E.35) (SM p. 27, PDF 37).
--
--   * `IsEigenDecomp ρ μ e` — `ρ = Σ_k μ_k |e_k⟩⟨e_k|` for an orthonormal basis `e`.
--   * `Jset μ = {(k, l) : μ_k > μ_l}` (E.27); `SDPMode μ` — the index set of `m_ρ = max{1, |J_ρ|}`
--     modes: the pairs of `J_ρ` if `J_ρ ≠ ∅`, one dummy mode otherwise (E.30).
--   * `sdpC μ e X` — `C_{(k,l),i} = i √(μ_k − μ_l) ⟨l|X_i|k⟩` (E.28); `0` on the dummy mode.
--   * `sdpK μ e X` — `K = √2 (Re C, Im C)` with rows `(mode, 0) = Re`, `(mode, 1) = Im` (E.28).
--   * `sdpSigma μ = ⊕ (μ_k + μ_l)/(μ_k − μ_l) I₂` (`I₂` on the dummy mode), `sdpOmega = ⊕ [[0,1],[−1,0]]`,
--     `sdpB = σ + iΩ` (E.29)-(E.30).
--   * `rSDP` — `sup r` over `r ≥ 0`, real `L` with `L K = r K'` and
--     `M(r, L) = [[r B', L B], [B Lᵀ, B]] ≥ 0` (E.32)-(E.35), in `[0, ∞]`.
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Appendix E 2, SM p. 27, Eqs. (E.27)-(E.35)

import Mathlib
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT

/-!
# Eigen-decompositions and the SDP data of a state (Appendix E 2)

Yamaguchi–Tajima, arXiv:2609.11926v3, Eqs. (E.27)-(E.35) (SM p. 27, PDF 37).

* `IsEigenDecomp ρ μ e` — `ρ = Σ_k μ_k |e_k⟩⟨e_k|` for an orthonormal basis `e`.
* `Jset μ = {(k, l) : μ_k > μ_l}` (E.27); `SDPMode μ` — the index set of `m_ρ = max{1, |J_ρ|}`
  modes: the pairs of `J_ρ` if `J_ρ ≠ ∅`, one dummy mode otherwise (E.30).
* `sdpC μ e X` — `C_{(k,l),i} = i √(μ_k − μ_l) ⟨l|X_i|k⟩` (E.28); `0` on the dummy mode.
* `sdpK μ e X` — `K = √2 (Re C, Im C)` with rows `(mode, 0) = Re`, `(mode, 1) = Im` (E.28).
* `sdpSigma μ = ⊕ (μ_k + μ_l)/(μ_k − μ_l) I₂` (`I₂` on the dummy mode), `sdpOmega = ⊕ [[0,1],[−1,0]]`,
  `sdpB = σ + iΩ` (E.29)-(E.30).
* `rSDP` — `sup r` over `r ≥ 0`, real `L` with `L K = r K'` and
  `M(r, L) = [[r B', L B], [B Lᵀ, B]] ≥ 0` (E.32)-(E.35), in `[0, ∞]`.
-/

noncomputable section

open Matrix
open scoped ComplexOrder ENNReal

attribute [local instance] Classical.propDecidable

namespace SymBreakQGT

variable {d : Type} [Fintype d] [DecidableEq d]

/-- `ρ = Σ_k μ_k |e_k⟩⟨e_k|` with `e` an orthonormal basis: an eigenvalue decomposition. -/
def IsEigenDecomp (ρ : Matrix d d ℂ) (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) :
    Prop :=
  ρ = ∑ k, (μ k : ℂ) • ketbra (e k).ofLp (e k).ofLp

/-- `⟨u|X|v⟩ = u† X v`. -/
def braket (u : d → ℂ) (X : Matrix d d ℂ) (v : d → ℂ) : ℂ := star u ⬝ᵥ (X *ᵥ v)

/-- `J_ρ = {(k, l) : μ_k > μ_l}` (E.27). -/
def Jset (μ : d → ℝ) : Set (d × d) := {kl | μ kl.2 < μ kl.1}

/-- The mode labels of the SDP: the pairs of `J_ρ` when `J_ρ ≠ ∅`, and a single dummy mode
(`none`) when `J_ρ = ∅`; there are `m_ρ = max{1, |J_ρ|}` of them (E.27), (E.30). -/
def SDPMode (μ : d → ℝ) : Type _ :=
  {o : Option (d × d) // match o with
    | none => Jset μ = ∅
    | some kl => kl ∈ Jset μ}

instance (μ : d → ℝ) : Fintype (SDPMode μ) := by
  unfold SDPMode; infer_instance

instance (μ : d → ℝ) : DecidableEq (SDPMode μ) := by
  unfold SDPMode; infer_instance

/-- `C_{(k,l),i} = i √(μ_k − μ_l) ⟨e_l|X_i|e_k⟩` (E.28); `C = 0` on the dummy mode (E.30). -/
def sdpC {ι : Type*} (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d))
    (X : ι → Matrix d d ℂ) : Matrix (SDPMode μ) ι ℂ :=
  Matrix.of fun m i => match m.1 with
    | none => 0
    | some (k, l) => Complex.I * (Real.sqrt (μ k - μ l) : ℂ) * braket (e l).ofLp (X i) (e k).ofLp

/-- `K = √2 (Re C_{mi}, Im C_{mi})` stacked per mode (Eq. (E.28), equivalently (G.8)). -/
def realK {M ι : Type*} (C : Matrix M ι ℂ) : Matrix (M × Fin 2) ι ℝ :=
  Matrix.of fun mc i => Real.sqrt 2 * (if mc.2 = 0 then (C mc.1 i).re else (C mc.1 i).im)

/-- The one-mode symplectic form `[[0, 1], [−1, 0]]`. -/
def omega1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The symplectic form `Ω = ⊕_modes [[0, 1], [−1, 0]]` (F.2), quadratures ordered `(x_j, p_j)`. -/
def symplecticForm (M : Type*) [DecidableEq M] : Matrix (M × Fin 2) (M × Fin 2) ℝ :=
  Matrix.of fun a b => if a.1 = b.1 then omega1 a.2 b.2 else 0

/-- `σ = ⊕_{(k,l) ∈ J_ρ} (μ_k + μ_l)/(μ_k − μ_l) I₂` (E.29); `σ = I₂` on the dummy mode (E.30). -/
def sdpSigma (μ : d → ℝ) : Matrix (SDPMode μ × Fin 2) (SDPMode μ × Fin 2) ℝ :=
  Matrix.of fun a b =>
    if a = b then
      (match a.1.1 with
        | none => 1
        | some (k, l) => (μ k + μ l) / (μ k - μ l))
    else 0

/-- `B = σ + iΩ` (E.29)-(E.30). -/
def sdpB (μ : d → ℝ) : Matrix (SDPMode μ × Fin 2) (SDPMode μ × Fin 2) ℂ :=
  (sdpSigma μ).map (fun x => (x : ℂ)) + Complex.I • (symplecticForm (SDPMode μ)).map (fun x => (x : ℂ))

/-- `r_SDP = sup r` subject to `r ≥ 0`, `L ∈ ℝ^{2m_{ρ'} × 2m_ρ}`, `L K = r K'` and
`M(r, L) = [[r B', L B], [B Lᵀ, B]] ≥ 0` (E.32)-(E.35); a value in `[0, ∞]`. -/
def rSDP {M M' ι : Type*} [Fintype M] [Fintype M'] (K : Matrix (M × Fin 2) ι ℝ)
    (K' : Matrix (M' × Fin 2) ι ℝ) (B : Matrix (M × Fin 2) (M × Fin 2) ℂ)
    (B' : Matrix (M' × Fin 2) (M' × Fin 2) ℂ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (L : Matrix (M' × Fin 2) (M × Fin 2) ℝ)
    (_ : 0 ≤ r ∧ L * K = r • K' ∧
      (Matrix.fromBlocks ((r : ℂ) • B') (L.map (fun x => (x : ℂ)) * B)
        (B * (L.map (fun x => (x : ℂ)))ᵀ) B).PosSemidef),
    ENNReal.ofReal r

end SymBreakQGT


