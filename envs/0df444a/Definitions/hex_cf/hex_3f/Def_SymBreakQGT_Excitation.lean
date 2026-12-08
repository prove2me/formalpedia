-- Prove2me | Definitions.hex_cf.hex_3f.Def_SymBreakQGT_Excitation
-- name    : SymBreakQGT_Excitation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:14:59.516594+00:00
-- url     : https://prove2.me/theorems/cf3f853e-4f0b-5d71-a4ba-df35fbebf719
-- title:
--   Excitation maps V_{λ,k}, J_{λ,≤N}, q_m, Δ_N, Γ_{r,s}, Fock ladder maps on tensors, C_ins, ε(k), E_N, ε*_N, (J.156), branch maps B^cre/diag/ann
-- statement:
--   # Multiparticle excitation maps and Gram defects (Appendix J 3)
--
--   Yamaguchi–Tajima, arXiv:2609.11926v3, Definition J.19 and Eqs. (J.117)-(J.129), (J.154)-(J.160),
--   (J.216)-(J.219) (SM pp. 68-77, PDF 78-87).
--
--   `K_hor` has the block-adapted orthonormal basis `e_j = E_kl`, `j = (k, l) ∈ J` (`JMode μ`), and
--   `D = dim K_hor = |J|`. An element of `K_hor^{⊗k} ⊗ E_λ` is written `Σ_α e_{α₁} ⊗ ⋯ ⊗ e_{α_k} ⊗ u_α`
--   with `u_α ∈ E_λ`, i.e. a family `u : (Fin k → J) → H^{⊗n}` with values in `E_λ` (`InE`); its norm is
--   `(Σ_α ‖u_α‖²)^{1/2}` (`tnorm`). `Sym^k K_hor ⊗ E_λ` is the set of permutation-invariant families
--   (`IsSymT`). `F_{≤N} ⊗ E_λ = ⊕_{k ≤ N} Sym^k K_hor ⊗ E_λ` is a family of such tensors indexed by `k ≤ N`.
--
--   * `Cj μ λ j = C_λ(e_j)`, `Aj μ λ j = A_λ(e_j)` (J.117).
--   * `Vexc μ λ k u = (k!)^{−1/2} Σ_α C_λ(e_{α₁}) ⋯ C_λ(e_{α_k}) u_α` — `V_{λ,k}` (J.118); `J_{λ,k}` is its
--     restriction to `Sym^k K_hor ⊗ E_λ`, `Jtr μ λ N ψ = Σ_{k≤N} J_{λ,k} ψ_k` (J.119).
--   * `opNormE k T` — the operator norm of a linear map `T` on `K_hor^{⊗k} ⊗ E_λ` (supremum of
--     `‖T u‖/‖u‖`); `qm μ λ m = max_{0≤k≤m} ‖V_{λ,k}‖` (after (J.129)).
--   * `DeltaN μ λ N = ‖J†_{λ,≤N} J_{λ,≤N} − I‖` (J.129), computed as
--     `sup_{ψ ≠ 0} |‖J_{λ,≤N}ψ‖² − ‖ψ‖²|/‖ψ‖²` over `F_{≤N} ⊗ E_λ` (the norm of the self-adjoint
--     `G − I` equals its numerical radius).
--   * `GammaNorm μ λ r s = ‖Γ_{r,s}‖`, `Γ_{r,s} = J†_{λ,r} J_{λ,s} − δ_{rs} I` (J.219), computed as
--     `sup |⟨J_{λ,r}φ, J_{λ,s}ψ⟩ − δ_{rs}⟨φ, ψ⟩|/(‖φ‖‖ψ‖)`; `GammaOffNorm μ λ N = ‖Σ_{r≠s} Γ_{r,s}‖`.
--   * `aDagT j`, `aT j` — the Fock creation/annihilation operators `a_j†`, `a_j` on symmetric tensors;
--     `aContr j` — the unsymmetrized contraction `a_j^{[k]}` (J.157); `slotSwap i` — `U_{τ_i}`;
--     `symT` — `P^{(k)}_sym ⊗ I`.
--   * `cXi μ = 8√2/δ_*` (J.115), `cIns μ = max{D C_Ξ, D^{3/2} C_Ξ, √D, D}` (J.128);
--     `eps0 α n k = n^{α−1} + k/n` (J.99); `epsK CD α n k = n^{−1/2}k² + √k ε̃₀(k) + n^{−1}k^{3/2} + n^{−1/2}k`
--     with `ε̃₀ = C_D ε₀` (J.216); `ENsum`, `EStar` — `E_N`, `ε*_N` (J.218);
--     `Standing156 μ CD Csc α n N` — the standing assumptions (J.156).
--   * `Bcre`, `Bdiag`, `Bann` — the branch maps (J.158)-(J.160).
--   * `hAct μ h x = h · x` (I.26) and `hTens` — `u_h^{⊗k} ⊗ π_λ(h)` (J.120); `DBound` — the bound (J.154)
--     with a given constant `C_D`.
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Definition J.19, Eqs. (J.117)-(J.129), (J.154)-(J.160), (J.216)-(J.219), SM pp. 68-77

import Mathlib
import Definitions.hex_29.hex_d3.Def_SymBreakQGT_SchurBlock

/-!
# Multiparticle excitation maps and Gram defects (Appendix J 3)

Yamaguchi–Tajima, arXiv:2609.11926v3, Definition J.19 and Eqs. (J.117)-(J.129), (J.154)-(J.160),
(J.216)-(J.219) (SM pp. 68-77, PDF 78-87).

`K_hor` has the block-adapted orthonormal basis `e_j = E_kl`, `j = (k, l) ∈ J` (`JMode μ`), and
`D = dim K_hor = |J|`. An element of `K_hor^{⊗k} ⊗ E_λ` is written `Σ_α e_{α₁} ⊗ ⋯ ⊗ e_{α_k} ⊗ u_α`
with `u_α ∈ E_λ`, i.e. a family `u : (Fin k → J) → H^{⊗n}` with values in `E_λ` (`InE`); its norm is
`(Σ_α ‖u_α‖²)^{1/2}` (`tnorm`). `Sym^k K_hor ⊗ E_λ` is the set of permutation-invariant families
(`IsSymT`). `F_{≤N} ⊗ E_λ = ⊕_{k ≤ N} Sym^k K_hor ⊗ E_λ` is a family of such tensors indexed by `k ≤ N`.

* `Cj μ λ j = C_λ(e_j)`, `Aj μ λ j = A_λ(e_j)` (J.117).
* `Vexc μ λ k u = (k!)^{−1/2} Σ_α C_λ(e_{α₁}) ⋯ C_λ(e_{α_k}) u_α` — `V_{λ,k}` (J.118); `J_{λ,k}` is its
  restriction to `Sym^k K_hor ⊗ E_λ`, `Jtr μ λ N ψ = Σ_{k≤N} J_{λ,k} ψ_k` (J.119).
* `opNormE k T` — the operator norm of a linear map `T` on `K_hor^{⊗k} ⊗ E_λ` (supremum of
  `‖T u‖/‖u‖`); `qm μ λ m = max_{0≤k≤m} ‖V_{λ,k}‖` (after (J.129)).
* `DeltaN μ λ N = ‖J†_{λ,≤N} J_{λ,≤N} − I‖` (J.129), computed as
  `sup_{ψ ≠ 0} |‖J_{λ,≤N}ψ‖² − ‖ψ‖²|/‖ψ‖²` over `F_{≤N} ⊗ E_λ` (the norm of the self-adjoint
  `G − I` equals its numerical radius).
* `GammaNorm μ λ r s = ‖Γ_{r,s}‖`, `Γ_{r,s} = J†_{λ,r} J_{λ,s} − δ_{rs} I` (J.219), computed as
  `sup |⟨J_{λ,r}φ, J_{λ,s}ψ⟩ − δ_{rs}⟨φ, ψ⟩|/(‖φ‖‖ψ‖)`; `GammaOffNorm μ λ N = ‖Σ_{r≠s} Γ_{r,s}‖`.
* `aDagT j`, `aT j` — the Fock creation/annihilation operators `a_j†`, `a_j` on symmetric tensors;
  `aContr j` — the unsymmetrized contraction `a_j^{[k]}` (J.157); `slotSwap i` — `U_{τ_i}`;
  `symT` — `P^{(k)}_sym ⊗ I`.
* `cXi μ = 8√2/δ_*` (J.115), `cIns μ = max{D C_Ξ, D^{3/2} C_Ξ, √D, D}` (J.128);
  `eps0 α n k = n^{α−1} + k/n` (J.99); `epsK CD α n k = n^{−1/2}k² + √k ε̃₀(k) + n^{−1}k^{3/2} + n^{−1/2}k`
  with `ε̃₀ = C_D ε₀` (J.216); `ENsum`, `EStar` — `E_N`, `ε*_N` (J.218);
  `Standing156 μ CD Csc α n N` — the standing assumptions (J.156).
* `Bcre`, `Bdiag`, `Bann` — the branch maps (J.158)-(J.160).
* `hAct μ h x = h · x` (I.26) and `hTens` — `u_h^{⊗k} ⊗ π_λ(h)` (J.120); `DBound` — the bound (J.154)
  with a given constant `C_D`.
-/

noncomputable section

open Matrix
open scoped ComplexOrder

attribute [local instance] Classical.propDecidable

namespace SymBreakQGT

variable {D : ℕ}

/-- `C_λ(e_j)` (J.117). -/
def Cj (μ : Fin D → ℝ) (lam : Fin D → ℕ) (j : JMode μ) : Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  Clam μ lam (Pi.single j 1)

/-- `A_λ(e_j)` (J.117). -/
def Aj (μ : Fin D → ℝ) (lam : Fin D → ℕ) (j : JMode μ) : Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  Alam μ lam (Pi.single j 1)

/-- Tensors in `K_hor^{⊗k} ⊗ H^{⊗n}`, as coefficient families over basis words `α : Fin k → J`. -/
abbrev TensK (μ : Fin D → ℝ) (lam : Fin D → ℕ) (k : ℕ) : Type :=
  (Fin k → JMode μ) → SlotIdx lam → ℂ

/-- `(Σ_α ‖u_α‖²)^{1/2}`. -/
def tnorm {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k : ℕ} (u : TensK μ lam k) : ℝ :=
  Real.sqrt (∑ α, ∑ x, ‖u α x‖ ^ 2)

/-- The inner product `Σ_α ⟨u_α, v_α⟩`. -/
def tinner {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k : ℕ} (u v : TensK μ lam k) : ℂ :=
  ∑ α, ∑ x, star (u α x) * v α x

/-- The inner product `⟨u, v⟩ = Σ_x ū_x v_x` on `H^{⊗n}`. -/
def vinner {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ := ∑ x, star (u x) * v x

/-- Values in `E_λ`: `u ∈ K_hor^{⊗k} ⊗ E_λ`. -/
def InE (μ : Fin D → ℝ) (lam : Fin D → ℕ) {k : ℕ} (u : TensK μ lam k) : Prop :=
  ∀ α, u α ∈ Elam μ lam

/-- Symmetric tensors: `u ∈ Sym^k K_hor ⊗ H^{⊗n}`. -/
def IsSymT {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k : ℕ} (u : TensK μ lam k) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) α, u (α ∘ σ) = u α

/-- `C_λ(e_{α₁}) ⋯ C_λ(e_{α_k})`. -/
def chainC (μ : Fin D → ℝ) (lam : Fin D → ℕ) {k : ℕ} (α : Fin k → JMode μ) :
    Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  (List.ofFn fun i => Cj μ lam (α i)).prod

/-- The multiparticle excitation map `V_{λ,k}` (J.118). -/
def Vexc (μ : Fin D → ℝ) (lam : Fin D → ℕ) (k : ℕ) (u : TensK μ lam k) : SlotIdx lam → ℂ :=
  ((Real.sqrt (Nat.factorial k) : ℂ)⁻¹) • ∑ α, chainC μ lam α *ᵥ u α

/-- The operator norm of a map `T` on `K_hor^{⊗k} ⊗ E_λ` into `H^{⊗n}`. -/
def opNormE (μ : Fin D → ℝ) (lam : Fin D → ℕ) (k : ℕ) (T : TensK μ lam k → SlotIdx lam → ℂ) : ℝ :=
  sSup (insert 0 {r | ∃ u : TensK μ lam k, InE μ lam u ∧ u ≠ 0 ∧ r = vnorm (T u) / tnorm u})

/-- The operator norm of a map `T` on `Sym^k K_hor ⊗ E_λ` into `H^{⊗n}`. -/
def opNormSymE (μ : Fin D → ℝ) (lam : Fin D → ℕ) (k : ℕ) (T : TensK μ lam k → SlotIdx lam → ℂ) : ℝ :=
  sSup (insert 0 {r | ∃ u : TensK μ lam k, InE μ lam u ∧ IsSymT u ∧ u ≠ 0 ∧
    r = vnorm (T u) / tnorm u})

/-- `q_m = max_{0≤k≤m} ‖V_{λ,k}‖`. -/
def qm (μ : Fin D → ℝ) (lam : Fin D → ℕ) (m : ℕ) : ℝ :=
  ⨆ k : Fin (m + 1), opNormE μ lam k (Vexc μ lam k)

/-- Elements of `F_{≤N} ⊗ E_λ`: families of symmetric tensors `ψ_k`, `k ≤ N`. -/
abbrev FockE (μ : Fin D → ℝ) (lam : Fin D → ℕ) (N : ℕ) : Type := ∀ k : Fin (N + 1), TensK μ lam k

/-- `ψ ∈ F_{≤N} ⊗ E_λ`. -/
def InFockE (μ : Fin D → ℝ) (lam : Fin D → ℕ) {N : ℕ} (ψ : FockE μ lam N) : Prop :=
  ∀ k, InE μ lam (ψ k) ∧ IsSymT (ψ k)

/-- `‖ψ‖ = (Σ_k ‖ψ_k‖²)^{1/2}`. -/
def fnorm {μ : Fin D → ℝ} {lam : Fin D → ℕ} {N : ℕ} (ψ : FockE μ lam N) : ℝ :=
  Real.sqrt (∑ k, tnorm (ψ k) ^ 2)

/-- `J_{λ,≤N} ψ = Σ_{k≤N} J_{λ,k} ψ_k` (J.119). -/
def Jtr (μ : Fin D → ℝ) (lam : Fin D → ℕ) (N : ℕ) (ψ : FockE μ lam N) : SlotIdx lam → ℂ :=
  ∑ k : Fin (N + 1), Vexc μ lam k (ψ k)

/-- `Δ_N = ‖J†_{λ,≤N} J_{λ,≤N} − I‖` (J.129) as the numerical radius of the self-adjoint `G − I`. -/
def DeltaN (μ : Fin D → ℝ) (lam : Fin D → ℕ) (N : ℕ) : ℝ :=
  sSup (insert 0 {r | ∃ ψ : FockE μ lam N, InFockE μ lam ψ ∧ fnorm ψ ≠ 0 ∧
    r = |vnorm (Jtr μ lam N ψ) ^ 2 - fnorm ψ ^ 2| / fnorm ψ ^ 2})

/-- `‖Γ_{r,s}‖`, `Γ_{r,s} = J†_{λ,r} J_{λ,s} − δ_{rs} I` (J.219). -/
def GammaNorm (μ : Fin D → ℝ) (lam : Fin D → ℕ) (r s : ℕ) : ℝ :=
  sSup (insert 0 {t | ∃ (φ : TensK μ lam r) (ψ : TensK μ lam s), InE μ lam φ ∧ IsSymT φ ∧
    InE μ lam ψ ∧ IsSymT ψ ∧ φ ≠ 0 ∧ ψ ≠ 0 ∧
    t = ‖vinner (Vexc μ lam r φ) (Vexc μ lam s ψ) -
      (if h : r = s then tinner φ (h ▸ ψ) else 0)‖ / (tnorm φ * tnorm ψ)})

/-- `‖Γ^off_N‖ = ‖Σ_{1≤r,s≤N, r≠s} Γ_{r,s}‖` on `F_{≤N} ⊗ E_λ`. -/
def GammaOffNorm (μ : Fin D → ℝ) (lam : Fin D → ℕ) (N : ℕ) : ℝ :=
  sSup (insert 0 {t | ∃ φ ψ : FockE μ lam N, InFockE μ lam φ ∧ InFockE μ lam ψ ∧
    fnorm φ ≠ 0 ∧ fnorm ψ ≠ 0 ∧
    t = ‖∑ r : Fin (N + 1), ∑ s : Fin (N + 1),
      (if 1 ≤ (r : ℕ) ∧ 1 ≤ (s : ℕ) ∧ r ≠ s then
        vinner (Vexc μ lam r (φ r)) (Vexc μ lam s (ψ s)) else 0)‖ / (fnorm φ * fnorm ψ)})

/-- The Fock creation operator `a_j† : Sym^m K_hor ⊗ E → Sym^{m+1} K_hor ⊗ E`:
`(a_j† u)_α = (m+1)^{−1/2} Σ_i [α_i = j] u_{α ∖ i}`. -/
def aDagT {μ : Fin D → ℝ} {lam : Fin D → ℕ} {m : ℕ} (j : JMode μ) (u : TensK μ lam m) :
    TensK μ lam (m + 1) :=
  fun α => ((Real.sqrt (m + 1) : ℂ)⁻¹) •
    ∑ i : Fin (m + 1), if α i = j then u (α ∘ i.succAbove) else 0

/-- The Fock annihilation operator on symmetric tensors, `(a_j u)_β = √(m+1) u_{(j, β)}`. -/
def aT {μ : Fin D → ℝ} {lam : Fin D → ℕ} {m : ℕ} (j : JMode μ) (u : TensK μ lam (m + 1)) :
    TensK μ lam m :=
  fun β => (Real.sqrt (m + 1) : ℂ) • u (Fin.cons j β)

/-- The unsymmetrized contraction `a_j^{[m+1]}` (J.157):
`(a_j^{[m+1]} u)_β = (m+1)^{−1/2} Σ_i u_{β with j inserted at slot i}`. -/
def aContr {μ : Fin D → ℝ} {lam : Fin D → ℕ} {m : ℕ} (j : JMode μ) (u : TensK μ lam (m + 1)) :
    TensK μ lam m :=
  fun β => ((Real.sqrt (m + 1) : ℂ)⁻¹) • ∑ i : Fin (m + 1), u (Fin.insertNth i j β)

/-- `U_{τ_i}` (exchange of slots `i`, `i+1`), acting as `(U_{τ_i} u)_α = u_{α ∘ τ_i}`. -/
def slotSwap {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k : ℕ} (i j : Fin k) (u : TensK μ lam k) :
    TensK μ lam k :=
  fun α => u (α ∘ Equiv.swap i j)

/-- `P^{(k)}_sym ⊗ I = (1/k!) Σ_σ U_σ`. -/
def symT {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k : ℕ} (u : TensK μ lam k) : TensK μ lam k :=
  fun α => ((Nat.factorial k : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin k), u (α ∘ σ)

/-- `C_Ξ = 8√2/δ_*` (J.115). -/
def cXi {d : Type} [Fintype d] (μ : d → ℝ) : ℝ := 8 * Real.sqrt 2 / deltaStar μ

/-- `C_ins = max{D C_Ξ, D^{3/2} C_Ξ, √D, D}`, `D = dim K_hor` (J.128). -/
def cIns {d : Type} [Fintype d] [DecidableEq d] (μ : d → ℝ) : ℝ :=
  let Dk : ℝ := Fintype.card (JMode μ)
  max (Dk * cXi μ) (max (Dk ^ (3 / 2 : ℝ) * cXi μ) (max (Real.sqrt Dk) Dk))

/-- `ε₀(k) = n^{α−1} + k/n` (J.99). -/
def eps0 (α : ℝ) (n k : ℕ) : ℝ := (n : ℝ) ^ (α - 1) + k / n

/-- `ε(k) = n^{−1/2}k² + √k ε̃₀(k) + n^{−1}k^{3/2} + n^{−1/2}k`, `ε̃₀ = C_D ε₀` (J.216). -/
def epsK (CD α : ℝ) (n k : ℕ) : ℝ :=
  (n : ℝ) ^ (-(1 / 2 : ℝ)) * k ^ 2 + Real.sqrt k * (CD * eps0 α n k) +
    (n : ℝ)⁻¹ * (k : ℝ) ^ (3 / 2 : ℝ) + (n : ℝ) ^ (-(1 / 2 : ℝ)) * k

/-- `E_N = Σ_{k=1}^N ε(k)` (J.218). -/
def ENsum (CD α : ℝ) (n N : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 N, epsK CD α n k

/-- `ε*_N = max_{1≤k≤N} ε(k)` (J.218). -/
def EStar (CD α : ℝ) (n N : ℕ) : ℝ := ⨆ k : Finset.Icc 1 N, epsK CD α n k

/-- The standing smallness assumptions (J.156):
`max_{1≤k≤N} {ε̃₀(k) + k(n^{−1} + n^{−1/2})} ≤ C_sc` and `C_ins n^{−1/2} √N ≤ 1/2`. -/
def Standing156 (μ : Fin D → ℝ) (CD Csc α : ℝ) (n N : ℕ) : Prop :=
  (∀ k ∈ Finset.Icc 1 N, CD * eps0 α n k + k * ((n : ℝ)⁻¹ + (n : ℝ) ^ (-(1 / 2 : ℝ))) ≤ Csc) ∧
    cIns μ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt N ≤ 1 / 2

/-- `Σ_i C(x₁) ⋯ C(x_{i−1}) X_i C(x_{i+1}) ⋯ C(x_k)` applied to `u_α`, with `X_i = F(α_i)`. -/
def branch (μ : Fin D → ℝ) (lam : Fin D → ℕ) (k : ℕ)
    (F : JMode μ → Matrix (SlotIdx lam) (SlotIdx lam) ℂ) (u : TensK μ lam k) : SlotIdx lam → ℂ :=
  ((Real.sqrt (Nat.factorial k) : ℂ)⁻¹) • ∑ α, ∑ i : Fin k,
    (List.ofFn fun t : Fin k => if t < i then Cj μ lam (α t) else if t = i then F (α t)
      else Cj μ lam (α t)).prod *ᵥ u α

/-- `B^cre_{j,k}` (J.158): the inserted factor is `C_λ(Ξ₂(ē_j, x_i))`. -/
def Bcre (μ : Fin D → ℝ) (lam : Fin D → ℕ) (n : ℕ) (j : JMode μ) (k : ℕ) (u : TensK μ lam k) :
    SlotIdx lam → ℂ :=
  branch μ lam k (fun a => Clam μ lam (Xi2 μ lam n (Pi.single j 1) (Pi.single a 1))) u

/-- `B^diag_{j,k}` (J.159): the inserted factor is `D_λ(ē_j, x_i)`. -/
def Bdiag (μ : Fin D → ℝ) (lam : Fin D → ℕ) (j : JMode μ) (k : ℕ) (u : TensK μ lam k) :
    SlotIdx lam → ℂ :=
  branch μ lam k (fun a => Dlam μ lam (Pi.single j 1) (Pi.single a 1)) u

/-- `B^ann_{j,k}` (J.160): the inserted factor is `A^lin_λ(Ξ₃(ē_j, x_i))`. -/
def Bann (μ : Fin D → ℝ) (lam : Fin D → ℕ) (n : ℕ) (j : JMode μ) (k : ℕ) (u : TensK μ lam k) :
    SlotIdx lam → ℂ :=
  branch μ lam k (fun a => Alin μ lam (Xi3 μ lam n (Pi.single j 1) (Pi.single a 1))) u

/-- The action `h · x` of the stabilizer on `K_hor` in coordinates: `ℓ(h · x) = h ℓ(x) h†` (I.26),
`ℓ(x) = Σ x_kl |e_l⟩⟨e_k|`. -/
def hAct (μ : Fin D → ℝ) (h : Matrix (Fin D) (Fin D) ℂ) (x : JMode μ → ℂ) : JMode μ → ℂ :=
  fun j => (h * (∑ i : JMode μ, x i • Matrix.single i.1.2 i.1.1 (1 : ℂ)) * hᴴ) j.1.2 j.1.1

/-- `(u_h^{⊗k} ⊗ π_λ(h)) u` (J.120): `(·)_α = Σ_β Π_i (u_h)_{α_i β_i} π_λ(h) u_β`,
`(u_h)_{ab} = (h · e_b)_a`. -/
def hTens (μ : Fin D → ℝ) (lam : Fin D → ℕ) (h : Matrix (Fin D) (Fin D) ℂ) {k : ℕ}
    (u : TensK μ lam k) : TensK μ lam k :=
  fun α => cellPow lam h *ᵥ ∑ β : Fin k → JMode μ,
    (∏ i, hAct μ h (Pi.single (β i) 1) (α i)) • u β

/-- The bound (J.154): `‖D_λ(ū, x)|_{F_kH_λ}‖ ≤ C_D ‖u‖‖x‖ ε₀(k)` for all `k`, `u`, `x`. -/
def DBound (μ : Fin D → ℝ) (lam : Fin D → ℕ) (CD α : ℝ) (n : ℕ) : Prop :=
  ∀ (k : ℕ) (u x : JMode μ → ℂ), ∀ ψ ∈ Fk μ lam k,
    vnorm (Dlam μ lam u x *ᵥ ψ) ≤ CD * khorNorm u * khorNorm x * eps0 α n k * vnorm ψ

end SymBreakQGT


