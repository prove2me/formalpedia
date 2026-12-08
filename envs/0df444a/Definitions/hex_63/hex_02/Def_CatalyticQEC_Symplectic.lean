-- Prove2me | Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
-- name    : CatalyticQEC_Symplectic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:50:33.62466+00:00
-- url     : https://prove2.me/theorems/6302ffb3-a6e3-5bee-b2c3-0716b065d685
-- title:
--   Binary symplectic space (Z₂)^{2n}: symplectic product, complement, iso part, symplectic bases, weight, [[n,k;c]] parameters and distance
-- statement:
--   Qubits are labelled by a finite type $\iota$ ($\iota=\mathrm{Fin}\,n$ for $n$ qubits). A vector of $(\mathbb Z_2)^{2n}$ is $u=(z|x)$, a pair of binary vectors, Z-part first (p. 5).
--
--   - `sp u v` $=u\odot v^T=zx'^T-z'x^T$ (p. 5); `spForm` is the same as a bilinear form.
--   - `perp W` $=W^\perp=\{w: w\odot u^T=0\ \forall u\in W\}$ (p. 13); `iso W` $=W\cap W^\perp$, the isotropic part $\mathrm{iso}(W)$ (Theorem 1.1 and Remark, p. 6).
--   - `IsSymplecticSubspace W`: no nonzero $v\in W$ is orthogonal to all of $W$ ((3), p. 5); `IsIsotropic W`: $W\subseteq W^\perp$ (p. 6).
--   - `stdG i` $=g_i=(e_i|0)$, `stdH i` $=h_i=(0|e_i)$ (p. 6).
--   - `IsSymplecticBasis u v`: $u_i\odot u_j=0$, $v_i\odot v_j=0$, $u_i\odot v_j=\delta_{ij}$, and the $u_i,v_i$ form a basis ((4)-(8), p. 6).
--   - `IsSymplectomorphism Υ`: a linear isomorphism with $\Upsilon(u)\odot\Upsilon(v)^T=u\odot v^T$ ((11), p. 7).
--   - `wt u` $=\mathrm{wt}(z\vee x)$ (p. 17); `syndrome H w` $=H\odot w^T$ ((34), p. 15).
--   - `IsCodeParams n k c C`: $C\le(\mathbb Z_2)^{2n}$ is the symplectic code of an $[[n,k;c]]$ code, $\dim C=n+k-c$ and $c=\tfrac12\dim\mathrm{symp}(C^\perp)=\tfrac12(\dim C^\perp-\dim\mathrm{iso}(C^\perp))$ (pp. 15, 17), written without subtraction.
--   - `HasDistance C d`: every nonzero $u$ with $\mathrm{wt}(u)<d$ has $u\notin C$ or $u\in\mathrm{iso}(C^\perp)$ (Sec. 2.4, p. 17; the paper's distance is the largest such $d$). `IsNondegDist C d`: every nonzero $u\in C$ has $\mathrm{wt}(u)\ge d$ (non-degenerate).
-- source:
--   arXiv:quant-ph/0608027v2, Sec. 1.1-1.3 (pp. 4-7), Sec. 2.3-2.4 (pp. 15, 17)

import Mathlib

/-!
# Binary symplectic space `(Z₂)^{2n}`, symplectic codes, weight and distance

Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2,
Sec. 1.1-1.3 (pp. 4-7), Sec. 2.3 (p. 15), Sec. 2.4 (p. 17).

Qubits are labelled by a finite type `ι` (`ι = Fin n` for `n` qubits). A binary vector is
`u = (z|x)`, a pair of `ι → ZMod 2` vectors, **Z-part first** (p. 5). The symplectic product is
`u ⊙ v^T = z x'^T - z' x^T` (p. 5).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace CatalyticQEC

/-- Binary words `ι → Z₂` (row vectors `z`, `x` of p. 5; also computational basis labels of qubits). -/
abbrev Bits (ι : Type) := ι → ZMod 2

/-- The space `(Z₂)^{2n}` of p. 5: `u = (z|x)` with `u.1 = z` (Z-part) and `u.2 = x` (X-part). -/
abbrev SympVec (ι : Type) := Bits ι × Bits ι

variable {ι : Type} [Fintype ι]

/-- The symplectic product `u ⊙ v^T = z x'^T - z' x^T` for `u = (z|x)`, `v = (z'|x')` (p. 5). -/
def sp (u v : SympVec ι) : ZMod 2 :=
  ∑ i, (u.1 i * v.2 i - v.1 i * u.2 i)

/-- The symplectic product as a bilinear form on `(Z₂)^{2n}`. -/
def spForm : LinearMap.BilinForm (ZMod 2) (SympVec ι) :=
  LinearMap.mk₂ (ZMod 2) sp
    (fun a b c => by
      simp only [sp, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring))
    (fun r a b => by
      simp only [sp, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring))
    (fun a b c => by
      simp only [sp, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring))
    (fun r a b => by
      simp only [sp, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring))

/-- The symplectic complement `V^⊥ = {w : w ⊙ u^T = 0 ∀ u ∈ V}` (p. 13). -/
def perp (W : Submodule (ZMod 2) (SympVec ι)) : Submodule (ZMod 2) (SympVec ι) :=
  spForm.orthogonal W

/-- `iso(V) = V ∩ V^⊥`, the isotropic part of `V` (the radical; Theorem 1.1 and the Remark, p. 6). -/
def iso (W : Submodule (ZMod 2) (SympVec ι)) : Submodule (ZMod 2) (SympVec ι) :=
  W ⊓ perp W

/-- A subspace is symplectic (p. 5, (3)) if no nonzero `v ∈ V` has `v ⊙ u^T = 0` for all `u ∈ V`. -/
def IsSymplecticSubspace (W : Submodule (ZMod 2) (SympVec ι)) : Prop :=
  W ⊓ perp W = ⊥

/-- A subspace is isotropic (p. 6) if every `v ∈ V` has `v ⊙ u^T = 0` for all `u ∈ V`. -/
def IsIsotropic (W : Submodule (ZMod 2) (SympVec ι)) : Prop :=
  W ≤ perp W

/-- Standard basis vector `g_i = (e_i|0)` (p. 6); `N_{g_i}` is `Z` on qubit `i`. -/
def stdG [DecidableEq ι] (i : ι) : SympVec ι := (Pi.single i 1, 0)

/-- Standard basis vector `h_i = (0|e_i)` (p. 6); `N_{h_i}` is `X` on qubit `i`. -/
def stdH [DecidableEq ι] (i : ι) : SympVec ι := (0, Pi.single i 1)

/-- A symplectic basis of `(Z₂)^{2n}` made of hyperbolic pairs `(u_i, v_i)`, `i ∈ κ` (p. 6, (4)-(8)):
`u_i ⊙ u_j = 0`, `v_i ⊙ v_j = 0`, `u_i ⊙ v_j = δ_ij`, and the `2|κ|` vectors form a basis. -/
def IsSymplecticBasis {κ : Type} [DecidableEq κ] (u v : κ → SympVec ι) : Prop :=
  (∀ i j, sp (u i) (u j) = 0) ∧ (∀ i j, sp (v i) (v j) = 0) ∧
  (∀ i j, sp (u i) (v j) = if i = j then 1 else 0) ∧
  LinearIndependent (ZMod 2) (Sum.elim u v) ∧
  Submodule.span (ZMod 2) (Set.range (Sum.elim u v)) = ⊤

/-- A symplectomorphism (p. 7, (11)): a linear isomorphism with `Υ(u) ⊙ Υ(v)^T = u ⊙ v^T`. -/
def IsSymplectomorphism (Υ : SympVec ι ≃ₗ[ZMod 2] SympVec ι) : Prop :=
  ∀ u v, sp (Υ u) (Υ v) = sp u v

/-- The weight `wt(u) = wt(z ∨ x)` (p. 17): the number of qubits on which `N_u` is not `I`. -/
def wt (u : SympVec ι) : ℕ :=
  (Finset.univ.filter (fun i => u.1 i ≠ 0 ∨ u.2 i ≠ 0)).card

/-- The syndrome `H ⊙ w^T` of `w` for a parity check matrix `H` with rows `H r` (Eq. (34), p. 15). -/
def syndrome {ρ : Type} (H : ρ → SympVec ι) (w : SympVec ι) : ρ → ZMod 2 :=
  fun r => sp (H r) w

/-- `C ≤ (Z₂)^{2n}` is the symplectic code of an `[[n, k; c]]` EAQEC code (Sec. 2.3, p. 15;
Sec. 2.4, p. 17): `dim C = n + k - c` and `c = ½ dim symp(C^⊥) = ½ (dim C^⊥ - dim iso(C^⊥))`.
(Stated without subtraction: `dim C + c = n + k` and `2c + dim iso(C^⊥) = dim C^⊥`.) -/
def IsCodeParams (n k c : ℕ) (C : Submodule (ZMod 2) (SympVec (Fin n))) : Prop :=
  Module.finrank (ZMod 2) C + c = n + k ∧
  2 * c + Module.finrank (ZMod 2) (iso (perp C)) = Module.finrank (ZMod 2) (perp C)

/-- Distance at least `d` (Sec. 2.4, p. 17): every nonzero `u` of weight `< d` satisfies
i) `u ∉ C` or ii) `u ∈ iso(C^⊥)`. (The paper's distance is the maximal such `d`.) -/
def HasDistance {n : ℕ} (C : Submodule (ZMod 2) (SympVec (Fin n))) (d : ℕ) : Prop :=
  ∀ u : SympVec (Fin n), u ≠ 0 → wt u < d → u ∉ C ∨ u ∈ iso (perp C)

/-- Non-degenerate distance at least `d` (Sec. 2.4, p. 17; proof of Prop. 3.1, p. 19): condition ii)
is never invoked, i.e. every nonzero `u ∈ C` has `wt(u) ≥ d`. -/
def IsNondegDist {n : ℕ} (C : Submodule (ZMod 2) (SympVec (Fin n))) (d : ℕ) : Prop :=
  ∀ u ∈ C, u ≠ 0 → d ≤ wt u

end CatalyticQEC


