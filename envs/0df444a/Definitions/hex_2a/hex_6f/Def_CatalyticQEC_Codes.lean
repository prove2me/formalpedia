-- Prove2me | Definitions.hex_2a.hex_6f.Def_CatalyticQEC_Codes
-- name    : CatalyticQEC_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:14.499781+00:00
-- url     : https://prove2.me/theorems/2a6f8be2-aea9-5d99-a0f1-c9b6bd426395
-- title:
--   The canonical code U₀, the matrices F, B, H, H_aug, the error set S₀ and protocol bookkeeping
-- statement:
--   Alice's qubits in the canonical code are labelled `CanonReg k ℓ c` $=\mathrm{Fin}\,k\oplus\mathrm{Fin}\,\ell\oplus\mathrm{Fin}\,c$ (message | ancilla | ebit halves, p. 12); Bob holds $c$ qubits. Rows of $F$, $H$, $B$, $H_{\mathrm{aug}}$ are labelled `RowIdx ℓ c` $=\mathrm{Fin}\,\ell\oplus\mathrm{Fin}\,c\oplus\mathrm{Fin}\,c$ ($\ell$ isotropic rows, then $c$ Z-type and $c$ X-type rows, top to bottom).
--
--   - `hRows u v` $=R=(u_{k+1},\dots,u_n,v_{k+\ell+1},\dots,v_n)$, the rows of $H$ (p. 15), for a symplectic basis indexed like the canonical register; `hIRows u v` the rows of $H_I$.
--   - `IsParityCheckBasis C u v`: $(u_i,v_i)$ is a symplectic basis and $R$ is a basis of $C^\perp$ (the data of Theorem 2.4, p. 15).
--   - `bobRow r`: the rows of $B$ ((27), p. 14) on Bob's qubits: $0$; $(e_j|0)$; $(0|e_j)$.
--   - `augOp H r` $=N_{H_r}\otimes N_{B_r}$, the operators $G$ of a row of $H_{\mathrm{aug}}=(H,B)$.
--   - `canonF` $=F=(F_I;F_S)$ ((24)-(26)); `canonU0` $=U_0:|\phi\rangle|\Phi\rangle^{\otimes c}_A\mapsto|\phi\rangle|0\rangle^{\otimes\ell}|\Phi\rangle^{\otimes c}_A$ ((20)); `canonEnc` $=(U_0\otimes1_B)U_{\mathrm{app}}$.
--   - `s0Error α β a b a₁ a₂` $=(\alpha(a,a_1,a_2),b,a_2|\beta(a,a_1,a_2),a,a_1)$ and `S0 α β` the set $S_0$ of (21).
--   - `cobitIso M`: the cobit channel $\Delta:|a\rangle\mapsto|a\rangle_A|a\rangle_B$ (p. 22).
--   - `bobView`, `errMid`: regroup Alice's kept register, the channel register and Bob's ebit halves, and apply a Pauli error to the channel register (protocols of Sec. 5).
--   - `padFirst m' w`: a vector on $c$ qubits on the first $c$ of $c+m'$ qubits (for $B'=\Upsilon(B)$, p. 21).
-- source:
--   arXiv:quant-ph/0608027v2, Sec. 2.2-2.3 (pp. 12-15), Sec. 4-5 (pp. 21-24)

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels

/-!
# The canonical code, the parity check matrices `F`, `B`, `H`, `H_aug`, and protocol bookkeeping

Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2,
Sec. 2.2 (pp. 12-14), Sec. 2.3 (p. 15), Sec. 5 (pp. 21-24).

**Registers.** The canonical code (p. 12) has Alice's `n = k + ℓ + c` qubits in the order
message (`k`) | ancilla (`ℓ`) | ebit halves (`c`); they are labelled by `Fin k ⊕ Fin ℓ ⊕ Fin c`.
Bob holds `c` qubits `Fin c`; Alice's ebit half `j` is paired with Bob's qubit `j`.

**Rows.** The rows of `F = (F_I; F_S)` ((24)-(26)), of `H` (p. 15) and of `B` ((27)) are indexed by
`Fin ℓ ⊕ Fin c ⊕ Fin c`: the `ℓ` rows of the isotropic block, then the `c` "Z-type" rows, then the
`c` "X-type" rows, in the paper's top-to-bottom order.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- Alice's qubits in the canonical code: message `Fin k`, ancillas `Fin ℓ`, ebit halves `Fin c`. -/
abbrev CanonReg (k ℓ c : ℕ) := Fin k ⊕ Fin ℓ ⊕ Fin c

/-- Row labels of `F`, `H`, `B`, `H_aug`: `ℓ` isotropic rows, then `c` + `c` symplectic rows. -/
abbrev RowIdx (ℓ c : ℕ) := Fin ℓ ⊕ Fin c ⊕ Fin c

/-- The rows of `H` (p. 15) from a symplectic basis `(u_i, v_i)` indexed like the canonical register
(`u (inl i)` = `u_i`, `i ≤ k`; `u (inr (inl i))` = `u_{k+i}`; `u (inr (inr j))` = `u_{k+ℓ+j}`):
`R = (u_{k+1}, …, u_n, v_{k+ℓ+1}, …, v_n)` in this order. The first `ℓ` rows form `H_I`. -/
def hRows {ι : Type} {k ℓ c : ℕ} (u v : CanonReg k ℓ c → SympVec ι) : RowIdx ℓ c → SympVec ι
  | Sum.inl i => u (Sum.inr (Sum.inl i))
  | Sum.inr (Sum.inl j) => u (Sum.inr (Sum.inr j))
  | Sum.inr (Sum.inr j) => v (Sum.inr (Sum.inr j))

/-- The rows of `H_I` (the first `ℓ` rows of `H`). -/
def hIRows {ι : Type} {k ℓ c : ℕ} (u v : CanonReg k ℓ c → SympVec ι) : Fin ℓ → SympVec ι :=
  fun i => hRows u v (Sum.inl i)

/-- The data of Theorem 2.4 (p. 15): `(u_i, v_i)` is a symplectic basis of `(Z₂)^{2n}` and the ordered
set `R = (u_{k+1}, …, u_n, v_{k+ℓ+1}, …, v_n)` (the rows of `H`) is a basis of `C^⊥`. -/
def IsParityCheckBasis {n k ℓ c : ℕ} (C : Submodule (ZMod 2) (SympVec (Fin n)))
    (u v : CanonReg k ℓ c → SympVec (Fin n)) : Prop :=
  IsSymplecticBasis u v ∧ LinearIndependent (ZMod 2) (hRows u v) ∧
  Submodule.span (ZMod 2) (Set.range (hRows u v)) = perp C

/-- The rows of `B` ((27), p. 14) on Bob's `c` qubits, as `(z|x)` vectors: zero on the `ℓ` isotropic rows,
`(e_j|0)` (Bob's `Z_j`) on the `j`-th Z-type row, `(0|e_j)` (Bob's `X_j`) on the `j`-th X-type row. -/
def bobRow {ℓ c : ℕ} : RowIdx ℓ c → SympVec (Fin c)
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl j) => stdG j
  | Sum.inr (Sum.inr j) => stdH j

/-- The operators `G = {N_w : w a row of H_aug}`, `H_aug = (H, B)` (p. 15): for row `r`,
`N_{H_r} ⊗ N_{B_r}` on Alice's `n` qubits and Bob's `c` qubits. -/
def augOp {ι : Type} [Fintype ι] {ℓ c : ℕ} (H : RowIdx ℓ c → SympVec ι) (r : RowIdx ℓ c) :
    Matrix (Bits ι × Bits (Fin c)) (Bits ι × Bits (Fin c)) ℂ :=
  pauli2 (H r, bobRow r)

/-- The rows of `F = (F_I; F_S)` ((24)-(26), p. 13): `F_I` has `Z` on ancilla `i`, `F_S` has `Z`, then
`X`, on Alice's ebit half `j`. (These are `hRows` of the standard basis `(g_i, h_i)`.) -/
def canonF (k ℓ c : ℕ) : RowIdx ℓ c → SympVec (CanonReg k ℓ c) :=
  hRows (fun i => stdG i) (fun i => stdH i)

/-- The canonical encoding `U_0 : |ϕ⟩|Φ⟩^{⊗c}_A ↦ |ϕ⟩|0⟩^{⊗ℓ}|Φ⟩^{⊗c}_A` ((20), p. 12), acting on the
message and Alice's ebit halves. -/
def canonU0 (k ℓ c : ℕ) : Matrix (Bits (CanonReg k ℓ c)) (Bits (Fin k) × Bits (Fin c)) ℂ :=
  fun x p =>
    if (fun i => x (Sum.inl i)) = p.1 ∧ (fun i => x (Sum.inr (Sum.inl i))) = 0 ∧
        (fun j => x (Sum.inr (Sum.inr j))) = p.2 then 1 else 0

/-- `(U_0 ⊗ 1_B) U_app : |ϕ⟩ ↦ |ϕ⟩|0⟩^{⊗ℓ}|Φ⟩^{⊗c}` (the canonical code with its ebits). -/
def canonEnc (k ℓ c : ℕ) : Matrix (Bits (CanonReg k ℓ c) × Bits (Fin c)) (Bits (Fin k)) ℂ :=
  eaEncIso (canonU0 k ℓ c)

/-- The canonical error `u = (α(a,a₁,a₂), b, a₂ | β(a,a₁,a₂), a, a₁)` of (21)-(22), p. 12. -/
def s0Error {k ℓ c : ℕ}
    (α β : (Fin ℓ → ZMod 2) × (Fin c → ZMod 2) × (Fin c → ZMod 2) → (Fin k → ZMod 2))
    (a b : Fin ℓ → ZMod 2) (a₁ a₂ : Fin c → ZMod 2) : SympVec (CanonReg k ℓ c) :=
  (Sum.elim (α (a, a₁, a₂)) (Sum.elim b a₂), Sum.elim (β (a, a₁, a₂)) (Sum.elim a a₁))

/-- The canonical error set `S_0` of (21), p. 12. -/
def S0 {k ℓ c : ℕ}
    (α β : (Fin ℓ → ZMod 2) × (Fin c → ZMod 2) × (Fin c → ZMod 2) → (Fin k → ZMod 2)) :
    Set (SympVec (CanonReg k ℓ c)) :=
  {u | ∃ a b a₁ a₂, u = s0Error α β a b a₁ a₂}

/-- The cobit (coherent bit) channel `Δ : |a⟩_A ↦ |a⟩_A |a⟩_B` on a register with basis `M` (p. 22),
an isometry `ℂ^M → ℂ^M ⊗ ℂ^M`. -/
def cobitIso (M : Type) [DecidableEq M] : Matrix (M × M) M ℂ :=
  fun p a => if p.1 = a ∧ p.2 = a then 1 else 0

/-- Regroup a three-party output `((X × Y) × Z)` as `((Y × Z) × X)`: `X` = Alice's kept register,
`Y` = the channel output (now Bob's), `Z` = Bob's ebit halves. Bob's decoder then acts on `Y × Z` with
`X` untouched. -/
def bobView {X Y Z K : Type} (W : Matrix ((X × Y) × Z) K ℂ) : Matrix ((Y × Z) × X) K ℂ :=
  W.submatrix (fun p => ((p.2, p.1.1), p.1.2)) id

/-- The Pauli error `N` on the middle (channel) register of `((X × chan) × Z)`. -/
def errMid {X Z ι : Type} [Fintype ι] [DecidableEq X] [DecidableEq Z] (N : Op ι) :
    Matrix ((X × Bits ι) × Z) ((X × Bits ι) × Z) ℂ :=
  ((1 : Matrix X X ℂ) ⊗ₖ N) ⊗ₖ (1 : Matrix Z Z ℂ)

/-- A vector on `c` qubits read as a vector on the first `c` of `c + m'` qubits (zero on the last `m'`);
used for `B' = Υ(B)` in the seed construction (Sec. 4, p. 21), where `B`'s `2c` columns are the `(z|x)`
coordinates of qubits `1, …, c` of `(Z₂)^{2n'}`. -/
def padFirst {c : ℕ} (m' : ℕ) (w : SympVec (Fin c)) : SympVec (Fin (c + m')) :=
  (Fin.addCases w.1 (fun _ => 0), Fin.addCases w.2 (fun _ => 0))

end CatalyticQEC


