-- Prove2me | Definitions.hex_9d.hex_72.Def_GongMSD_Transversal
-- name    : GongMSD_Transversal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:16:59.571514+00:00
-- url     : https://prove2.me/theorems/9d722390-6fda-590c-9cba-50855ad5963a
-- title:
--   Transversal phase exponents on binarized codes ($CS$, $T$ with metric, general) and "implements up to Clifford corrections"
-- statement:
--   The $m$-wire picture: every row $g_a$ (logical and stabilizer) gets variables; a transversal diagonal physical gate multiplies $|\sum_az_ag_a\rangle$ by a phase whose exponent is a function of the variables. Over $\mathbb F_{2^s}$ with a self-dual family $\alpha$, $z_a=\sum_jw_{a,j}\alpha_j$ and the qubits of a physical qudit $\gamma$ are $b_j=\mathrm{tr}(\gamma\alpha_j)$; the exponent of a physical gate acting by $e^{2\pi ih(b)/N}$ on each qudit is $\sum_ih(b(f_i))$, $f=\sum_az_ag_a$. Transversal $CS$ on $\mathbb F_4$ codes in the basis $(\omega,\omega^2)$ ($z_a=x_a\omega+y_a\omega^2$): $\sum_i\mathrm{tr}(f_i\omega)\mathrm{tr}(f_i\omega^2)$ mod 4. Binary codes with transversal $T^{\Gamma_1}\otimes\dots\otimes T^{\Gamma_n}$: $\sum_j\Gamma_j(\oplus_az_ag_{aj})$ mod 8 (Eq. (36)). "Implements $L$ up to Clifford corrections" ([CH17], Sec. 4.1): exponent $-L$ is a diagonal-Clifford exponent in all variables; "non-Clifford action only on the logical wires": some $v$ depending only on logical variables has exponent $-v$ diagonal-Clifford. Also: setting wires to $|0\rangle$ (extension by zero), the $\mathbb F_8$ points $(0,\alpha,\dots,\alpha^6,1)$ of Eq. (45), canonical representatives of $\mathbb P^2$ (Eq. (72)).
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Sec. 4.1, pp. 24-25, Eqs. (36)-(39); Sec. 4.5, p. 32; App. A, pp. 56-60

import Mathlib
import Definitions.hex_fd.hex_de.Def_GongMSD_Codes

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-!
# Transversal phase exponents of binarized codes and "implements up to Clifford corrections"

arXiv:2608.09727v1, Sec. 4.1 (pp. 24-25, Eqs. (36)-(39)), Sec. 4.5 (p. 32, Eqs. (65)-(67)),
App. A.1-A.2 (pp. 56-60), Construction 4.23 (p. 36).

**The `m`-wire picture** (Sec. 4.1, App. A): every row `g_a` of `G` (logical *and* stabilizer) gets
logical variables; codewords are `Σ_a z_a g_a`. A transversal diagonal physical gate multiplies the
basis state `|Σ_a z_a g_a⟩` by a phase whose exponent is a function `P` of the variables.

* Over `F = F_{2^s}` with a self-dual basis `α` (`tr(α_iα_j) = δ_ij`), the variable `z_a` is
  `Σ_j w_{a,j} α_j` with bits `w_{a,j}` (the binarized logical qubits of row `a`), and the bits of a
  physical qudit `γ` are `b_j = tr(γ α_j)` (Eq. (11)). `binExponent N α h G w` is the exponent
  (mod `N`) of the transversal physical gate whose action on one qudit's qubits is `e^{2πi h(b)/N}`.
* `csExponent ω G` (Eq. (65)): `CS` on the two qubits of every `F_4` qudit, basis `(ω, ω²)`,
  `h(b) = b₁b₂` mod 4; the bits of `z_a = x_a ω + y_a ω²` are `w_{a,0} = x_a`, `w_{a,1} = y_a`.
* `tExponent Γ Gb z` (Eq. (36), (38)): binary matrix `Gb`, transversal `T^{Γ_1} ⊗ … ⊗ T^{Γ_n}`,
  exponent `Σ_j Γ_j (⊕_a z_a g_{aj})` mod 8.
* "Implements `L` up to Clifford corrections" ([CH17], Sec. 4.1, App. A): the exponent minus `L`
  is a diagonal-Clifford exponent (`IsDiagCliffordExp`) in all the variables, stabilizer variables
  included. "The non-Clifford action is only on the logical wires": some `v` depending only on the
  logical variables has `P - v` diagonal-Clifford.
-/

section Binarize

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {ι : Type*} [Fintype ι] {m s : ℕ}

/-- The field element `Σ_j b_j α_j` of the bits `b`. -/
def bitsVal (α : Fin s → F) (b : Fin s → ZMod 2) : F := ∑ j, algebraMap (ZMod 2) F (b j) * α j

/-- Self-dual coordinates `b_j = tr(γ α_j)` (Eq. (11)). -/
def sdCoords (α : Fin s → F) (γ : F) : Fin s → ZMod 2 := fun j => tr (γ * α j)

/-- The transversal exponent (mod `N`) in the `m`-wire picture: `Σ_i h(coords of f_i)` with
`f = Σ_a z_a g_a`, `z_a = Σ_j w_{a,j} α_j`. -/
def binExponent (N : ℕ) (α : Fin s → F) (h : (Fin s → ZMod 2) → ZMod N) (G : Fin m → ι → F)
    (w : Fin m × Fin s → ZMod 2) : ZMod N :=
  ∑ i, h (sdCoords α (codeword G (fun a => bitsVal α fun j => w (a, j)) i))

/-- Transversal `CS` on `F_4` codes in the basis `(ω, ω²)` (Eq. (65)): exponent mod 4 of
`Π_i i^{tr(f_i ω) tr(f_i ω²)}`. -/
def csExponent (ω : F) (G : Fin m → ι → F) (w : Fin m × Fin 2 → ZMod 2) : ZMod 4 :=
  binExponent 4 ![ω, ω ^ 2] (fun b => liftBit 4 (b 0) * liftBit 4 (b 1)) G w

end Binarize

/-- Eq. (36)/(38): exponent mod 8 of `T^{Γ_1} ⊗ … ⊗ T^{Γ_n}` on `|Σ_a z_a g_a⟩` for a binary
matrix `Gb`. -/
def tExponent {ι : Type*} [Fintype ι] {m : ℕ} (Γ : ι → ZMod 8) (Gb : Fin m → ι → ZMod 2)
    (z : Fin m → ZMod 2) : ZMod 8 :=
  ∑ i, Γ i * liftBit 8 (∑ a, z a * Gb a i)

/-- `P` implements the logical exponent `L` up to Clifford corrections: `P - L` is a
diagonal-Clifford exponent mod `N` in all variables. -/
def ImplementsUpToClifford {β : Type*} [Fintype β] (N : ℕ) (P L : (β → ZMod 2) → ZMod N) :
    Prop :=
  IsDiagCliffordExp N fun w => P w - L w

/-- The non-Clifford part of `P` acts only on the variables `j` with `isLog j`: some `v` that
depends only on those variables has `P - v` diagonal-Clifford. -/
def NonCliffordOnLogical {β : Type*} [Fintype β] (N : ℕ) (P : (β → ZMod 2) → ZMod N)
    (isLog : β → Prop) : Prop :=
  ∃ v : (β → ZMod 2) → ZMod N,
    (∀ w w' : β → ZMod 2, (∀ j, isLog j → w j = w' j) → v w = v w') ∧
      ImplementsUpToClifford N P v

/-- Extend bits on `Fin r` to all variables `β` through `e : Fin r → β`, every other variable
set to `0` (logical wires initialised to `|0⟩`). -/
def extendBits {β : Type*} [DecidableEq β] {r : ℕ} (e : Fin r → β) (x : Fin r → ZMod 2) :
    β → ZMod 2 :=
  fun j => if h : ∃ t, e t = j then x h.choose else 0

/-- The points `(0, α, α², …, α⁶, 1)` of `F_8` in the order of Eq. (45). -/
def rsPoints8 {F : Type*} [Field F] (α : F) : Fin 8 → F :=
  ![0, α, α ^ 2, α ^ 3, α ^ 4, α ^ 5, α ^ 6, 1]

/-- Canonical representatives of `P²(F)`: first nonzero coordinate equal to `1` (Eq. (72)). -/
def IsCanonProj {F : Type*} [Field F] (v : Fin 3 → F) : Prop :=
  v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)

end GongMSD


