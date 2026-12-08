-- Prove2me | Definitions.hex_0b.hex_81.Def_LatticeLindbladSim_Compressed
-- name    : LatticeLindbladSim_Compressed
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:32.327621+00:00
-- url     : https://prove2.me/theorems/0b811ca6-9d7d-5343-93cd-80b5901a6459
-- title:
--   The compressed collision model of §3.5.2: Û, B^{≤n_c}, Π^{≤n_c}, R_{a,b}, TimeDiff/ExType, R̃_{a,b}, W, W̃, G(a,b) and the excitation-location encoding (Definitions 3.14, 3.18)
-- statement:
--   `IsSupportedOn`/`IsLocalOp κ` express that an operator on $n$ qudits acts on at most $\kappa$ sites. `CollSetting n d` is the data of p. 18: $K$ terms $h_j$ and jumps $L_j$ on $n$ qudits, a group map $j\mapsto$ `grp j` into $p$ groups, $T_0$ steps of length $\delta$ ($t_0=T_0\delta$); `Admissible`: $\delta>0$, $T_0\ge1$, $h_j$ Hermitian, $\|h_j\|\le1$, $\|L_j\|\le1$; `Local κ`: all $h_j,L_j$ are $\kappa$-local. Ancillas are indexed by $(j,\tau)$ (`Pos`, 0-based $\tau$). `hatU` $=\hat U_{T_0}\cdots\hat U_1$, $\hat U_\tau=\prod_je^{-i\delta h_j}e^{-i\sqrt\delta(L_j^\dagger\sigma_j[\tau]+h.c.)}$ with $j=1$ applied first (Eq. (70)). `InB nc a` is $a\in B^{\le n_c}$ (at most $n_c$ excitations in each group, Eqs. (71)–(72)), `projB` $=\Pi^{\le n_c}$; `Rab a b` $=R^{(\delta)}_{a,b}$ (Eq. (77)); `symmDiffCard` $=|a\triangle b|$; `excList a b` is the union of the excitation positions of $a$ and $b$ sorted by time step then jump index (Definition 3.18); `Qop` $=Q=-iH-D$ (Eq. (88)); `Rtilde a b` $=\tilde R^{(\delta)}_{a,b}=(\prod_{k=q}^1e^{s_kQ}R_{a_k,b_k}(L_{j_k}))e^{s_0Q}$ with $s_0=(\tau'_1-1)\delta$, $s_k=(\tau'_{k+1}-\tau'_k-1)\delta$, $s_q=(T_0-\tau'_q)\delta$ (Eq. (92)); `Wop`, `Wtilde` are $W$ (Eq. (87)) and $\tilde W$ (Eq. (93)) on $|ex(b),ex(a)\rangle\otimes H_S$ with $ex$ identified with the configuration; `Gab a b` $=G(a,b)$ (Eq. (107b)). Definition 3.14: `exBits w wc nc pos` stores a sorted list of positions in $n_c$ blocks of $w$ bits (0-based, little-endian, unused blocks 0) and the count in $wc$ bits; `exEnc C nc a` applies it to each group with in-group indices `posIdx` (time step, then jump), $w=\lceil\log_2(KT_0)\rceil$, $wc=\lceil\log_2(n_c+1)\rceil$ (`ExReg`). `onesPos b` and `setDiffCard a b` $=|a\setminus b|$ serve Lemma E.1.
-- source:
--   arXiv:2609.36203v1, Section 3.5.2, Definition 3.14, Eqs. (70)–(77), (87)–(93), (107), Definition 3.18, pp. 17–25; Lemma E.1, p. 45

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision

/-!
# The compressed collision model of Section 3.5.2

Definitions for arXiv:2609.36203v1, Section 3.5.2 (pp. 17–25).

* `CollSetting n d` — `n` system qudits of dimension `d`; `K` Hamiltonian terms `h_j` and
  jump operators `L_j`; a partition of the jumps into `p` groups (`grp j`); `T₀` time steps of
  length `δ` (`t₀ = T₀ δ`). `Admissible` is the standing assumption of p. 18 without locality:
  `δ > 0`, `T₀ ≥ 1`, `h_j` Hermitian, `‖h_j‖ ≤ 1`, `‖L_j‖ ≤ 1`; `Local κ` adds that every `h_j`, `L_j`
  acts on at most `κ` qudits (`IsLocalOp`).
* Ancillas are indexed by `(j, τ) ∈ Fin K × Fin T₀` (0-based `τ`, the paper's `τ + 1`).
  `hatU` is `Û = Û_{T₀} ⋯ Û_1`, `Û_τ = ∏_j e^{−iδh_j} e^{−i√δ(L_j†σ_j[τ] + h.c.)}` (Eq. (70)), the factor
  `j = 1` applied first.
* `groupCount a i`, `InB nc a` (`a ∈ B^{≤n_c}`, Eqs. (71)–(72)), `projB nc` (`Π^{≤n_c}`, the
  projector onto `S^{≤n_c}`).
* `Rab a b` — `R^(δ)_{a,b}` of Eq. (77) (time-ordered, same factor order as `Û`).
* `excList a b`, `Rtilde a b` — the sorted union of excitation positions (Definition 3.18) and
  `R̃^(δ)_{a,b}` of Eq. (92) with `Q = −iH − D` (Eq. (88)): gaps `s_0 = (τ'_1 − 1)δ`,
  `s_k = (τ'_{k+1} − τ'_k − 1)δ`, final gap `s_q = (T₀ − τ'_q)δ`.
* `Wop`, `Wtilde` — `W` (Eq. (87)) and `W̃` (Eq. (93)) on `(ex(b), ex(a)) ⊗ H_S`; the encoding
  `ex` is identified with the configuration (an injective re-encoding).
* `Gab a b` — `G(a,b) = (K t₀)^{|ex(a)∖ex(b)| − |ex(b)∖ex(a)|} δ^{|ex(b)∖ex(a)|}` (Eq. (107b)).
* `exBits w wc nc pos` — Definition 3.14: `n_c` blocks of `w` bits holding the sorted positions
  (0-based, little-endian), unused blocks `0`, then `wc` bits holding the count. `exEnc` applies it
  to each of the `p` groups, positions inside group `i` numbered in the order (τ, then j)
  (`posIdx`), with `w = ⌈log₂(K T₀)⌉`, `wc = ⌈log₂(n_c + 1)⌉`.
* `onesPos b` — the sorted 0-based positions of the ones of a bit string; `setDiffCard a b = |a ∖ b|`
  (Lemma E.1).
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate Kronecker

namespace LatticeLindbladSim

attribute [local instance] Classical.propDecidable

/-- An operator on `n` qudits acts nontrivially only on the sites in `X`. -/
def IsSupportedOn {n d : ℕ} (M : Op (Sys n d)) (X : Finset (Fin n)) : Prop :=
  (∀ σ σ', (∃ y, y ∉ X ∧ σ y ≠ σ' y) → M σ σ' = 0) ∧
  (∀ σ σ' τ τ', (∀ y ∈ X, σ y = τ y) → (∀ y ∈ X, σ' y = τ' y) →
    (∀ y, y ∉ X → σ y = σ' y) → (∀ y, y ∉ X → τ y = τ' y) → M σ σ' = M τ τ')

/-- `M` is `κ`-local: supported on at most `κ` qudits. -/
def IsLocalOp {n d : ℕ} (κ : ℕ) (M : Op (Sys n d)) : Prop :=
  ∃ X : Finset (Fin n), X.card ≤ κ ∧ IsSupportedOn M X

/-- The data of Section 3.5.2 (p. 18). -/
structure CollSetting (n d : ℕ) where
  /-- number of Hamiltonian terms and of jump operators -/
  K : ℕ
  /-- Hamiltonian terms `h_j` -/
  h : Fin K → Op (Sys n d)
  /-- jump operators `L_j` -/
  L : Fin K → Op (Sys n d)
  /-- number of groups -/
  p : ℕ
  /-- the group `J_i` containing jump `j` -/
  grp : Fin K → Fin p
  /-- number of time steps `T₀ = t₀ / δ` -/
  T0 : ℕ
  /-- time step -/
  δ : ℝ

namespace CollSetting

variable {n d : ℕ} (C : CollSetting n d)

/-- Standing assumptions of p. 18 (without locality). -/
def Admissible : Prop :=
  0 < C.δ ∧ 1 ≤ C.T0 ∧ (∀ j, (C.h j).IsHermitian) ∧ (∀ j, opNorm (C.h j) ≤ 1) ∧
    (∀ j, opNorm (C.L j) ≤ 1)

/-- The `O(1)`-locality of p. 18 with locality constant `κ`. -/
def Local (κ : ℕ) : Prop := ∀ j, IsLocalOp κ (C.h j) ∧ IsLocalOp κ (C.L j)

/-- `t₀ = T₀ δ`. -/
def t0 : ℝ := C.T0 * C.δ

/-- Ancilla positions `(j, τ)`. -/
abbrev Pos := Fin C.K × Fin C.T0

/-- Ancilla configurations. -/
abbrev Cfg := C.Pos → Fin 2

/-- `Û = Û_{T₀} ⋯ Û_1` of Eq. (70) on `H_S ⊗ (ℂ²)^{⊗ K T₀}`; inside `Û_τ` the factor `j = 1`
(`j = 0` here) is applied first. -/
def hatU : Op (Sys n d × C.Cfg) :=
  let factor (j : Fin C.K) (τ : Fin C.T0) : Op (Sys n d × C.Cfg) :=
    NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • (C.h j ⊗ₖ (1 : Op C.Cfg))) *
      NormedSpace.exp ((-Complex.I * (Real.sqrt C.δ : ℂ)) • coupling (C.L j) ((j, τ) : C.Pos))
  let stepU (τ : Fin C.T0) := ((List.ofFn fun j => factor j τ).reverse).prod
  ((List.ofFn stepU).reverse).prod

/-- Number of excitations of `a` in group `i`. -/
def groupCount (a : C.Cfg) (i : Fin C.p) : ℕ :=
  (Finset.univ.filter fun x : C.Pos => C.grp x.1 = i ∧ a x = 1).card

/-- `a ∈ B^{≤n_c}`: at most `n_c` excitations in every group (Eqs. (71)–(72)). -/
def InB (nc : ℕ) (a : C.Cfg) : Prop := ∀ i, C.groupCount a i ≤ nc

/-- `Π^{≤n_c}`, the projector onto `S^{≤n_c}` (Eq. (73)). -/
def projB (nc : ℕ) : Op (Sys n d × C.Cfg) :=
  Matrix.diagonal fun q => if C.InB nc q.2 then 1 else 0

/-- `R^(δ)_{a,b} = ∏_{τ=T₀}^{1} ∏_j e^{−iδh_j} R^(δ)_{a(j,τ),b(j,τ)}(L_j)` (Eq. (77)), with the
factor order of `Û`. -/
def Rab (a b : C.Cfg) : Op (Sys n d) :=
  let fac (j : Fin C.K) (τ : Fin C.T0) : Op (Sys n d) :=
    NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j) * Rblk C.δ (C.L j) (a (j, τ)) (b (j, τ))
  ((List.ofFn fun τ => ((List.ofFn fun j => fac j τ).reverse).prod).reverse).prod

/-- `|a △ b|`. -/
def symmDiffCard (a b : C.Cfg) : ℕ := (Finset.univ.filter fun x : C.Pos => a x ≠ b x).card

/-- The excitation positions of `a` or `b`, sorted by time step and then by jump index
(Definition 3.18). -/
def excList (a b : C.Cfg) : List C.Pos :=
  ((Finset.univ.filter fun x : C.Pos => a x = 1 ∨ b x = 1).toList).mergeSort
    fun x y => decide (x.2.val * C.K + x.1.val ≤ y.2.val * C.K + y.1.val)

/-- `Q = −iH − D`, `H = ∑_j h_j`, `D = ½ ∑_j L_j† L_j` (Eq. (88)). -/
def Qop : Op (Sys n d) :=
  (-Complex.I) • ∑ j, C.h j - (1 / 2 : ℂ) • ∑ j, (C.L j)ᴴ * C.L j

/-- Auxiliary recursion for `R̃`: `prev` is the 1-based time step of the previous excitation. -/
def rtAux (a b : C.Cfg) : ℕ → List C.Pos → Op (Sys n d)
  | prev, [] => NormedSpace.exp ((((C.T0 : ℤ) - prev : ℤ) * C.δ : ℝ) • C.Qop)
  | prev, x :: xs =>
      rtAux a b (x.2.val + 1) xs * Rblk C.δ (C.L x.1) (a x) (b x) *
        NormedSpace.exp (((((x.2.val : ℤ) + 1 - prev - 1 : ℤ) * C.δ : ℝ) : ℂ) • C.Qop)

/-- `R̃^(δ)_{a,b} = (∏_{k=q}^{1} e^{s_k Q} R_{a_k,b_k}(L_{j_k})) e^{s_0 Q}` (Eq. (92)) with
`TimeDiff(a,b) = (s_0, …, s_q)`, `ExType(a,b) = ((a_k, b_k, j_k))_k` (Definition 3.18). -/
def Rtilde (a b : C.Cfg) : Op (Sys n d) := C.rtAux a b 0 (C.excList a b)

/-- `W = ∑_{a,b ∈ B^{≤n_c}} |ex(b), ex(a)⟩⟨ex(b), ex(a)| ⊗ R^(δ)_{a,b}` (Eq. (87)). -/
def Wop (nc : ℕ) : Op ((C.Cfg × C.Cfg) × Sys n d) :=
  fun x y => if x.1 = y.1 ∧ C.InB nc x.1.1 ∧ C.InB nc x.1.2 then C.Rab x.1.2 x.1.1 x.2 y.2 else 0

/-- `W̃ = ∑_{a,b ∈ B^{≤n_c}} |ex(b), ex(a)⟩⟨ex(b), ex(a)| ⊗ R̃^(δ)_{a,b}` (Eq. (93)). -/
def Wtilde (nc : ℕ) : Op ((C.Cfg × C.Cfg) × Sys n d) :=
  fun x y => if x.1 = y.1 ∧ C.InB nc x.1.1 ∧ C.InB nc x.1.2 then C.Rtilde x.1.2 x.1.1 x.2 y.2 else 0

/-- `|ex(a) ∖ ex(b)|`. -/
def diffCard (a b : C.Cfg) : ℕ := (Finset.univ.filter fun x : C.Pos => a x = 1 ∧ b x = 0).card

/-- `G(a,b) = (K t₀)^{|ex(a)∖ex(b)| − |ex(b)∖ex(a)|} δ^{|ex(b)∖ex(a)|}` (Eq. (107b)). -/
def Gab (a b : C.Cfg) : ℝ :=
  ((C.K : ℝ) * C.t0) ^ ((C.diffCard a b : ℤ) - C.diffCard b a) * C.δ ^ C.diffCard b a

/-- Index of the position `(j, τ)` inside its group: positions of a group are numbered by time
step, then by jump index. -/
def posIdx (x : C.Pos) : ℕ :=
  x.2.val * (Finset.univ.filter fun j => C.grp j = C.grp x.1).card +
    (Finset.univ.filter fun j : Fin C.K => C.grp j = C.grp x.1 ∧ j < x.1).card

/-- Bits per stored position, `⌈log₂(K T₀)⌉`. -/
def wPos : ℕ := Nat.clog 2 (C.K * C.T0)

end CollSetting

/-- Definition 3.14: the bit string of a sorted list of positions — `nc` blocks of `w` bits
(little-endian; block `k` holds the `k`-th position, unused blocks are `0`), then `wc` bits
holding the number of positions. -/
def exBits (w wc nc : ℕ) (pos : List ℕ) : Fin (nc * w + wc) → Fin 2 := fun i =>
  if i.val < nc * w then
    if hk : i.val / w < pos.length then
      (if (pos.get ⟨i.val / w, hk⟩).testBit (i.val % w) then 1 else 0)
    else 0
  else if pos.length.testBit (i.val - nc * w) then 1 else 0

/-- Bits per stored count, `⌈log₂(n_c + 1)⌉`. -/
def wCount (nc : ℕ) : ℕ := Nat.clog 2 (nc + 1)

/-- The excitation-location register of the `p` groups (Definition 3.14, Eq. (69)). -/
abbrev ExReg {n d : ℕ} (C : CollSetting n d) (nc : ℕ) := Fin C.p × Fin (nc * C.wPos + wCount nc)

/-- `ex(a)`: group `i` stores the sorted in-group indices of its excitations. -/
def exEnc {n d : ℕ} (C : CollSetting n d) (nc : ℕ) (a : C.Cfg) : ExReg C nc → Fin 2 :=
  fun q => exBits C.wPos (wCount nc) nc
    (((Finset.univ.filter fun x : C.Pos => C.grp x.1 = q.1 ∧ a x = 1).image C.posIdx).sort
      (· ≤ ·)) q.2

/-- Sorted (0-based) positions of the ones of `b`. -/
def onesPos {N : ℕ} (b : Fin N → Fin 2) : List ℕ :=
  ((Finset.univ.filter fun i => b i = 1).image Fin.val).sort (· ≤ ·)

/-- `|a ∖ b|`. -/
def setDiffCard {N : ℕ} (a b : Fin N → Fin 2) : ℕ :=
  (Finset.univ.filter fun i => a i = 1 ∧ b i = 0).card

end LatticeLindbladSim


