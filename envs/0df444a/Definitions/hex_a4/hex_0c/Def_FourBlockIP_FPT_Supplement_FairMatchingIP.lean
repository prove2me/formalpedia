-- Prove2me | Definitions.hex_a4.hex_0c.Def_FourBlockIP_FPT_Supplement_FairMatchingIP
-- name    : FourBlockIP_FPT_Supplement_FairMatchingIP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:56:35.006169+00:00
-- url     : https://prove2.me/theorems/a40c852e-633b-541e-9c17-1b3aa11dbbd3
-- title:
--   The 4-block integer program (15)–(17) for Max-Min Fair Matching
-- statement:
--   The natural 4-block integer program (15)–(17) for Max-Min Fair Matching with size constraints, as an instance of the 4-block IP of Theorem 2.
--
--   Let $G=(U\,\dot\cup\,V,E)$, $|V|=k$, with colouring $\operatorname{col}:U\to\mathcal C$, tolerance $\ell$ and size bounds $q^\pm$, and let $N_{c,T}$ be the number of $u\in U$ with colour $c$ and neighbourhood $T$. The instance has one block per colour, so $n=|\mathcal C|$:
--
--   1. **Global variables** ($p=2k$): $(\alpha_v)_{v\in V}$ and $(L_v)_{v\in V}$.
--   2. **Local variables of block $c$** ($t=k2^{k-1}+k$): $a_{c,T,v}$ for the pairs $v\in T\subseteq V$, and $\sigma_{c,v}$ for $v\in V$.
--   3. **Global constraints** ($r=k$): (15), $\sum_c\sum_{T\ni v}a_{c,T,v}-L_v=0$.
--   4. **Local constraints of block $c$** ($s=2^k+k$): (16), $\sum_{v\in T}a_{c,T,v}=N_{c,T}$ for every $T\subseteq V$; and (17), $\sum_{T\ni v}a_{c,T,v}-\alpha_v-\sigma_{c,v}=0$ for every $v$.
--
--   In block form,
--   $$A_0=\begin{bmatrix}O&-I\end{bmatrix},\quad B_c=\begin{bmatrix}Q&O\end{bmatrix},\quad C_c=\begin{bmatrix}O&O\\-I&O\end{bmatrix},\quad D_c=\begin{bmatrix}W&O\\Q&-I\end{bmatrix},$$
--   where $Q$ maps $(a_{c,T,v})_{T,v}$ to $(\sum_{T\ni v}a_{c,T,v})_v$ and $W$ maps it to $(\sum_{v\in T}a_{c,T,v})_T$. All entries lie in $\{-1,0,1\}$, so $\Delta=1$. The right-hand sides are $0$ for (15) and (17) and $N_{c,T}$ for (16). The variable bounds are $0\le\alpha_v\le|U|$, $q^-\le L_v\le q^+$, $0\le a_{c,T,v}\le N_{c,T}$ and $0\le\sigma_{c,v}\le\ell$.
--
--   **Formalization Note** `fmInstance I : FourBlockIP.FPT.Instance`. Global column `Fin.castAdd k v` is $\alpha_v$ and `Fin.natAdd k v` is $L_v$. The $a$-variables are enumerated by `fmPairEquiv` (an enumeration of the subtype of pairs $(T,v)$ with $v\in T$), followed by the $\sigma$-columns. The (16)-rows are enumerated by `fmSetEquiv : Finset (Fin k) ≃ Fin (2^k)`, followed by the (17)-rows. The local width is stated as the cardinality of the pair type plus $k$, which equals $k2^{k-1}+k$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), Appendix B, p. 20: IP (15)–(17), block matrices A0=[O −I], B_c=[Q O], C_c=[[O O],[−I O]], D_c=[[W O],[Q −I]], n=|C|, p=2k, r=k, s=2^k+k, t=k2^{k−1}+k, Δ=1

import Mathlib
import Definitions.hex_4e.hex_b3.Def_FourBlockIP_FPT_Data
import Definitions.hex_fa.hex_ac.Def_FourBlockIP_FPT_Supplement_FairMatching

/-!
# The 4-block IP (15)–(17) for Max-Min Fair Matching (Appendix B, p. 20)

One block per colour `c ∈ C = Fin nC`.

* Global variables (`p = k + k` columns): `Fin.castAdd k v ↦ α_v`, `Fin.natAdd k v ↦ L_v`.
* Local variables of block `c` (`t = M + k` columns, `M = #{(T, v) | v ∈ T}`):
  `Fin.castAdd k (fmPairEquiv k ⟨(T, v), h⟩) ↦ a_{c,T,v}` (only for `v ∈ T`),
  `Fin.natAdd M v ↦ σ_{c,v}`.
* Global rows (`r = k`): row `v` is constraint (15) for `v`.
* Local rows of block `c` (`s = 2^k + k`): `Fin.castAdd k (fmSetEquiv k T)` is constraint (16)
  for `(c, T)`, `Fin.natAdd (2^k) v` is constraint (17) for `(c, v)`.
* `A0 = [O −I]`, `B_c = [Q O]`, `C_c = [[O O],[−I O]]`, `D_c = [[W O],[Q −I]]`, `Δ = 1`.
-/

namespace FourBlockIP.FPT.Supplement

open Finset

noncomputable section

/-- Index set of the `a`-variables of one block: pairs `(T, v)` with `v ∈ T ⊆ V`. -/
abbrev FMPair (k : ℕ) : Type := {x : Finset (Fin k) × Fin k // x.2 ∈ x.1}

/-- The number `M = k 2^{k-1}` of `a`-variables in one block. -/
abbrev fmM (k : ℕ) : ℕ := Fintype.card (FMPair k)

/-- Enumeration of the `a`-variables of one block. -/
def fmPairEquiv (k : ℕ) : FMPair k ≃ Fin (fmM k) := Fintype.equivFin _

theorem card_finset_fin_eq (k : ℕ) : Fintype.card (Finset (Fin k)) = 2 ^ k := by simp

/-- Enumeration of the subsets `T ⊆ V`, indexing the (16)-rows of a block. -/
def fmSetEquiv (k : ℕ) : Finset (Fin k) ≃ Fin (2 ^ k) :=
  Fintype.equivFinOfCardEq (card_finset_fin_eq k)

/-- `N_{c,T}`: the number of `u ∈ U` with `col u = c` and neighbourhood `N_G(u) = T`. -/
def fmN (I : FairMatchingInstance) (c : Fin I.nC) (T : Finset (Fin I.k)) : ℤ :=
  (((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
    (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card : ℤ)

/-- `A0 = [O −I]`: global row `v` (constraint (15)) has coefficient `−1` at `L_v`. -/
def fmA0 (I : FairMatchingInstance) : Matrix (Fin I.k) (Fin (I.k + I.k)) ℤ :=
  Matrix.of fun v j =>
    Fin.addCases (motive := fun _ => ℤ) (fun _ => 0) (fun w => if w = v then -1 else 0) j

/-- `B_c = [Q O]`: global row `v` (constraint (15)) has coefficient `1` at every
`a_{c,T,v}` with `v ∈ T` (`Q`), and `0` at the `σ`-columns. -/
def fmB (I : FairMatchingInstance) (_c : Fin I.nC) :
    Matrix (Fin I.k) (Fin (fmM I.k + I.k)) ℤ :=
  Matrix.of fun v j =>
    Fin.addCases (motive := fun _ => ℤ)
      (fun i => if ((fmPairEquiv I.k).symm i).1.2 = v then 1 else 0) (fun _ => 0) j

/-- `C_c = [[O O],[−I O]]`: the (16)-rows have no global coefficients; the (17)-row of `v`
has coefficient `−1` at `α_v`. -/
def fmC (I : FairMatchingInstance) (_c : Fin I.nC) :
    Matrix (Fin (2 ^ I.k + I.k)) (Fin (I.k + I.k)) ℤ :=
  Matrix.of fun a j =>
    Fin.addCases (motive := fun _ => ℤ) (fun _ => 0)
      (fun v => Fin.addCases (motive := fun _ => ℤ) (fun w => if w = v then -1 else 0)
        (fun _ => 0) j) a

/-- `D_c = [[W O],[Q −I]]`: the (16)-row of `T` has coefficient `1` at every `a_{c,T,v}`
(`W`); the (17)-row of `v` has coefficient `1` at every `a_{c,T,v}` with `v ∈ T` (`Q`) and
`−1` at `σ_{c,v}`. -/
def fmD (I : FairMatchingInstance) (_c : Fin I.nC) :
    Matrix (Fin (2 ^ I.k + I.k)) (Fin (fmM I.k + I.k)) ℤ :=
  Matrix.of fun a j =>
    Fin.addCases (motive := fun _ => ℤ)
      (fun r => Fin.addCases (motive := fun _ => ℤ)
        (fun i => if ((fmPairEquiv I.k).symm i).1.1 = (fmSetEquiv I.k).symm r then 1 else 0)
        (fun _ => 0) j)
      (fun v => Fin.addCases (motive := fun _ => ℤ)
        (fun i => if ((fmPairEquiv I.k).symm i).1.2 = v then 1 else 0)
        (fun w => if w = v then -1 else 0) j) a

theorem fmB_bound (I : FairMatchingInstance) :
    ∀ c a j, |fmB I c a j| ≤ ((1 : ℕ) : ℤ) := by
  intro c a j
  simp only [fmB, Matrix.of_apply]
  induction j using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right] <;>
    (try split_ifs) <;> simp

theorem fmD_bound (I : FairMatchingInstance) :
    ∀ c a j, |fmD I c a j| ≤ ((1 : ℕ) : ℤ) := by
  intro c a j
  simp only [fmD, Matrix.of_apply]
  induction a using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.addCases_left, Fin.addCases_right] <;> (try split_ifs) <;> simp

/-- Right-hand sides of block `c`: `N_{c,T}` on the (16)-row of `T`, `0` on the (17)-rows. -/
def fmBi (I : FairMatchingInstance) (c : Fin I.nC) : Fin (2 ^ I.k + I.k) → ℤ :=
  fun a => Fin.addCases (motive := fun _ => ℤ) (fun r => fmN I c ((fmSetEquiv I.k).symm r))
    (fun _ => 0) a

/-- Lower bounds: `α_v ≥ 0`, `L_v ≥ q⁻`, `a_{c,T,v} ≥ 0`, `σ_{c,v} ≥ 0`. -/
def fmL (I : FairMatchingInstance) : Fin (I.k + I.k) ⊕ (Fin I.nC × Fin (fmM I.k + I.k)) → ℤ
  | .inl j => Fin.addCases (motive := fun _ => ℤ) (fun _ => 0) (fun _ => I.qMinus) j
  | .inr _ => 0

/-- Upper bounds: `α_v ≤ |U|`, `L_v ≤ q⁺`, `a_{c,T,v} ≤ N_{c,T}`, `σ_{c,v} ≤ ℓ`. -/
def fmU (I : FairMatchingInstance) : Fin (I.k + I.k) ⊕ (Fin I.nC × Fin (fmM I.k + I.k)) → ℤ
  | .inl j => Fin.addCases (motive := fun _ => ℤ) (fun _ => (I.nU : ℤ)) (fun _ => I.qPlus) j
  | .inr (c, j) => Fin.addCases (motive := fun _ => ℤ)
      (fun i => fmN I c ((fmPairEquiv I.k).symm i).1.1) (fun _ => (I.ell : ℤ)) j

/-- The 4-block IP (15)–(17) of Appendix B: `n = |C|` blocks, `r = k`, `p = 2k`,
`s = 2^k + k`, `t = M + k` with `M = k 2^{k-1}`, `Δ = 1`, `b0 = 0`. -/
def fmInstance (I : FairMatchingInstance) : FourBlockIP.FPT.Instance where
  r := I.k
  s := 2 ^ I.k + I.k
  t := fmM I.k + I.k
  p := I.k + I.k
  n := I.nC
  delta := 1
  A0 := fmA0 I
  B := fmB I
  C := fmC I
  D := fmD I
  B_bound := fmB_bound I
  D_bound := fmD_bound I
  b0 := fun _ => 0
  bi := fmBi I
  l := fmL I
  u := fmU I

end

end FourBlockIP.FPT.Supplement


