-- Prove2me | Definitions.hex_ed.hex_23.Def_FermiTrotter_Paths
-- name    : FermiTrotter_Paths
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:35:34.299046+00:00
-- url     : https://prove2.me/theorems/ed23eaa5-72ac-50da-a286-1b2e095e898d
-- title:
--   Fermionic paths (107), the letter rules (124)–(125) and (188)–(190), the recursive expansion of elementary nested commutators and the degree (123)
-- statement:
--   * $\mu^0=\nu$, $\mu^1=\tau$, $H^0_{jk}=N_jN_k$, $H^1_{jk}=A_j^\dagger A_k$ (Eq. (104)). For an index tuple $(\langle j_q,k_q\rangle)_{q=1}^{p+1}$ the elementary nested commutator is $[H^{\gamma_{p+1}}_{j_{p+1}k_{p+1}},\cdots[H^{\gamma_2}_{j_2k_2},H^{\gamma_1}_{j_1k_1}]]$. The sums $\sum_{\langle j_q,k_q\rangle}$ run over the tuples with every $\mu^{\gamma_q}_{j_q,k_q}\ne0$.
--   * A **fermionic path** $P=(-1)^a\cdots A_j^\dagger\cdots N_l\cdots A_k\cdots$ is a sign together with a word in the letters $A^\dagger_j$, $A_k$, $N_l$. The rightmost letter, the paper's starting point, acts first.
--   * A **letter rule** gives $[H^g_{jk},Y]$ for each letter $Y$ as signed words. Section 4.2 uses Eqs. (124)–(125), with $[N_lN_m,N_z]=0$; Appendix B uses Eqs. (188)–(190).
--   * The **expansion** of an elementary nested commutator starts from the word $H^{\gamma_1}_{j_1k_1}$. Level $q$ expands $[H^{\gamma_q}_{j_qk_q},P']$ for every level-$(q-1)$ path $P'$ by the Leibniz rule $[X,Y_1\cdots Y_\kappa]=\sum_kY_1\cdots[X,Y_k]\cdots Y_\kappa$ (Eqs. (126), (134)). Terms whose Kronecker deltas vanish are dropped.
--   * $\deg(c)=\sum_{\langle j,k\rangle}\sum_P\tfrac12(\|P|c\rangle\|+\|P^\dagger|c\rangle\|)$ (Eq. (123)) is defined for any given family of paths. The sums $\sum\|P|c\rangle\|$ and $\sum\|P^\dagger|c\rangle\|$ are taken over the expansion.
--
--   **Formalization Note** Eq. (189) is used in repaired form: its last term is $-\delta_{l,j_x}\delta_{m,j_x}A^\dagger_{j_x}$, where the PDF prints $\delta_{l,k_x}\delta_{m,k_x}$. Only the repaired relation is an identity, since $[N_lN_m,A^\dagger_{j_x}]$ does not involve $k_x$. $P^\dagger$ is the adjoint of the operator of $P$.
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, p. 27–30 (Eqs. (104)–(115), (123)), p. 30–32 (Eqs. (124)–(126), (134)), p. 43 (Eqs. (188)–(190))

import Mathlib
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder

noncomputable section

namespace FermiTrotter

/-!
# Fermionic paths, their expansion rules, and the degree of a configuration

Su, Huang, Campbell, *Nearly tight Trotterization of interacting electrons*, arXiv:2012.09194v2,
Section 4.1 (p. 27–30: Eqs. (104)–(115), (123)), Section 4.2 (p. 30–32: Eqs. (124)–(126), (134))
and Appendix B (p. 43: Eqs. (188)–(190)).

* `µ^0 = ν`, `µ^1 = τ`; `H^0_{jk} = N_j N_k`, `H^1_{jk} = A_j† A_k` (Eq. (104)).
* For an index tuple `((j_q, k_q))_{q=1}^{p+1}`, the elementary nested commutator is
  `[H^{γ_{p+1}}_{j_{p+1}k_{p+1}}, ⋯ [H^{γ_2}_{j_2k_2}, H^{γ_1}_{j_1k_1}]]`; `nonzeroTuples` are
  the tuples with every `µ^{γ_q}_{j_q,k_q} ≠ 0` (the sums `Σ_{⟨j_q,k_q⟩}` of (105)–(123)).
* A fermionic path (Eq. (107)) is a signed word `P = (−1)^a ⋯ A†_j ⋯ N_l ⋯ A_k ⋯` in the letters
  `A†_j`, `N_l`, `A_k`; the first letter of the list is leftmost, the last letter (the paper's
  "starting point") acts first.
* A letter rule gives `[H^g_{jk}, Y]` for a letter `Y` as a signed list of words (`[]` for zero):
  `sparseRule` is Eqs. (124)–(125) (with `[N_lN_m, N_z] = 0`), `appBRule` is Eqs. (188)–(190).
  `expand R γ idx` is the expansion of the elementary nested commutator: level 1 is the word
  `H^{γ_1}_{j_1k_1}`, and level `q` expands `[H^{γ_q}_{j_qk_q}, P′]` for every level-`(q−1)` path
  `P′` by the Leibniz rule `[X, Y_1⋯Y_κ] = Σ_k Y_1⋯Y_{k−1}[X, Y_k]Y_{k+1}⋯Y_κ` (Eqs. (126), (134),
  (193)), each `[X, Y_k]` replaced by the rule's words; terms whose Kronecker deltas vanish are
  dropped.
* `degree paths c = Σ_{⟨j,k⟩} Σ_{P ▷ (…)} ½(‖P|c⟩‖ + ‖P†|c⟩‖)` (Eq. (123)) for a given family of
  paths.

**Formalization Note.** The repaired Eq. (189) is used: its last term is
`−δ_{l,j_x}δ_{m,j_x}A†_{j_x}` (printed `−δ_{l,k_x}δ_{m,k_x}A†_{j_x}`, which is not an identity: the
commutator `[N_lN_m, A†_{j_x}]` does not involve `k_x`). `P†` is the adjoint of the operator of
`P` (the reversed word of adjoint letters with the same sign).
-/

variable {n : ℕ}

/-- The coefficient matrices `µ^0 = ν`, `µ^1 = τ` (Eq. (104)). -/
def coeffMat (τ ν : Matrix (Fin n) (Fin n) ℂ) (g : Fin 2) : Matrix (Fin n) (Fin n) ℂ :=
  if g = 0 then ν else τ

/-- The elementary terms `H^0_{jk} = N_j N_k`, `H^1_{jk} = A_j† A_k` (Eq. (104)). -/
def elemTerm (g : Fin 2) (j k : Fin n) : Op n :=
  if g = 0 then num j * num k else cre j * ann k

/-- The elementary nested commutator `[H^{γ_{p+1}}_{j_{p+1}k_{p+1}}, ⋯ [H^{γ_2}_{j_2k_2}, H^{γ_1}_{j_1k_1}]]`
for the index tuple `idx q = (j_q, k_q)` (`q = 0` is the paper's `q = 1`). -/
def elemNested {p : ℕ} (γ : Fin (p + 1) → Fin 2) (idx : Fin (p + 1) → Fin n × Fin n) : Op n :=
  nestedCommSeq fun q => elemTerm (γ q) (idx q).1 (idx q).2

/-- The index tuples `⟨j_{p+1},k_{p+1}⟩, …, ⟨j_1,k_1⟩` with every `µ^{γ_q}_{j_q,k_q} ≠ 0`. -/
def nonzeroTuples (τ ν : Matrix (Fin n) (Fin n) ℂ) {p : ℕ} (γ : Fin (p + 1) → Fin 2) :
    Finset (Fin (p + 1) → Fin n × Fin n) :=
  Finset.univ.filter fun idx => ∀ q, coeffMat τ ν (γ q) (idx q).1 (idx q).2 ≠ 0

/-- The letters of a fermionic path: `A†_j`, `A_k`, `N_l`. -/
inductive Letter (n : ℕ) : Type
  /-- The creation operator `A†_j`. -/
  | cr (j : Fin n)
  /-- The annihilation operator `A_k`. -/
  | an (k : Fin n)
  /-- The occupation-number operator `N_l`. -/
  | num (l : Fin n)
  deriving DecidableEq

/-- The operator of a letter. -/
def Letter.op : Letter n → Op n
  | .cr j => cre j
  | .an k => ann k
  | .num l => FermiTrotter.num l

/-- A fermionic path `(−1)^a Y_1 Y_2 ⋯ Y_κ` (Eq. (107), (110)): a sign exponent `a ∈ {0,1}` and a
word of letters, `Y_1` leftmost. -/
structure Path (n : ℕ) where
  /-- The sign exponent `a`. -/
  a : Fin 2
  /-- The letters `Y_1, …, Y_κ` (`Y_κ` acts first). -/
  letters : List (Letter n)

/-- The operator `(−1)^a Y_1 ⋯ Y_κ` of a path. -/
def Path.eval (P : Path n) : Op n := ((-1 : ℂ) ^ P.a.val) • (P.letters.map Letter.op).prod

/-- A letter rule: `R g j k Y` lists the signed words `(s, W)` with `[H^g_{jk}, Y] = Σ (−1)^s W`. -/
abbrev LetterRule (n : ℕ) : Type := Fin 2 → Fin n → Fin n → Letter n → List (Fin 2 × List (Letter n))

/-- The commutators with a hopping term, Eq. (124) = Eq. (188):
`[A†_jA_k, A†_{j_x}] = δ_{k,j_x}A†_j`, `[A†_jA_k, A_{k_y}] = −δ_{k_y,j}A_k`,
`[A†_jA_k, N_{l_z}] = δ_{k,l_z}A†_jA_k − δ_{j,l_z}A†_jA_k`. -/
def hopRule (j k : Fin n) : Letter n → List (Fin 2 × List (Letter n))
  | .cr jx => if k = jx then [(0, [.cr j])] else []
  | .an ky => if ky = j then [(1, [.an k])] else []
  | .num lz => (if k = lz then [(0, [.cr j, .an k])] else []) ++
      (if j = lz then [(1, [.cr j, .an k])] else [])

/-- The commutators with an interaction term used in Section 4.2, Eq. (125):
`[N_lN_m, A†_{j_x}] = δ_{m,j_x}N_lA†_{j_x} + δ_{l,j_x}A†_{j_x}N_m`,
`[N_lN_m, A_{k_x}] = −δ_{m,k_x}N_lA_{k_x} − δ_{l,k_x}A_{k_x}N_m`, `[N_lN_m, N_z] = 0`. -/
def potRuleSparse (l m : Fin n) : Letter n → List (Fin 2 × List (Letter n))
  | .cr jx => (if m = jx then [(0, [.num l, .cr jx])] else []) ++
      (if l = jx then [(0, [.cr jx, .num m])] else [])
  | .an kx => (if m = kx then [(1, [.num l, .an kx])] else []) ++
      (if l = kx then [(1, [.an kx, .num m])] else [])
  | .num _ => []

/-- The commutators with an interaction term used in Appendix B, Eqs. (189)–(190) (with the
repaired last term of (189)):
`[N_lN_m, A†_{j_x}] = δ_{m,j_x}N_lA†_{j_x} + δ_{l,j_x}N_mA†_{j_x} − δ_{l,j_x}δ_{m,j_x}A†_{j_x}`,
`[N_lN_m, A_{k_x}] = −δ_{m,k_x}A_{k_x}N_l − δ_{l,k_x}A_{k_x}N_m + δ_{l,k_x}δ_{m,k_x}A_{k_x}`,
`[N_lN_m, N_z] = 0`. -/
def potRuleAppB (l m : Fin n) : Letter n → List (Fin 2 × List (Letter n))
  | .cr jx => (if m = jx then [(0, [.num l, .cr jx])] else []) ++
      (if l = jx then [(0, [.num m, .cr jx])] else []) ++
      (if l = jx ∧ m = jx then [(1, [.cr jx])] else [])
  | .an kx => (if m = kx then [(1, [.an kx, .num l])] else []) ++
      (if l = kx then [(1, [.an kx, .num m])] else []) ++
      (if l = kx ∧ m = kx then [(0, [.an kx])] else [])
  | .num _ => []

/-- The letter rules of Section 4.2, Eqs. (124)–(125). -/
def sparseRule : LetterRule n := fun g j k Y => if g = 1 then hopRule j k Y else potRuleSparse j k Y

/-- The letter rules of Appendix B, Eqs. (188)–(190) (repaired (189)). -/
def appBRule : LetterRule n := fun g j k Y => if g = 1 then hopRule j k Y else potRuleAppB j k Y

/-- The Leibniz expansion of `[H^g_{jk}, P]` for a path `P` under a letter rule. -/
def commPath (R : LetterRule n) (g : Fin 2) (j k : Fin n) (P : Path n) : List (Path n) :=
  (List.finRange P.letters.length).flatMap fun i =>
    (R g j k (P.letters.get i)).map fun sw =>
      ⟨P.a + sw.1, P.letters.take i.val ++ sw.2 ++ P.letters.drop (i.val + 1)⟩

/-- The one-path word of an elementary term: `H^1_{jk} = A†_jA_k`, `H^0_{jk} = N_jN_k`. -/
def elemPath (g : Fin 2) (j k : Fin n) : Path n :=
  ⟨0, if g = 0 then [.num j, .num k] else [.cr j, .an k]⟩

/-- The recursive expansion of the elementary nested commutator into fermionic paths under the
rule `R` (Eqs. (126), (134)): start from `H^{γ_1}_{j_1k_1}` and expand
`[H^{γ_q}_{j_qk_q}, P′]` for `q = 2, …, p+1`. -/
def expand (R : LetterRule n) {p : ℕ} (γ : Fin (p + 1) → Fin 2)
    (idx : Fin (p + 1) → Fin n × Fin n) : List (Path n) :=
  (List.ofFn fun i : Fin p => i.succ).foldl
    (fun Ps q => Ps.flatMap (commPath R (γ q) (idx q).1 (idx q).2))
    [elemPath (γ 0) (idx 0).1 (idx 0).2]

/-- The degree (Eq. (123)) of a configuration `c` for a family of paths (one list of paths per
index tuple): `Σ_{⟨j,k⟩ nonzero} Σ_{P} ½(‖P|c⟩‖ + ‖P†|c⟩‖)`. -/
def degree (τ ν : Matrix (Fin n) (Fin n) ℂ) {p : ℕ} (γ : Fin (p + 1) → Fin 2)
    (paths : (Fin (p + 1) → Fin n × Fin n) → List (Path n)) (c : RealTsirelson.Fock n) : ℝ :=
  ∑ idx ∈ nonzeroTuples τ ν γ,
    ((paths idx).map fun P =>
      (‖act P.eval (basisVec c)‖ + ‖act (P.eval)ᴴ (basisVec c)‖) / 2).sum

/-- `Σ_{⟨j,k⟩ nonzero} Σ_{P ▷ (…)} ‖P|c⟩‖` for the expansion under the rule `R`
(left-hand sides of (132), (191)). -/
def pathSum (R : LetterRule n) (τ ν : Matrix (Fin n) (Fin n) ℂ) {p : ℕ}
    (γ : Fin (p + 1) → Fin 2) (c : RealTsirelson.Fock n) : ℝ :=
  ∑ idx ∈ nonzeroTuples τ ν γ, ((expand R γ idx).map fun P => ‖act P.eval (basisVec c)‖).sum

/-- `Σ_{⟨j,k⟩ nonzero} Σ_{P ▷ (…)} ‖P†|c⟩‖` for the expansion under the rule `R`
(left-hand sides of (133), (192)). -/
def pathSumAdj (R : LetterRule n) (τ ν : Matrix (Fin n) (Fin n) ℂ) {p : ℕ}
    (γ : Fin (p + 1) → Fin 2) (c : RealTsirelson.Fock n) : ℝ :=
  ∑ idx ∈ nonzeroTuples τ ν γ,
    ((expand R γ idx).map fun P => ‖act (P.eval)ᴴ (basisVec c)‖).sum

end FermiTrotter


