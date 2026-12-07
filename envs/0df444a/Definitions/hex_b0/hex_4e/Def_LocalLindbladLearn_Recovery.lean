-- Prove2me | Definitions.hex_b0.hex_4e.Def_LocalLindbladLearn_Recovery
-- name    : LocalLindbladLearn_Recovery
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:38.820539+00:00
-- url     : https://prove2.me/theorems/b04e5183-a5fd-5faa-bfa1-c903f0f67f76
-- title:
--   Recovery factors and the de-aliasing Algorithms 2 and 3
-- statement:
--   Coefficient recovery from PTM generator estimates (Section 3.4, pp. 30–33). A pair $(b,c)$ with shift $u=b\oplus c$ is a **candidate** if $(b,c)\in\Gamma_k$ (dissipative) or $(b,c)\in\{(0,u),(u,0)\}$ with $u\in\mathcal P_{n,k}$ (boundary entries). Its **aliases** are the pairs $(b',b'\oplus u)\in\Gamma_k$ with $\mathrm{wt}(b',b'\oplus u)>\mathrm{wt}(b,c)$ and $b'|_S=b|_S$, $S=\mathrm{supp}(b,c)$. This module defines:
--
--   1. the recovery factors (p. 30): $B_{s,r}=3^{r-s}\binom{n-s}{r-s}$, $F_k=1$, $F_s=1+\sum_{r=s+1}^kB_{s,r}F_r$, $K_{\mathrm{den}}=\max_{1\le s\le k}F_s$, $K_{\mathrm{deg}}=2\sum_{j=0}^{k-1}(2D)^j$ for a degree input $D$, and $K_{\mathrm{rec}}=\min\{K_{\mathrm{deg}},K_{\mathrm{den}}\}$;
--   2. Algorithm 2 (dense de-aliasing): $\hat\chi_{b,c}=\hat\chi^S_{b,b\oplus u}-\sum_{\text{aliases }(b',c')}\hat\chi_{b',c'}$, with $\hat\chi^S$ computed from $\hat L$ by Eq. (22);
--   3. Algorithm 3 (thresholded peeling) with inputs $D$, $\eta$: $E_{k+1}=0$, $\tau_s=\eta+DE_{s+1}$, $E_s=2\tau_s$; the residual $Z_{b,u}=\hat\chi^S_{b,b\oplus u}-\sum_{\text{retained aliases}}\hat\chi_{b',c'}$ is kept for boundary entries, kept and retained for a dissipative entry if $|Z_{b,u}|>\tau_s$, and replaced by $0$ otherwise;
--   4. the selected recovery (Algorithm 2 if $K_{\mathrm{den}}\le K_{\mathrm{deg}}$, else Algorithm 3), the Hamiltonian estimate $\hat h_a=\frac i2(\hat\chi_{a0}-\hat\chi_{0a})$ (and $\hat\gamma_{bc}=\hat\chi_{bc}$);
--   5. the classical operation counts of both algorithms (proof of Lemma 3.10): per candidate, the direct evaluation of Eq. (22) over $4^{|S|}$ labels, one subtraction per alias (Algorithm 2) or per retained alias found by hash lookup (Algorithm 3), one comparison, and $2^{|S|}$ hash insertions per retained candidate; plus $k$ for the thresholds and one operation per output $\hat h_a$.
--
--   **Formalization Note** Every alias has strictly larger union support, so the order within one level does not matter and both algorithms are written as recursions on the union support with budget $k+1$, which exceeds every chain of increasing supports; this is the descending loop $s=k,\dots,1$. Subtracting the outputs of all aliases in Algorithm 3 subtracts exactly the retained ones, because a non-retained dissipative candidate outputs $0$. Estimates $\hat\chi$, $\hat h$ are complex numbers, as the algorithms compute them.
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Section 3.4, pp. 30–33 (PDF 32–35): recovery factors p. 30, Algorithm 2 p. 31, Algorithm 3 p. 32, proof of Lemma 3.10 pp. 33–34

import Mathlib
import Definitions.hex_67.hex_13.Def_LocalLindbladLearn_ChiMatrix

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix

/-!
# Recovery factors and the de-aliasing Algorithms 2 and 3

Arad, Chen, Guo, Rebentrost, Yu, *Near-Optimal Learning of Local Lindbladians*,
arXiv:2606.20535v3, Section 3.4, pp. 30–33 (PDF 32–35): the candidates and aliases (p. 30),
the recovery factors `B_{s,r}, F_s, K_den, K_deg, K_rec` (p. 30), Algorithm 2 (p. 31),
Algorithm 3 (p. 32), and the running-time accounting of Lemma 3.10 (pp. 33–34).

Both algorithms take PTM generator estimates `L̂_vw` (real numbers; only the entries in `𝒯_k`
are read) and return estimates `χ̂_{b,c}` of the `χ`-matrix entries at every candidate pair:
a pair `(b, c)` with shift `u = b ⊕ c` is a *candidate* if `(b, c) ∈ Γ_k` (dissipative) or
`u ∈ 𝒫_{n,k}` and `b ∈ {0, u}`, i.e. `(b, c) ∈ {(0, u), (u, 0)}` (boundary entries). Candidates
are processed from larger to smaller union support `s = wt(b, c)`; every alias subtracted from a
candidate has strictly larger union support, so the processing order within one `s` does not
matter and the algorithms are written below as recursions on the union support.
-/

noncomputable section

namespace LocalLindbladLearn

open LindbladTolerant.Testing

attribute [local instance] Classical.propDecidable

/-- `B_{s,r} = 3^{r−s} C(n−s, r−s)` (p. 30). -/
def Bsr (n s r : ℕ) : ℕ := 3 ^ (r - s) * Nat.choose (n - s) (r - s)

/-- The dense recovery factors `F_k = 1`, `F_s = 1 + Σ_{r=s+1}^k B_{s,r} F_r` (p. 30). -/
def Fden (n k s : ℕ) : ℕ :=
  1 + ∑ r ∈ (Finset.Ioc s k).attach, Bsr n s r.1 * Fden n k r.1
termination_by k - s
decreasing_by
  have h := Finset.mem_Ioc.mp r.2
  omega

/-- `K_den = max_{1 ≤ s ≤ k} F_s` (p. 30). -/
def Kden (n k : ℕ) : ℕ := (Finset.Icc 1 k).sup (Fden n k)

/-- `K_deg = 2 Σ_{j=0}^{k−1} (2D)^j` (p. 30), for the dissipative site degree (or a known upper
bound on it) `D`. -/
def Kdeg (D k : ℕ) : ℝ := 2 * ∑ j ∈ Finset.range k, (2 * (D : ℝ)) ^ j

/-- `K_rec = min{K_deg, K_den}` (p. 30). -/
def Krec (n k D : ℕ) : ℝ := min (Kdeg D k) (Kden n k : ℝ)

/-- A boundary entry used for Hamiltonian recovery: `(0, u)` or `(u, 0)` with `u ∈ 𝒫_{n,k}`. -/
def IsBoundary {n : ℕ} (k : ℕ) (b c : Pauli n) : Prop :=
  (b = 0 ∧ c ∈ Pnk n k) ∨ (c = 0 ∧ b ∈ Pnk n k)

/-- A candidate entry `(b, c)`: dissipative (`(b, c) ∈ Γ_k`) or a boundary entry. -/
def IsCandidate {n : ℕ} (k : ℕ) (b c : Pauli n) : Prop :=
  (b, c) ∈ Gammak n k ∨ IsBoundary k b c

/-- All candidate entries. -/
def candidates (n k : ℕ) : Finset (Pauli n × Pauli n) :=
  Finset.univ.filter (fun p : Pauli n × Pauli n => IsCandidate k p.1 p.2)

/-- The full alias set `𝒜_{u,b}` of Algorithm 2, line 5, for the candidate `(b, b ⊕ u)` with
`S = supp(b, b ⊕ u)`: the dissipative pairs `(b', b' ⊕ u) ∈ Γ_k` of the same shift with
`wt(b', b' ⊕ u) > |S|` and `b'|_S = b|_S`. -/
def aliases {n : ℕ} (k : ℕ) (b c : Pauli n) : Finset (Pauli n × Pauli n) :=
  (Gammak n k).filter (fun p =>
    pxor p.1 p.2 = pxor b c ∧ pairWeight b c < pairWeight p.1 p.2 ∧
      restrict p.1 (pairSupport b c) = restrict b (pairSupport b c))

/-- The estimated local extension sum `χ̂^S_{b,b⊕u}` of a candidate `(b, c)`, computed by
Eq. (22) from the estimates `L̂` with `S = supp(b, c)` and `u = b ⊕ c` (Algorithm 2, line 4;
Algorithm 3, line 9). -/
def hatLocalSum {n : ℕ} (Lhat : Pauli n → Pauli n → ℝ) (b c : Pauli n) : ℂ :=
  eq22Inv (fun v w => (Lhat v w : ℂ)) (pairSupport b c) (pxor b c) b

/-- Algorithm 2 with recursion budget `f`: at a candidate, the fully de-aliased residual
`Z_{b,u} = χ̂^S_{b,b⊕u} − Σ_{b' ∈ 𝒜_{u,b}} χ̂_{b',b'⊕u}` (lines 5–7); `0` at non-candidates. -/
def alg2Aux {n : ℕ} (k : ℕ) (Lhat : Pauli n → Pauli n → ℝ) : ℕ → Pauli n → Pauli n → ℂ
  | 0, _, _ => 0
  | f + 1, b, c =>
    if IsCandidate k b c then
      hatLocalSum Lhat b c - ∑ p ∈ aliases k b c, alg2Aux k Lhat f p.1 p.2
    else 0

/-- The output `χ̂_{b,c}` of Algorithm 2 (dense de-aliasing, p. 31) on the estimates `L̂`.

**Formalization Note** The recursion budget `k + 1` exceeds the length `k − s + 1 ≤ k` of every
chain of strictly increasing union supports starting at `s ≥ 1`, so every subtracted alias is
itself fully computed: this is exactly the descending loop `s = k, …, 1` of the algorithm. -/
def alg2Chi {n : ℕ} (k : ℕ) (Lhat : Pauli n → Pauli n → ℝ) (b c : Pauli n) : ℂ :=
  alg2Aux k Lhat (k + 1) b c

/-- The error levels of Algorithm 3, lines 1–4: `E_{k+1} = 0`, `E_s = 2(η + D E_{s+1})`. -/
def alg3E (η : ℝ) (D k : ℕ) (s : ℕ) : ℝ :=
  if k + 1 ≤ s then 0 else 2 * (η + D * alg3E η D k (s + 1))
termination_by k + 1 - s

/-- The thresholds `τ_s = η + D E_{s+1}` of Algorithm 3, line 3. -/
def alg3Tau (η : ℝ) (D k : ℕ) (s : ℕ) : ℝ := η + D * alg3E η D k (s + 1)

/-- Algorithm 3 with recursion budget `f`: at a candidate `(b, c)` with `s = wt(b, c)` the peeled
residual `Z_{b,u} = χ̂^S_{b,b⊕u} − Σ_{b' ∈ Ŝ_u, b'|_S = b|_S} χ̂_{b',b'⊕u}` (line 10) is kept for a
boundary entry (lines 11–12), kept for a dissipative entry if `|Z_{b,u}| > τ_s` (lines 13–15,
"retained") and replaced by `0` otherwise (line 17).

**Formalization Note** `Ŝ_u` consists of the retained dissipative candidates of shift `u`, all of
larger union support; a non-retained alias has output `0`, so subtracting the outputs of all
aliases in `𝒜_{u,b}` subtracts exactly the retained ones. -/
def alg3Aux {n : ℕ} (k D : ℕ) (η : ℝ) (Lhat : Pauli n → Pauli n → ℝ) :
    ℕ → Pauli n → Pauli n → ℂ
  | 0, _, _ => 0
  | f + 1, b, c =>
    if IsCandidate k b c then
      (let Z := hatLocalSum Lhat b c - ∑ p ∈ aliases k b c, alg3Aux k D η Lhat f p.1 p.2
       if IsBoundary k b c then Z
       else if alg3Tau η D k (pairWeight b c) < ‖Z‖ then Z else 0)
    else 0

/-- The output `χ̂_{b,c}` of Algorithm 3 (thresholded peeling, p. 32) with dissipative site degree
input `D` and accuracy parameter `η`, on the estimates `L̂` (recursion budget as for
`alg2Chi`). -/
def alg3Chi {n : ℕ} (k D : ℕ) (η : ℝ) (Lhat : Pauli n → Pauli n → ℝ) (b c : Pauli n) : ℂ :=
  alg3Aux k D η Lhat (k + 1) b c

/-- The peeled residual `Z_{b,u}` of Algorithm 3 at the candidate `(b, c)` (line 10). -/
def alg3Residual {n : ℕ} (k D : ℕ) (η : ℝ) (Lhat : Pauli n → Pauli n → ℝ) (b c : Pauli n) : ℂ :=
  hatLocalSum Lhat b c - ∑ p ∈ aliases k b c, alg3Chi k D η Lhat p.1 p.2

/-- Whether Algorithm 3 retains the dissipative candidate `(b, c)`, i.e. adds `b` to `Ŝ_u`
(lines 13–15). -/
def alg3Retained {n : ℕ} (k D : ℕ) (η : ℝ) (Lhat : Pauli n → Pauli n → ℝ) (b c : Pauli n) :
    Prop :=
  (b, c) ∈ Gammak n k ∧ alg3Tau η D k (pairWeight b c) < ‖alg3Residual k D η Lhat b c‖

/-- The recovery step of Theorem 3.11 (proof, p. 34): Algorithm 2 when `K_den ≤ K_deg`,
Algorithm 3 otherwise. -/
def recChi {n : ℕ} (k D : ℕ) (η : ℝ) (Lhat : Pauli n → Pauli n → ℝ) (b c : Pauli n) : ℂ :=
  if (Kden n k : ℝ) ≤ Kdeg D k then alg2Chi k Lhat b c else alg3Chi k D η Lhat b c

/-- The Hamiltonian estimate `ĥ_a = (i/2)(χ̂_{a0} − χ̂_{0a})` returned by Algorithms 2 and 3
(line 11, resp. line 22); the dissipative estimate is `γ̂_bc = χ̂_bc`. -/
def hHat {n : ℕ} (χ : Pauli n → Pauli n → ℂ) (a : Pauli n) : ℂ :=
  (Complex.I / 2) * (χ a 0 - χ 0 a)

/-- The classical operation count of Algorithm 2 on the estimates `L̂`: for every candidate,
the direct evaluation of Eq. (22) over the `4^{|S|}` labels of `𝔽₂^{2S}`, one subtraction per
alias in `𝒜_{u,b}` and one assignment; then one operation per output `ĥ_a`.

**Formalization Note** Unit cost per arithmetic operation, as in the proof of Lemma 3.10
(p. 33); aliases are enumerated directly, as the proof prescribes. -/
def alg2Cost (n k : ℕ) : ℕ :=
  ∑ p ∈ candidates n k, (4 ^ pairWeight p.1 p.2 + (aliases k p.1 p.2).card + 1) +
    (Pnk n k).card

/-- The classical operation count of Algorithm 3 on the estimates `L̂`: `k` operations for the
thresholds; for every candidate, the evaluation of Eq. (22) over `4^{|S|}` labels, one
subtraction per retained alias found in the hash table keyed by `(u, b|_S)`, one comparison, and,
when the candidate is retained, its insertion under all `2^{|S|}` sub-region keys; then one
operation per output `ĥ_a` (proof of Lemma 3.10, pp. 33–34).

**Formalization Note** Unit cost per arithmetic operation and per hash-table insertion and
lookup step. -/
def alg3Cost {n : ℕ} (k D : ℕ) (η : ℝ) (Lhat : Pauli n → Pauli n → ℝ) : ℕ :=
  k + ∑ p ∈ candidates n k,
      (4 ^ pairWeight p.1 p.2 +
        ((aliases k p.1 p.2).filter (fun q => alg3Retained k D η Lhat q.1 q.2)).card + 1 +
        (if alg3Retained k D η Lhat p.1 p.2 then 2 ^ pairWeight p.1 p.2 else 0)) +
    (Pnk n k).card

end LocalLindbladLearn


