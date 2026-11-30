-- Prove2me | Definitions.hex_96.hex_b6.Def_ContiguousCake597_Approximate_HDPC
-- name    : ContiguousCake597_Approximate_HDPC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:13.203175+00:00
-- url     : https://prove2.me/theorems/96b68772-e0d0-4493-a115-b1787bab8c0e
-- title:
--   The Pure-Circuit network of DFHM §3.2
-- statement:
--   Given a Boolean circuit $C$ with $N\cdot M$ inputs (unary codes of points of $[M]^N$) and $K=3NM^2$, the network consists of four stages:
--   1. **Original inputs.** Nodes $u_{i,j}$ for $i<N$ and $j<M$.
--   2. **Purification.** For each $u_{i,j}$, a chain of $K$ PURIFY gates with leaves $u^{(k)}_{i,j}$.
--   3. **Circuit stage.** $K$ copies of $C$, where copy $k$ reads the leaves $u^{(k)}_{\cdot,\cdot}$.
--   4. **Weak sorting.** For each output coordinate $i$, a monotone counting network $A(s,t)=A(s-1,t)\vee(A(s-1,t-1)\wedge v_{s-1})$, which computes the sorted list of the $K$ copies' $i$-th outputs.
--   5. **Selection.** $u_{i,j}:=\mathrm{copy}(A(K,K+1-2NM(j+1)))$, which closes the cycle.
--
--   The point of copy $k$ is read off its leaves by counting ones.
-- source:
--   Deligkas–Fearnley–Hollender–Melissourgos, Pure-Circuit: Tight Inapproximability for PPAD, arXiv:2209.15149v3, §3.2 (reduction StrongSperner → Pure-Circuit, Lemmas 3.2–3.6) and §4.5.2 (Theorem 4.23, threshold games); cited in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_00.hex_1b.Def_ContiguousCake597_Approximate_HDTypes

/-! HC2 definitions: the DFHM §3.2 Kleene network `pcNet` (computable).

Layout (`K = 3NM²`, `B = NM`, `G = #gates of C`):
* `[0, B)`: original inputs `u_{i,j}` at `i*M+j`, gate `copy (Th_i(t_j))` (selection);
* `[B, C0)`, `C0 = B + B·2K`: for each pair `p = i*M+j` a PURIFY chain (a caterpillar binary tree):
  pair `t < K` sits at `B + p·2K + 2t` (purA) / `+1` (purB), input = root `R_t`
  (`R_0 = p`, `R_{t+1} = B + p·2K + 2t + 1`); leaf `k` = `B + p·2K + 2k`;
* `[C0, O0)`, `O0 = C0 + K·G`: copy `c` of gate `g` of `C` at `C0 + c·G + g`;
* `O0` = constant `one`, `O0+1` = `not one`;
* `[T0, T0 + N·K·K·2)`, `T0 = O0 + 2`: threshold DP (a monotone counting network replacing the
  sorting network): for `i < N`, `1 ≤ s ≤ K`, `1 ≤ t ≤ K`, node `D = T0 + ((i*K+(s-1))*K+(t-1))*2`
  is `and (A i (s-1) (t-1)) (v_i^{(s-1)})` and `D+1 = A i s t` is `or (A i (s-1) t) D`;
  `A i s t` = "at least `t` of `v_i^{(0..s-1)}` are 1" (`A i s 0 = one`, `A i 0 t = not one`).
  `A i K t` is the `(K+1-t)`-th entry of the sorted list `w_i`; selection uses
  `t_j = K + 1 - 2NM(j+1)`, i.e. `w_i^{(2NM(j+1))}` as in DFHM. -/

namespace ContiguousCake597.Approximate.HD

/-- Number of copies `K = 3NM²`. -/
def pcK (N M : ℕ) : ℕ := 3 * N * M * M

/-- Node of leaf copy `k` of original input `(i, j)`. -/
def pcLeaf (N M : ℕ) (k i j : ℕ) : ℕ := N * M + (i * M + j) * (2 * pcK N M) + 2 * k

def pcC0 (N M : ℕ) : ℕ := N * M + N * M * (2 * pcK N M)

/-- Node of wire `w` in circuit copy `c`. -/
def pcWire (C : ConstrSOSP.Circuit) (N M : ℕ) (c w : ℕ) : ℕ :=
  if w < N * M then pcLeaf N M c (w / M) (w % M)
  else pcC0 N M + c * C.gates.length + (w - N * M)

def pcO0 (C : ConstrSOSP.Circuit) (N M : ℕ) : ℕ := pcC0 N M + pcK N M * C.gates.length

def pcT0 (C : ConstrSOSP.Circuit) (N M : ℕ) : ℕ := pcO0 C N M + 2

/-- Threshold node `A i s t`: "at least `t` of the first `s` outputs `i` are 1". -/
def pcA (C : ConstrSOSP.Circuit) (N M : ℕ) (i s t : ℕ) : ℕ :=
  if t = 0 then pcO0 C N M
  else if s = 0 then pcO0 C N M + 1
  else pcT0 C N M + ((i * pcK N M + (s - 1)) * pcK N M + (t - 1)) * 2 + 1

/-- Output `i` of circuit copy `c`. -/
def pcV (C : ConstrSOSP.Circuit) (N M : ℕ) (i c : ℕ) : ℕ := pcWire C N M c (C.outs.getD i 0)

/-- Selection threshold for original input `(i, j)`. -/
def pcSel (N M : ℕ) (j : ℕ) : ℕ := pcK N M + 1 - 2 * N * M * (j + 1)

def pcLen (C : ConstrSOSP.Circuit) (N M : ℕ) : ℕ := pcT0 C N M + N * pcK N M * pcK N M * 2

def pcTrGate (C : ConstrSOSP.Circuit) (N M : ℕ) (c : ℕ) : ConstrSOSP.Gate → KG
  | .andG a b => .and (pcWire C N M c a) (pcWire C N M c b)
  | .orG a b => .or (pcWire C N M c a) (pcWire C N M c b)
  | .notG a => .not (pcWire C N M c a)

/-- Purify region, offset `r = p·2K + q`. -/
def pcPurGate (N M : ℕ) (r : ℕ) : KG :=
  let p := r / (2 * pcK N M)
  let q := r % (2 * pcK N M)
  let t := q / 2
  let root := if t = 0 then p else N * M + p * (2 * pcK N M) + 2 * (t - 1) + 1
  if q % 2 = 0 then .purA root else .purB root

/-- Threshold region, offset `r`. -/
def pcThGate (C : ConstrSOSP.Circuit) (N M : ℕ) (r : ℕ) : KG :=
  let base := r / 2
  let t := base % pcK N M + 1
  let s := (base / pcK N M) % pcK N M + 1
  let i := base / pcK N M / pcK N M
  if r % 2 = 0 then .and (pcA C N M i (s - 1) (t - 1)) (pcV C N M i (s - 1))
  else .or (pcA C N M i (s - 1) t) (pcT0 C N M + r - 1)

def pcGate (C : ConstrSOSP.Circuit) (N M : ℕ) (k : ℕ) : KG :=
  if k < N * M then .copy (pcA C N M (k / M) (pcK N M) (pcSel N M (k % M)))
  else if k < pcC0 N M then pcPurGate N M (k - N * M)
  else if k < pcO0 C N M then
    pcTrGate C N M ((k - pcC0 N M) / C.gates.length)
      (C.gates.getD ((k - pcC0 N M) % C.gates.length) (.notG 0))
  else if k = pcO0 C N M then .one
  else if k = pcO0 C N M + 1 then .not (pcO0 C N M)
  else pcThGate C N M (k - pcT0 C N M)

def pcNet (C : ConstrSOSP.Circuit) (N M : ℕ) : List KG :=
  (List.range (pcLen C N M)).map (pcGate C N M)

/-- Point of copy `k` read from an assignment (impure bits are read as `false`). -/
def pcPoint (N M : ℕ) (x : ℕ → Option Bool) (k : ℕ) : Fin N → ℕ :=
  fun i => max 1 (((List.range M).map (fun j => (x (pcLeaf N M k i j)).getD false)).count true)

end ContiguousCake597.Approximate.HD


