-- Prove2me | Definitions.hex_2e.hex_67.Def_WeldedTreeHard_Circ
-- name    : WeldedTreeHard_Circ
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:28.354713+00:00
-- url     : https://prove2.me/theorems/2e674d48-3638-5d79-b065-71b0d34fd49d
-- title:
--   The intermediate oracle O^wt_∘ (five permutation calls with a scratch register Z) and its compressed version cpWT_∘
-- statement:
--   For $\sigma=(\sigma_{label},\sigma_{edg})$, $O^{wt}_\circ$ acts on $X\otimes Y\otimes Z$, $Z=(v,f)$: (1) XOR $v=\sigma^{-1}_{label}(l)$ into $Z$; (2) for $e=e_\alpha(v)$ with $b=b_{edg}(e)\in B_{edg}$ XOR $f=\sigma_b(e)$ ($v=tail(e)$) or $\sigma_b^{-1}(e)$ ($v=head(e)$), edge indices written as nonzero strings, $\perp=0$; (3) $w=Nb(v,\alpha)$ from $(v,\alpha,f)$; (4) XOR $\sigma_{label}(w)$ into $Y$; (5) uncompute $f$, then $v$. Conventions (p. 22): if $l\ne0$ and $v=0$ skip the middle; $f=\perp$ gives $w=\perp$ and skips step 4; $w=v$ XORs $l$; $w=0$ does nothing. $cpWT_\circ=cpO^{inv}_{lab}\,cpO_{edg}\,cpO^{for}_{lab}\,cpO_{edg}\,cpO^{inv}_{lab}$ replaces each permutation call by the compressed query on the label/edge databases.
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Section 3.3, pp. 21-22

import Mathlib
import Definitions.hex_66.hex_ea.Def_WeldedTreeHard_Basic
import Definitions.hex_fe.hex_c0.Def_WeldedPath_Supplement_exactCpWT

set_option autoImplicit false

/-!
# The intermediate oracle `O^{wt}_∘` and its compressed version `cpWT_∘` (Section 3.3)

Miloschewsky and Podder, *Hardness of Pathfinding in a Welded Tree*, arXiv:2609.20651v1,
pp. 21–23. The intermediate register `Z = (v, f)` is the published `ZReg n` (two `(2n+1)`-bit
strings; an edge `j` of a class is written as `j + 1`, so `⊥` is `0`, p. 21); the neighbor `w` as a
function of `(v, α, f)` is the published `wOf`; `cpOE` is the published compressed permutation
query with a prescribed answer encoding (`pC·P·pC†`, `F·pC·P·pC†·F†`).
-/

namespace WeldedTreeHard

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

variable {n : ℕ}

/-! ### The standard intermediate oracle for a fixed `σ` -/

/-- Step 1 (and its uncomputation in step 5) of `O^{wt}_∘` (p. 21): XOR the inverse label
`v = σ_label^{-1}(l)` into the first part of `Z`. Queried strings encoding `l > M` are left unchanged
(p. 15: labels are `[0, M]`). -/
noncomputable def oStepInv (l : ℕ) (G : WeldedInstance n)
    (σ : Equiv.Perm (Label n) × Equiv.Perm G.edges) :
    Hil (QReg n × ZReg n) →L[ℂ] Hil (QReg n × ZReg n) :=
  basisMap fun p =>
    if h : bitsToNat p.1.1.1 < labelBound n + 1 then
      (p.1, (p.2.1 + natToBits (2 * n + 1) (σ.1.symm ⟨bitsToNat p.1.1.1, h⟩).1, p.2.2))
    else p

/-- Step 2 (and its uncomputation in step 5) of `O^{wt}_∘` (p. 21): for `e = e_α(v)` with
`b = b_edg(e) ∈ B_edg`, XOR the edge `f = σ_b(e)` (if `v = tail(e)`) or `f = σ_b^{-1}(e)` (if
`v = head(e)`) into the second part of `Z`, written as its nonzero index (published `encEdge`).
Conventions of p. 22: the step is skipped when `l ≠ 0` and `v = 0`; no edge permutation is queried
(`f` stays `⊥ = 0`) when `e = ⊥`, `v ∉ V_n` or `b_edg(e) = ⊥`.

**Formalization Note.** `σ_edg` is the published edge permutation of `E_n` that maps every class
`E_b` onto itself (`IsEdgePerm`); its restriction to `E_b` is `σ_b`. An image outside `E_b` (which a
color-preserving `σ_edg` never produces) leaves `f` unchanged. -/
noncomputable def oStepEdge (l : ℕ) (G : WeldedInstance n)
    (σ : Equiv.Perm (Label n) × Equiv.Perm G.edges) :
    Hil (QReg n × ZReg n) →L[ℂ] Hil (QReg n × ZReg n) :=
  basisMap fun p =>
    let x := bitsToNat p.1.1.1
    let v := bitsToNat p.2.1
    if x ≠ 0 ∧ v = 0 then p
    else
      match permData l G v p.1.1.2 with
      | some ⟨b, e, isTail⟩ =>
        let he : e.1 ∈ G.edges := (Finset.mem_filter.1 e.2).1
        let g : G.edges := if isTail then σ.2 ⟨e.1, he⟩ else σ.2.symm ⟨e.1, he⟩
        if hg : g.1 ∈ G.classEdges l b.1 then
          (p.1, (p.2.1, p.2.2 + encEdge n (classSize l G b) (edgeIdx l G b ⟨g.1, hg⟩)))
        else p
      | none => p

/-- Step 4 of `O^{wt}_∘` (p. 22): with `w = Nb(v, α)` computed from `(v, α, f)` (published `wOf`),
XOR `σ_label(w)` into `Y`. Conventions of p. 22: skipped when `l ≠ 0` and `v = 0`; skipped when
`f = ⊥` makes `w = ⊥`; when `w = v`, XOR the original label `l`; when `w = 0`, do nothing. -/
noncomputable def oStepFor (l : ℕ) (G : WeldedInstance n)
    (σ : Equiv.Perm (Label n) × Equiv.Perm G.edges) :
    Hil (QReg n × ZReg n) →L[ℂ] Hil (QReg n × ZReg n) :=
  basisMap fun p =>
    let x := bitsToNat p.1.1.1
    let v := bitsToNat p.2.1
    if x ≠ 0 ∧ v = 0 then p
    else
      match wOf l G v p.1.1.2 (bitsToNat p.2.2) with
      | none => p
      | some w =>
        if w = v then ((p.1.1, p.1.2 + natToBits (2 * n + 1) x), p.2)
        else if w = 0 then p
        else if h : w < labelBound n + 1 then
          ((p.1.1, p.1.2 + natToBits (2 * n + 1) (σ.1 ⟨w, h⟩).1), p.2)
        else p

/-- The intermediate oracle `O^{wt}_∘` (pp. 21–22) for `σ = (σ_label, σ_edg)`, on `X ⊗ Y ⊗ Z`: steps
1–5, i.e. the permutation calls `σ^{-1}_label · σ_b · σ_label · σ_b · σ^{-1}_label` (the first step
applied is the rightmost). -/
noncomputable def oCirc (l : ℕ) (G : WeldedInstance n)
    (σ : Equiv.Perm (Label n) × Equiv.Perm G.edges) :
    Hil (QReg n × ZReg n) →L[ℂ] Hil (QReg n × ZReg n) :=
  (oStepInv l G σ).comp ((oStepEdge l G σ).comp ((oStepFor l G σ).comp
    ((oStepEdge l G σ).comp (oStepInv l G σ))))

/-! ### The compressed intermediate oracle -/

/-- Step 1/5 of `cpWT_∘`, the compressed inverse-label query `cpO^{inv}_lab` (p. 22): controlled on
the queried label `l ∈ [M]`, apply the compressed permutation query `cpO` for `σ_label^{-1}(l)`
(published `cpOE`, inverse direction) to the register pair `(v, L)`, XORing the answer into `v`. For
`l = 0` the call is skipped (`L(0) = 0` is not a record, p. 16); for `l > M` the oracle is the
identity. -/
noncomputable def cStepInv (l : ℕ) (G : WeldedInstance n) :
    Hil (FullReg l G) →L[ℂ] Hil (FullReg l G) :=
  ofBasis fun p =>
    match toIdx n (bitsToNat p.1.1.1.1) with
    | some x =>
      partImg (cpOE (encLabel n) x true) (p.2.1, p.1.2.1)
        fun q => ((p.1.1, (q.2, p.1.2.2)), (q.1, p.2.2))
    | none => WeldedPath.ket p

/-- Steps 2/5 and 4/5 of `cpWT_∘`, the compressed edge query `cpO_edg` (p. 22): controlled on
`(l, α, v)`, for `e = e_α(v)` with `b = b_edg(e) ∈ B_edg`, apply `cpO` for `σ_b(e)` (`v = tail(e)`) or
`σ_b^{-1}(e)` (`v = head(e)`) to `(f, C_b)`, XORing the answer into `f`. Identity when `l ≠ 0` and
`v = 0`, and when no edge permutation is queried. -/
noncomputable def cStepEdge (l : ℕ) (G : WeldedInstance n) :
    Hil (FullReg l G) →L[ℂ] Hil (FullReg l G) :=
  ofBasis fun p =>
    let x := bitsToNat p.1.1.1.1
    let v := bitsToNat p.2.1
    if x ≠ 0 ∧ v = 0 then WeldedPath.ket p
    else
      match permData l G v p.1.1.1.2 with
      | some ⟨b, e, isTail⟩ =>
        partImg (cpOE (encEdge n (classSize l G b)) (edgeIdx l G b e) (!isTail))
          (p.2.2, p.1.2.2 b)
          fun q => ((p.1.1, (p.1.2.1, Function.update p.1.2.2 b q.2)), (p.2.1, q.1))
      | none => WeldedPath.ket p

/-- Step 3/5 of `cpWT_∘`, the compressed forward-label query `cpO^{for}_lab` (p. 22), controlled on
`(l, α, v, f)` with `w = wOf(v, α, f)`: identity if `l ≠ 0` and `v = 0`, if `w = ⊥` or if `w = 0`;
XOR `l` into `Y` if `w = v`; otherwise `cpO` for `σ_label(w)` (forward) on `(Y, L)`. -/
noncomputable def cStepFor (l : ℕ) (G : WeldedInstance n) :
    Hil (FullReg l G) →L[ℂ] Hil (FullReg l G) :=
  ofBasis fun p =>
    let x := bitsToNat p.1.1.1.1
    let v := bitsToNat p.2.1
    if x ≠ 0 ∧ v = 0 then WeldedPath.ket p
    else
      match wOf l G v p.1.1.1.2 (bitsToNat p.2.2) with
      | none => WeldedPath.ket p
      | some w =>
        if w = v then
          WeldedPath.ket (((p.1.1.1, p.1.1.2 + natToBits (2 * n + 1) x), p.1.2), p.2)
        else if w = 0 then WeldedPath.ket p
        else
          match toIdx n w with
          | some i =>
            partImg (cpOE (encLabel n) i false) (p.1.1.2, p.1.2.1)
              fun q => (((p.1.1.1, q.1), (q.2, p.1.2.2)), p.2)
          | none => WeldedPath.ket p

/-- `cpWT_∘ := cpO^{inv}_lab · cpO_edg · cpO^{for}_lab · cpO_edg · cpO^{inv}_lab` (p. 22), the compressed
version of `O^{wt}_∘`, on `X ⊗ Y ⊗ L ⊗ C ⊗ Z`. -/
noncomputable def cpWTCirc (l : ℕ) (G : WeldedInstance n) :
    Hil (FullReg l G) →L[ℂ] Hil (FullReg l G) :=
  (cStepInv l G).comp ((cStepEdge l G).comp ((cStepFor l G).comp
    ((cStepEdge l G).comp (cStepInv l G))))

end WeldedTreeHard


