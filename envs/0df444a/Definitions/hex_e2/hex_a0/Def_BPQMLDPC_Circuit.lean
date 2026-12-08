-- Prove2me | Definitions.hex_e2.hex_a0.Def_BPQMLDPC_Circuit
-- name    : BPQMLDPC_Circuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:45.879102+00:00
-- url     : https://prove2.me/theorems/e2a07db2-9a84-51a1-b818-4a3e51d940b5
-- title:
--   The operational depth-$t$ BPQM circuit on a computation tree and its success projectors
-- statement:
--   Every variable position of a depth-$t$ computation tree carries one channel-output qudit $\mathbb C^q$ (canonical form, Eq. (2)), so the circuit acts on $\bigotimes_{\text{positions}}\mathbb C^q$.
--
--   The **depth-$t$ BPQM circuit** for a physical symmetric PSC with eigen list $\lambda$ returns a unitary $U$ and, for every computational-basis value of the herald registers, the eigen list of the PSC left in the root register. Depth $0$: $U=I$. Depth $t+1$, in order (Section 3.3):
--   1. the circuits of all child subtrees, in parallel on their disjoint registers;
--   2. at each check branch: $U_{\times a_s}$ on each child root register (a PSC in $u_s=a_sc_s$); then for each further child $U_{\times(-1)}$ followed by the check-node unitary $U^{\boxplus}$ (Eq. (6)), which keeps a PSC in $u_0+\dots+u_s$ in the first register (convention $c_1-c_2=c_3$, p. 9) with the conditional eigen list of Lemma 14 and leaves the herald in the computational basis of the second; finally $U_{\times(-1)}$, giving a PSC in $c=-\sum_su_s$, the normalized check $c+\sum_sa_sc_s=0$;
--   3. at the root: the check messages are combined by herald-controlled bit-node unitaries $U^{\circledast}_{\lambda_{\rm acc},\lambda_r}$ (eigen list of Lemma 15), and then $U^{\circledast}_{\lambda,\lambda_{\rm acc}}$ combines the physical root qudit with the result (Figure 3).
--
--   The **success projector** of the tree is $U^\dagger(\Pi_c\otimes I)U$ with $\Pi_c$ the canonical PGM projector of Eq. (8) on the root register (Eq. (15)).
--
--   **Formalization Note** Herald-controlled gates are written as two-qudit gates controlled in the computational basis by the other registers; the BPQM circuit only lets them depend on herald registers. Check branches with no incoming child (degree-one checks) get no gates. The multiplication permutations are written as separate gates; the paper absorbs them into the adjacent $U^{\boxplus}$, which is the same product.
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Section 3.1 (Eqs. (5)-(7), herald-controlled bit node), pp. 11-12; Section 3.3, Figures 1-3, pp. 14-16; Eq. (15), p. 20

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_cd.hex_bf.Def_QaryBPQM_Unitaries
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees

/-!
# The operational BPQM circuit on a computation tree

Mandal, Piveteau, Renes, Pfister, arXiv:2609.05857v2, Section 3.1 (Eqs. (5)–(7), the herald-controlled
bit-node operation, PDF pp. 11–12) and Section 3.3 (operational BPQM on a tree factor graph,
Figures 1–3, PDF pp. 14–16).

Every variable node of a depth-`t` computation tree carries one physical channel output, a qudit
`ℂ^q` in the canonical form of Eq. (2). The BPQM node unitaries act on pairs of these qudits:
`U^⊞` (Eq. (6), `QaryBPQM.Ucheck`) leaves the combined symmetric-PSC output in its first register
and the check herald in the computational basis of its second register; the bit-node unitary
`U^⊛_{λ₁,λ₂}` (`QaryBPQM.Ubit`) leaves the combined PSC in its first register and `|0⟩` in its
second; `U_{×a}` (Eq. (7), `Umul`) acts on one register. So the whole circuit is a unitary on
`⊗_{positions} ℂ^q`, the registers indexed by the variable positions of the tree, and the herald
values (computational-basis values of herald registers) select the conditional eigen lists that
parametrize the later bit-node unitaries.
-/

noncomputable section

namespace BPQMLDPC

open Finset QaryBPQM
open scoped Kronecker Matrix

/-! ## Positions in a computation tree -/

/-- The **variable positions** of the depth-`t` computation tree with degree tree `D`: the root, or
a position in the subtree of child `s` of check branch `r`. -/
def VPosD : (t : ℕ) → DTree t → Type
  | 0, _ => Unit
  | t + 1, D => Option (Σ r : Fin (D.vdeg - 1), Σ s : Fin ((D.br r).1 - 1), VPosD t ((D.br r).2 s))

/-- The **check positions** of the depth-`t` computation tree: a check `r` adjacent to the root, or a
check position in the subtree of child `s` of check `r`. -/
def CPosD : (t : ℕ) → DTree t → Type
  | 0, _ => Empty
  | t + 1, D => Σ r : Fin (D.vdeg - 1), Option (Σ s : Fin ((D.br r).1 - 1), CPosD t ((D.br r).2 s))

instance instFintypeVPosD : (t : ℕ) → (D : DTree t) → Fintype (VPosD t D)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | t + 1, D => by
      haveI : ∀ D' : DTree t, Fintype (VPosD t D') := instFintypeVPosD t
      exact inferInstanceAs (Fintype (Option (Σ r : Fin (D.vdeg - 1),
        Σ s : Fin ((D.br r).1 - 1), VPosD t ((D.br r).2 s))))

instance instDecEqVPosD : (t : ℕ) → (D : DTree t) → DecidableEq (VPosD t D)
  | 0, _ => inferInstanceAs (DecidableEq Unit)
  | t + 1, D => by
      haveI : ∀ D' : DTree t, DecidableEq (VPosD t D') := instDecEqVPosD t
      exact inferInstanceAs (DecidableEq (Option (Σ r : Fin (D.vdeg - 1),
        Σ s : Fin ((D.br r).1 - 1), VPosD t ((D.br r).2 s))))

instance instFintypeCPosD : (t : ℕ) → (D : DTree t) → Fintype (CPosD t D)
  | 0, _ => inferInstanceAs (Fintype Empty)
  | t + 1, D => by
      haveI : ∀ D' : DTree t, Fintype (CPosD t D') := instFintypeCPosD t
      exact inferInstanceAs (Fintype (Σ r : Fin (D.vdeg - 1),
        Option (Σ s : Fin ((D.br r).1 - 1), CPosD t ((D.br r).2 s))))

/-- The root position of a computation tree. -/
def VPosD.root : (t : ℕ) → (D : DTree t) → VPosD t D
  | 0, _ => ()
  | t + 1, D => (none : Option (Σ r : Fin (D.vdeg - 1), Σ s : Fin ((D.br r).1 - 1),
      VPosD t ((D.br r).2 s)))

/-- The position `p` of the subtree of child `s` of check branch `r`, seen in the whole tree. -/
def VPosD.child {t : ℕ} {D : DTree (t + 1)} (r : Fin (D.vdeg - 1)) (s : Fin ((D.br r).1 - 1))
    (p : VPosD t ((D.br r).2 s)) : VPosD (t + 1) D :=
  (some ⟨r, s, p⟩ : Option (Σ r : Fin (D.vdeg - 1), Σ s : Fin ((D.br r).1 - 1),
      VPosD t ((D.br r).2 s)))

/-- Case analysis on a position of a depth-`(t+1)` tree: the root, or a child-subtree position. -/
def VPosD.cases {t : ℕ} {D : DTree (t + 1)} {β : Sort _} (p : VPosD (t + 1) D) (hroot : β)
    (hchild : (r : Fin (D.vdeg - 1)) → (s : Fin ((D.br r).1 - 1)) → VPosD t ((D.br r).2 s) → β) :
    β :=
  match (show Option (Σ r : Fin (D.vdeg - 1), Σ s : Fin ((D.br r).1 - 1),
      VPosD t ((D.br r).2 s)) from p) with
  | none => hroot
  | some ⟨r, s, p'⟩ => hchild r s p'

/-- Case analysis on a check position of a depth-`(t+1)` tree. -/
def CPosD.cases {t : ℕ} {D : DTree (t + 1)} {β : Sort _} (p : CPosD (t + 1) D)
    (htop : Fin (D.vdeg - 1) → β)
    (hchild : (r : Fin (D.vdeg - 1)) → (s : Fin ((D.br r).1 - 1)) → CPosD t ((D.br r).2 s) → β) :
    β :=
  match (show Σ r : Fin (D.vdeg - 1), Option (Σ s : Fin ((D.br r).1 - 1),
      CPosD t ((D.br r).2 s)) from p) with
  | ⟨r, none⟩ => htop r
  | ⟨r, some ⟨s, p'⟩⟩ => hchild r s p'

/-! ## Gates on registers -/

/-- A one-qudit gate `G` on register `r` of `⊗_{p ∈ P} ℂ^q` (identity on the other registers). -/
def gate1 {q : ℕ} {P : Type} [Fintype P] [DecidableEq P] (r : P)
    (G : Matrix (ZMod q) (ZMod q) ℂ) : Matrix (P → ZMod q) (P → ZMod q) ℂ :=
  fun x y => if ∀ p, p ≠ r → x p = y p then G (x r) (y r) else 0

/-- A two-qudit gate on registers `(r₁, r₂)` of `⊗_{p ∈ P} ℂ^q`, **controlled in the computational
basis** by the other registers: on the basis block where the other registers hold the values `x`,
it acts as `G x` on `ℂ^q ⊗ ℂ^q` (first factor `r₁`). With `G` constant this is an uncontrolled gate;
the BPQM circuit only lets `G` depend on herald registers, which are disjoint from `r₁, r₂`. -/
def cgate2 {q : ℕ} {P : Type} [Fintype P] [DecidableEq P] (r₁ r₂ : P)
    (G : (P → ZMod q) → Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ) :
    Matrix (P → ZMod q) (P → ZMod q) ℂ :=
  fun x y => if ∀ p, p ≠ r₁ → p ≠ r₂ → x p = y p then G x (x r₁, x r₂) (y r₁, y r₂) else 0

/-! ## The BPQM circuit -/

/-- The **depth-`t` BPQM circuit** on the computation tree with degree tree `D` and coefficient
trajectory `a`, for a physical symmetric PSC with eigen list `λ` (Section 3.3, PDF pp. 14–16). It
returns the pair `(λ_out, U)`: `U` is the unitary on `⊗_{positions} ℂ^q`, and `λ_out x` is the
eigen list of the symmetric PSC left in the root register when the herald registers hold the
computational-basis values in `x` (it never reads the root register).

At depth `0`: `U = I`, `λ_out = λ`. At depth `t+1`, in this order:
1. the depth-`t` circuits of all child subtrees, in parallel on their disjoint registers;
2. at every check branch `r` with `J = j − 1 ≥ 1` incoming children (registers `R_{r,s}` = the
   root registers of the children, holding PSCs in the child symbols `c_s`): `U_{×a_{r,s}}` on every
   `R_{r,s}` (now a PSC in `u_s = a_{r,s} c_s`, eigen list `λ^{(a)}_m = λ_{am}`); then for
   `s = 1, …, J − 1`: `U_{×(−1)}` on `R_{r,s}` (a PSC in `−u_s`) followed by `U^⊞` on
   `(R_{r,0}, R_{r,s})`, which leaves in `R_{r,0}` a PSC in `u_0 + ⋯ + u_s` (convention
   `c₁ − c₂ = c₃`, PDF p. 9) with eigen list `λ^{(⊞,m)}` of Lemma 14 (`QaryBPQM.checkEigen`)
   and the herald `m` in `R_{r,s}`; finally `U_{×(−1)}` on `R_{r,0}`, a PSC in
   `c = −Σ_s u_s` (the normalized check `c + Σ_s a_{r,s} c_s = 0`);
3. at the root: the check messages in `R_{r,0}` (branches with `J ≥ 1`, in increasing `r`) are
   combined by herald-controlled bit-node unitaries `U^⊛_{λ_acc, λ_r}` into the first message
   register, eigen list `λ^⊛` of Lemma 15 (`QaryBPQM.bitEigen`), and then
   `U^⊛_{λ, λ_acc}` combines the physical root register (first) with that register (Figure 3). -/
def bpqm {q : ℕ} [NeZero q] (lam : ZMod q → ℝ) : (t : ℕ) → (D : DTree t) → TrajD q t D →
    ((VPosD t D → ZMod q) → ZMod q → ℝ) × Matrix (VPosD t D → ZMod q) (VPosD t D → ZMod q) ℂ
  | 0, _, _ => (fun _ => lam, 1)
  | t + 1, D, a =>
    let child : (r : Fin (D.vdeg - 1)) → (s : Fin ((D.br r).1 - 1)) →
        ((VPosD t ((D.br r).2 s) → ZMod q) → ZMod q → ℝ) ×
          Matrix (VPosD t ((D.br r).2 s) → ZMod q) (VPosD t ((D.br r).2 s) → ZMod q) ℂ :=
      fun r s => bpqm lam t ((D.br r).2 s) (a r s).2
    let restr : (VPosD (t + 1) D → ZMod q) → (r : Fin (D.vdeg - 1)) →
        (s : Fin ((D.br r).1 - 1)) → VPosD t ((D.br r).2 s) → ZMod q :=
      fun x r s p => x (VPosD.child r s p)
    let R : (r : Fin (D.vdeg - 1)) → Fin ((D.br r).1 - 1) → VPosD (t + 1) D :=
      fun r s => VPosD.child r s (VPosD.root t _)
    let msgReg : Fin (D.vdeg - 1) → VPosD (t + 1) D := fun r =>
      if h : 0 < (D.br r).1 - 1 then R r ⟨0, h⟩ else VPosD.root (t + 1) D
    -- eigen list of the PSC entering the check combination from child `s` of branch `r`
    let term : (r : Fin (D.vdeg - 1)) → Fin ((D.br r).1 - 1) → (VPosD (t + 1) D → ZMod q) →
        ZMod q → ℝ := fun r s x =>
      if s.val = 0 then mulEig (((a r s).1 : (ZMod q)ˣ) : ZMod q) ((child r s).1 (restr x r s))
      else mulEig (-1) (mulEig (((a r s).1 : (ZMod q)ˣ) : ZMod q) ((child r s).1 (restr x r s)))
    -- eigen list of the check-to-variable message of branch `r`
    let msgEig : Fin (D.vdeg - 1) → (VPosD (t + 1) D → ZMod q) → ZMod q → ℝ := fun r x =>
      mulEig (-1) ((List.finRange ((D.br r).1 - 1)).foldl
        (fun acc s => if s.val = 0 then term r s x else checkEigen acc (term r s x) (x (R r s)))
        (fun _ => 0))
    -- the gates of check branch `r`, in application order
    let checkGates : Fin (D.vdeg - 1) → List (Matrix (VPosD (t + 1) D → ZMod q)
        (VPosD (t + 1) D → ZMod q) ℂ) := fun r =>
      if 0 < (D.br r).1 - 1 then
        (List.finRange ((D.br r).1 - 1)).map
            (fun s => gate1 (R r s) (Umul q (((a r s).1 : (ZMod q)ˣ) : ZMod q))) ++
          ((List.finRange ((D.br r).1 - 1)).filter (fun s => s.val ≠ 0)).flatMap
            (fun s => [gate1 (R r s) (Umul q (-1)), cgate2 (msgReg r) (R r s) (fun _ => Ucheck q)]) ++
          [gate1 (msgReg r) (Umul q (-1))]
      else []
    -- the herald-controlled bit-node fold over the check messages
    let rs := (List.finRange (D.vdeg - 1)).filter (fun r => 0 < (D.br r).1 - 1)
    let fold := rs.foldl
      (fun (st : Option (Fin (D.vdeg - 1)) × ((VPosD (t + 1) D → ZMod q) → ZMod q → ℝ) ×
          List (Matrix (VPosD (t + 1) D → ZMod q) (VPosD (t + 1) D → ZMod q) ℂ)) r =>
        match st.1 with
        | none => (some r, msgEig r, st.2.2)
        | some r₀ => (some r₀, fun x => bitEigen (st.2.1 x) (msgEig r x),
            st.2.2 ++ [cgate2 (msgReg r₀) (msgReg r) (fun x => Ubit (st.2.1 x) (msgEig r x))]))
      (none, fun _ => lam, [])
    let out : ((VPosD (t + 1) D → ZMod q) → ZMod q → ℝ) ×
        List (Matrix (VPosD (t + 1) D → ZMod q) (VPosD (t + 1) D → ZMod q) ℂ) :=
      match fold.1 with
      | none => (fun _ => lam, [])
      | some r₀ => (fun x => bitEigen lam (fold.2.1 x),
          fold.2.2 ++ [cgate2 (VPosD.root (t + 1) D) (msgReg r₀) (fun x => Ubit lam (fold.2.1 x))])
    let childPar : Matrix (VPosD (t + 1) D → ZMod q) (VPosD (t + 1) D → ZMod q) ℂ := fun x y =>
      if x (VPosD.root (t + 1) D) = y (VPosD.root (t + 1) D) then
        ∏ r, ∏ s, (child r s).2 (restr x r s) (restr y r s)
      else 0
    let gates := [childPar] ++ (List.finRange (D.vdeg - 1)).flatMap checkGates ++ out.2
    (out.1, gates.reverse.prod)

/-- The depth-`t` BPQM unitary `U` of the computation tree (`(bpqm λ t D a).2`). -/
def bpqmU {q : ℕ} [NeZero q] (lam : ZMod q → ℝ) (t : ℕ) (D : DTree t) (a : TrajD q t D) :
    Matrix (VPosD t D → ZMod q) (VPosD t D → ZMod q) ℂ :=
  (bpqm lam t D a).2

/-- The **success projector** `U†(Π_c ⊗ I)U` of the depth-`t` BPQM measurement on the computation
tree (Eq. (15), PDF p. 20): the canonical PGM projector `Π_c` (Eq. (8)) on the root register,
identity on all other registers, conjugated by the BPQM unitary. -/
def succProjTree {q : ℕ} [NeZero q] (lam : ZMod q → ℝ) (t : ℕ) (D : DTree t) (a : TrajD q t D)
    (c : ZMod q) : Matrix (VPosD t D → ZMod q) (VPosD t D → ZMod q) ℂ :=
  (bpqmU lam t D a)ᴴ * gate1 (VPosD.root t D) (pgmProj q c) * bpqmU lam t D a

end BPQMLDPC


