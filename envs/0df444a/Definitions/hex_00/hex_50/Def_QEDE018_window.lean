-- Prove2me | Definitions.hex_00.hex_50.Def_QEDE018_window
-- name    : QEDE018_window
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:29:15.85674+00:00
-- url     : https://prove2.me/theorems/00504037-3b3d-50d2-b3aa-382180454cfa
-- title:
--   Window certificates for subcritical random Wang tiles
-- statement:
--   These definitions support the upper bound in the subcritical regime of QED-E018. Fix $m\ge1$ labels $[m]=\{0,\dots,m-1\}$. A *slot* is a pair $(s,d)$ of a label $s$ and a direction $d\in\{N,E,S,W\}$ (indexed $0,1,2,3$); there are $4m$ slots. A *block family* is a finite set $Q$ of sets of slots; it is a *partition* (`part`) if its blocks are nonempty and every slot lies in exactly one block. Write $\operatorname{singles}(Q)$ for the number of one-slot blocks and $\operatorname{excess}(Q)=\sum_{B\in Q}\max(|B|-2,0)$. For permutations $r,u$ of $[m]$, $\operatorname{dis}(r,u)=\#\{s: u(r(s))\ne r(u(s))\}$; the horizontal pair block of $s$ is $\{(s,E),(r(s),W)\}$ and the vertical one is $\{(s,N),(u(s),S)\}$. A partition $Q$ is *$(D,e)$-admissible* if $\operatorname{singles}(Q)\le4D$, $\operatorname{excess}(Q)=e$, and there are permutations $r,u$ with $\operatorname{dis}(r,u)\le D+2(4D+3e)$ such that every two-slot block of $Q$ is a horizontal pair block of $r$ or a vertical pair block of $u$.
--
--   Let $T=(T_1,\dots,T_n)$ be Wang tiles over $[c]$ with edge colours $N,E,S,W$ (the setting of QED-E018), and let $\varphi:[m]\hookrightarrow[n]$ be injective. $T$ is *monochromatic on $Q$ through $\varphi$* (`monoOn`) if any two slots $(s,d),(s',d')$ in a common block of $Q$ carry the same colour: $d(T_{\varphi(s)})=d'(T_{\varphi(s')})$.
--
--   For $L\ge1$ and a labelling $g:[L]^2\to[m]$ of an $L\times L$ square, the *fringe* of $g$ is the number of labels that do not occur at any interior cell (a cell with both coordinates in $[1,L-2]$). The square *matches* $T$ through $\varphi$ if $E(T_{\varphi(g(p))})=W(T_{\varphi(g(p+(1,0)))})$ and $N(T_{\varphi(g(p))})=S(T_{\varphi(g(p+(0,1)))})$ whenever both cells lie in the square.
--
--   Let $P_m=(m+1)^{2\lfloor\sqrt m\rfloor}$ (an upper bound for the number of partitions of $m$). For a radius $R\ge1$ put $M=(2R+1)^2$, $\eta=\log M/R$ and $D_m=\lfloor\eta m\rfloor$; the *stratum weight* is $$\operatorname{st}(\lambda,c,m,D,e)=P_m\,\lambda^m\bigl((8m)^{17}c^2\bigr)^D\Bigl(\frac{(8m)^{12}}{\sqrt c}\Bigr)^e,$$ and the *window bound* is $$W(\lambda,c,R)=\sum_{m=1}^{M}\Bigl(\mathbf 1_{D_m\ge1}\sum_{e=0}^{4m}\operatorname{st}(\lambda,c,m,D_m,e)+\sum_{e=2}^{4m}\operatorname{st}(\lambda,c,m,0,e)\Bigr).$$ Finally $\operatorname{radius}(c)=\lceil c^{1/100}\rceil$.
--
--   A tiling restricted to a suitably chosen square gives either an injective periodic witness or an admissible partition of the slots of the labels it uses; the window bound sums the union-bound cost of all such partitions.
--
--   **Formalization Note** Everything lives in namespace `OpenProblems.QEDE018.WindowCount`. Block families are `Finset (Finset (Fin m × Fin 4))`; `hasSize T a` says that $T$ has an injective periodic witness of size exactly $a$, and `tupleProb c n P` is the fraction of the $c^{4n}$ tuples satisfying $P$.
-- source:
--   Intermediate result toward the QED-E018 open problem (Random Wang tiles), https://floration.github.io/QED/#QED-E018; mission https://prove2.me/missions/QED-E018%3A_Random_Wang_tiles

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness

/-!
Window certificates for subcritical random Wang tiles (QED-E018).

Slots of `m` labelled tiles, families of slot blocks, admissible partitions (few singleton blocks,
small excess, pair blocks given by two almost commuting permutations), monochromatic colourings, and
the explicit numerical bound `windowBound` used for the union bound over window partitions.
-/

namespace OpenProblems.QEDE018.WindowCount
noncomputable section
open scoped BigOperators

abbrev Tuple (c n : ℕ) := Fin n → Fin 4 → Fin c
abbrev Slot (m : ℕ) := Fin m × Fin 4
abbrev Blocks (m : ℕ) := Finset (Finset (Slot m))
abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)
abbrev Cell (L : ℕ) := Fin L × Fin L

def part {m : ℕ} (Q : Blocks m) : Prop :=
  (∀ B ∈ Q, B.Nonempty) ∧ ∀ z : Slot m, ∃! B : Finset (Slot m), B ∈ Q ∧ z ∈ B

def singles {m : ℕ} (Q : Blocks m) : ℕ :=
  (Q.filter (fun B => B.card = 1)).card

def excess {m : ℕ} (Q : Blocks m) : ℕ :=
  ∑ B ∈ Q, (B.card - 2)

def monoOn {c n m : ℕ} (T : Tuple c n) (φ : Fin m ↪ Fin n) (Q : Blocks m) : Prop :=
  ∀ B ∈ Q, ∀ z w : Slot m, z ∈ B → w ∈ B → T (φ z.1) z.2 = T (φ w.1) w.2

def hBlock {m : ℕ} (r : Perm m) (s : Fin m) : Finset (Slot m) :=
  {(s, 1), (r s, 3)}

def vBlock {m : ℕ} (u : Perm m) (s : Fin m) : Finset (Slot m) :=
  {(s, 0), (u s, 2)}

def disagreements {m : ℕ} (r u : Perm m) : ℕ :=
  Nat.card {s : Fin m // u (r s) ≠ r (u s)}

def admissible {m : ℕ} (Q : Blocks m) (D e : ℕ) : Prop :=
  part Q ∧ singles Q ≤ 4 * D ∧ excess Q = e ∧
  ∃ r u : Perm m, disagreements r u ≤ D + 2 * (4 * D + 3 * e) ∧
    ∀ B ∈ Q, B.card = 2 →
      (∃ s, B = hBlock r s) ∨ (∃ s, B = vBlock u s)

def inside {L : ℕ} (p : Cell L) : Prop :=
  0 < p.1.val ∧ p.1.val + 1 < L ∧ 0 < p.2.val ∧ p.2.val + 1 < L

def fringe {L m : ℕ} (g : Cell L → Fin m) : ℕ :=
  Nat.card {s : Fin m // ¬ ∃ p : Cell L, inside p ∧ g p = s}

def squareMatches {c n m L : ℕ} (T : Tuple c n) (φ : Fin m ↪ Fin n)
    (g : Cell L → Fin m) : Prop :=
  ∀ p q : Cell L,
    ((q.1.val = p.1.val + 1 ∧ q.2 = p.2) → T (φ (g p)) 1 = T (φ (g q)) 3) ∧
    ((q.2.val = p.2.val + 1 ∧ q.1 = p.1) → T (φ (g p)) 0 = T (φ (g q)) 2)

def profileBound (m : ℕ) : ℕ := (m + 1) ^ (2 * Nat.sqrt m)

def area (R : ℕ) : ℕ := (2 * R + 1) ^ 2
def boundaryRate (R : ℕ) : ℝ := Real.log (area R : ℝ) / (R : ℝ)
def allowance (R m : ℕ) : ℕ := ⌊boundaryRate R * (m : ℝ)⌋₊
def radius (c : ℕ) : ℕ := ⌈(c : ℝ) ^ (1 / 100 : ℝ)⌉₊

def stratum (l : ℝ) (c m D e : ℕ) : ℝ :=
  (profileBound m : ℝ) * l ^ m *
    (((8 : ℝ) * m) ^ (17 : ℕ) * (c : ℝ) ^ (2 : ℕ)) ^ D *
    ((((8 : ℝ) * m) ^ (12 : ℕ)) / Real.sqrt (c : ℝ)) ^ e

def windowBound (l : ℝ) (c R : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (area R),
    ((if 1 ≤ allowance R m then
        ∑ e ∈ Finset.Icc 0 (4 * m), stratum l c m (allowance R m) e
      else 0) +
     ∑ e ∈ Finset.Icc 2 (4 * m), stratum l c m 0 e)

def hasSize {c n : ℕ} (T : Tuple c n) (a : ℕ) : Prop :=
  ∃ (φ : Fin a ↪ Fin n) (r u : Perm a), IsPeriodicWitness T φ r u

def tupleProb (c n : ℕ) (P : Tuple c n → Prop) : ℝ :=
  (Nat.card {T : Tuple c n // P T} : ℝ) / (c : ℝ) ^ (4 * n)

end
end OpenProblems.QEDE018.WindowCount


