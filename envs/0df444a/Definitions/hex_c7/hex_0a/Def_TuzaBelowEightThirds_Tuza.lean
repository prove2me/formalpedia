-- Prove2me | Definitions.hex_c7.hex_0a.Def_TuzaBelowEightThirds_Tuza
-- name    : TuzaBelowEightThirds_Tuza
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T10:55:16.784596+00:00
-- url     : https://prove2.me/theorems/c70a162d-a1c0-51be-9aa4-98a3a98c1846
-- title:
--   Simultaneous Switch Rows, Global Packing Census, Cover Accounting, and Baseline Budget
-- statement:
--   This module defines the abstract algebraic and Boolean-cube structures governing simultaneous switching on $T = Q_L^{\mathrm{priv}} \cup Q_L^{\mathrm{safe}}$, global census accounting, and the noncircular $8/3$ baseline budget. Over a finite switch index type $I$, the inductive type `Tuza.Row I` models the edge-occupancy profile of an unpaired root across switch states $w : I \to \mathrm{Bool}$: `.fixed n` has $n$ fixed occupied edges and no moving edges; `.one n hn i a` has $n \in \{1, 2\}$ fixed occupied edges and one moving edge controlled by coordinate $i$ with occupied polarity $a$; and `.two i j hne a b` has $1$ fixed occupied edge and two moving edges controlled by distinct coordinates $i \neq j$ with polarities $a, b$. For each row $r$ and switch state $w$, `Row.occ r w` counts occupied edges, `Row.free r w` counts free moving edges, `Row.loss r w` evaluates the signed local discrepancy $\mathrm{free}(r, w) - \mathbf{1}_{\mathrm{occ}(r,w)=1} - 3\,\mathbf{1}_{\mathrm{occ}(r,w)=3}$, and `toggle i` is the involutive coordinate-flip permutation on $I \to \mathrm{Bool}$.
--
--   The record `Tuza.Counts` collects the eight integer configuration parameters $(k, \tau, a, p, m, u, v, j)$ and defines six derived invariants: packing deficit $\eta = k - a - m$, edge-cover slack $d = 3k - \tau$, regional margin $t = d - a$, adjusted paired-root margin $V = t - u + v$, full-root budget $B = k + d + 6\eta - 2a - p - j$, and $8/3$-gap $x = 8k - 3\tau$. For a toggled set of size $b + \lambda_{\mathrm{safe}}$ with $v_T^{\mathrm{ex}}$ excess toggled links, `Counts.Census` packages the per-state occupancy, marked-packing, regional, paired-root, full-root, and complementary-switch inequalities at a switch configuration $w$. The bundled lemma `Counts.free_packing` derives both equivalent forms of the exact-$u$ free-page packing upper bound $f \le d + 9\eta - a + u + 2(m - p) + t = u + 2j + 2B - 5\eta$ from the second marked-packing application.
--
--   Finally, `Counts.Covers` encapsulates the refined cover-accounting data ($s, h, y, L, b, \mu, M_{24}, M_3, \lambda_{\mathrm{safe}}, \lambda_{\mathrm{root}}, u_{\mathrm{sa}}, v_T^{\mathrm{ex}}$, plus scaled boundary and contact weights `boundary` and `contacts`) together with all nonnegativity, partition, set-aside cap, page-cover, regional, boundary, contact, and two-coloring inequalities (without assuming independence among coloring rules). Bundled results `Counts.budget` ($12\eta + 3B + M_{24} + 3M_3 + 2V \le 9x$) and `Counts.baseline` ($0 \le B \implies 3\tau \le 8k$) establish the noncircular $8/3$ baseline bound, while `Counts.Strict` expresses the strict integer coloring inequality $8\tau < 4(3k + 3a + p) + 8(p - s - h) + \mathrm{boundary} + \mathrm{contacts}$ needed to retain positive cluster slack.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Sections 2, 4, 5, and 6 / Tuza.lean

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

namespace TuzaBelowEightThirds

namespace Tuza

variable {I R : Type} [DecidableEq I] [Fintype I] [Fintype R]

/-- The constant field counts fixed occupied edges. Each row has at
least one such edge, so at most two edges can depend on switches. -/
inductive Row (I : Type) where
  | fixed (n : ℤ)
  | one (n : ℤ) (hn : n = 1 ∨ n = 2) (i : I) (a : Bool)
  | two (i j : I) (hne : i ≠ j) (a b : Bool)

def Row.occ : Row I → (I → Bool) → ℤ
  | .fixed n, _ => n
  | .one n _ i a, w => n + if w i = a then 1 else 0
  | .two i j _ a b, w => 1 + (if w i = a then 1 else 0) + (if w j = b then 1 else 0)

/-- Free edges of the chosen tetrahedra, excluding any permanently free edges. -/
def Row.free : Row I → (I → Bool) → ℤ
  | .fixed _, _ => 0
  | .one _ _ i a, w => if w i = a then 0 else 1
  | .two i j _ a b, w => (if w i = a then 0 else 1) + (if w j = b then 0 else 1)

def Row.loss (r : Row I) (w : I → Bool) : ℤ :=
  r.free w - (if r.occ w = 1 then 1 else 0) - (if r.occ w = 3 then 3 else 0)

def toggle (i : I) : Equiv.Perm (I → Bool) where
  toFun w j := if j = i then !(w j) else w j
  invFun w j := if j = i then !(w j) else w j
  left_inv w := by funext j; by_cases h : j = i <;> simp [h]
  right_inv w := by funext j; by_cases h : j = i <;> simp [h]


/-- Data of a packing and the two auxiliary packings, with cover size tau. -/
structure Counts where
  k : ℤ
  tau : ℤ
  a : ℤ
  p : ℤ
  m : ℤ
  u : ℤ
  v : ℤ
  j : ℤ

namespace Counts

variable (c : Counts)

def eta := c.k - c.a - c.m
def d := 3*c.k - c.tau
def t := c.d - c.a
def V := c.t - c.u + c.v
def B := c.k + c.d + 6*c.eta - 2*c.a - c.p - c.j
def x := 8*c.k - 3*c.tau

/-- Graph inputs for one configuration of the toggled set
`T = Q_L^{priv} ∪ Q_L^{safe}` of size `b + lam_safe`, with `v_T_ex` extra
toggled links beyond the `v` representative private links. All roots meet K.
The unpaired rows need only account for a subset of all full roots. -/
structure Census (c : Counts) (b lam_safe v_T_ex : ℤ) (rows : R → Row I) (w : I → Bool) where
  c1 : ℤ
  c3 : ℤ
  touched : ℤ
  full_nonneg : 0 ≤ c3
  occupied : 2*c.k - c1 + c3 = 3*(c.a + c.m) - 2*c.a - c.p
  marked : c.tau + 9*(c.a+c.m) + c1 + c.j ≤ 12*c.k
  regional : c.tau + c.a + touched ≤ 3*c.k
  paired : c.a - touched - 2*(c.m-c.p) ≤
    c1 - ∑ r, (if (rows r).occ w = 1 then (1 : ℤ) else 0)
  subset_full : (∑ r, (if (rows r).occ w = 3 then (3 : ℤ) else 0)) ≤ 3*c3
  complement : 2*(b + lam_safe) ≤ c.V + v_T_ex + ∑ r, (rows r).free w


/-- A second application of the mark lemma to free pages and surviving
paired roots, preserving exact `c.u` without relaxing `u ≤ t`. Here `f` counts
the chosen pages, `r` the eligible paired roots before removing intersections,
and `lost` the number removed. Both equivalent algebraic forms are returned. -/
theorem free_packing (f r lost : ℤ)
    (paired : c.a - c.u - 2*(c.m-c.p) ≤ r)
    (switched : c.tau + c.a + lost ≤ 3*c.k)
    (marked : c.tau + 9*(c.a+c.m) + f + r - lost ≤ 12*c.k) :
    f ≤ c.d + 9*c.eta - c.a + c.u + 2*(c.m-c.p) + c.t ∧
    f ≤ c.u + 2*c.j + 2*c.B - 5*c.eta := by
  constructor
  · unfold t d eta
    linarith only [paired, switched, marked]
  · unfold B d eta
    linarith only [paired, switched, marked]

/-- Each rule costs eight times its probability of selecting its edge.
`L` counts singleton groups (`b + lam_safe + lam_root`), `M24` counts
nonsingleton groups of size `2` or at least `4`, `M3` counts size-`3` groups,
`u_sa` counts uncovered set-aside boundary triangles (capped at `2` per
untouched position), and `v_T_ex` counts extra toggled links beyond `v`.
No assumption of independence among rules. -/
structure Covers (c : Counts) where
  s : ℤ
  h : ℤ
  y : ℤ
  L : ℤ
  b : ℤ
  mu : ℤ
  M24 : ℤ
  M3 : ℤ
  lam_safe : ℤ
  lam_root : ℤ
  u_sa : ℤ
  v_T_ex : ℤ
  boundary : ℤ
  contacts : ℤ
  deficit : 0 ≤ c.eta
  private_links : 0 ≤ c.v
  matching : 0 ≤ mu
  groups24 : 0 ≤ M24
  groups3 : 0 ≤ M3
  root_pages : 0 ≤ lam_root
  hinges : c.j ≤ b
  y_eq : y = L + M24 + M3
  L_eq : L = b + lam_safe + lam_root
  set_aside_links : u_sa ≤ c.u - c.v
  set_aside_groups : u_sa ≤ lam_safe + 2*M24 + 3*M3
  extra_toggled : v_T_ex ≤ b - c.j + lam_safe
  residual : c.tau + c.p ≤ 3*(c.a+c.m) + h + y
  pages : c.tau + L + h + b ≤ 3*(c.a+c.m) + c.j
  regional : c.tau + c.a + c.u + mu ≤ 3*c.k
  boundary_cost : boundary ≤ 4*mu + 4*c.u + 2*u_sa
  contact_cost : 10*M24 + 12*M3 + 8*L + contacts ≤ 8*s + b + 2*c.j
  coloring : 8*c.tau ≤ 4*(3*c.k+3*c.a+c.p) + 8*(c.p-s-h) + boundary + contacts

theorem budget (z : Covers c) :
    12*c.eta + 3*c.B + z.M24 + 3*z.M3 + 2*c.V ≤ 9*c.x := by
  unfold B V x t d eta
  linarith only [z.residual, z.pages, z.regional, z.boundary_cost,
    z.contact_cost, z.set_aside_links, z.y_eq, z.coloring]

theorem baseline (z : Covers c) (hb : 0 ≤ c.B) : 3*c.tau ≤ 8*c.k := by
  have hv : 0 ≤ c.V := by
    unfold V t d
    linarith only [z.regional, z.private_links, z.matching]
  have h := budget c z
  unfold x at h
  linarith only [h, hb, hv, z.deficit, z.groups24, z.groups3]

/-- If at least one coloring costs strictly more than tau, the integer
rule bound has slack at least one in units of an eighth. -/
def Strict (z : Covers c) : Prop :=
  8*c.tau < 4*(3*c.k+3*c.a+c.p) + 8*(c.p-z.s-z.h) + z.boundary + z.contacts


end Counts

end Tuza

end TuzaBelowEightThirds


