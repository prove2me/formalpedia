-- Prove2me | Definitions.hex_21.hex_6e.Def_MegiddoLP_LL_Spec
-- name    : MegiddoLP_LL_Spec
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:59:51.885747+00:00
-- url     : https://prove2.me/theorems/216e0796-d577-55b2-8669-a65913f2de7f
-- title:
--   Component contracts for Megiddo's LP algorithm in the list language
-- statement:
--   Interface contracts for the components of Megiddo's fixed-dimension LP algorithm written in the list language `MegiddoLP_LL`.
--
--   A component instance placed at base $b$ owns the variable indices $[b, b+\mathrm{sz})$ (scalars and lists share one index space). The file defines:
--
--   1. **Write sets.** `RS.writes` and `OS.writes` give the indices a statement may syntactically modify.
--   2. **Order statistics.** `IsKth k L x` says that $x$ is a $k$-th smallest element of the list $L$ (counted with multiplicity).
--   3. **Geometry helpers.** The truncated dot product $\mathrm{dotN}\,D\,a\,y=\sum_{j<D} a_j y_j$, the sign predicate `SignIs`, the row truncation `trunc`, and the lift maps used by multidimensional search: $\Lambda_{(\lambda_1,\lambda_2)}(\alpha)=(\lambda_1\alpha_0,\lambda_2\alpha_0,\alpha_1,\alpha_2,\dots)$, composed over a context of lift variables (`liftAll`). The constant $B_1=\tfrac12$, $B_{d+1}=B_d^2/6$ is the guaranteed fraction of hyperplanes settled.
--   4. **Contracts.**
--      - `SelOK`: a linear-time selection program returning the $k$-th smallest first entry of a list.
--      - `OracleOK`: an oracle that, given a query hyperplane, either aborts (setting a `done` flag) or returns a truthful side $\sigma=\pm1$ of the hyperplane valid on a level set $X(\theta)$, where the level $\theta$ only decreases.
--      - `MDSOut` and `MDSOK`: multidimensional search in dimension $d$, which, with $O(N)$ work plus a constant number of oracle calls, outputs a permutation of its $N$ input hyperplanes, each with a sign column, and settles at least $\max(1, B_d N)$ of them correctly on $X(\theta)$.
--      - `MMSpec` and `MMOK`: the MinMax problem $\min_y \max_r (r_D-\sum_{j<D} r_j y_j)$, solved in linear time. The program returns either "unbounded below" or a minimizer together with the minimum value.
--   5. **Frame lemma.** `LExec.frame`: an execution leaves every index its statement does not write unchanged.
--
--   These contracts let the selection, search and MinMax components be proved separately and then composed.
-- source:
--   N. Megiddo, Linear Programming in Linear Time When the Dimension Is Fixed, J. ACM 31(1) 1984, https://doi.org/10.1145/2422.322418, Sections 2-4 (multidimensional search, Approach I; the algorithm of Section 4); selection: Blum-Floyd-Pratt-Rivest-Tarjan 1973.

import Definitions.hex_6b.hex_04.Def_MegiddoLP_LL
import Mathlib

namespace MegiddoLP.LL

def RS.writes : RS → ℕ → Prop
  | .skip, _ => False
  | .seq a b, s => a.writes s ∨ b.writes s
  | .set t _, s => s = t
  | .ite _ a b, s => a.writes s ∨ b.writes s
  | .emit L _, s => s = L
  | .next a b, s => a.writes s ∨ b.writes s

def OS.writes : OS → ℕ → Prop
  | .skip, _ => False
  | .seq a b, s => a.writes s ∨ b.writes s
  | .set t _, s => s = t
  | .ite _ a b, s => a.writes s ∨ b.writes s
  | .loop _ body, s => body.writes s
  | .clear L, s => s = L
  | .scan _ _ body, s => body.writes s
  | .scanLast _ _ _ body, s => body.writes s
  | .dropLast L _, s => s = L
  | .loadLP L _, s => s = L

def IsKth (l : List ℝ) (k : ℕ) (x : ℝ) : Prop :=
  x ∈ l ∧ (l.filter (fun y => decide (y < x))).length < k ∧
    k ≤ (l.filter (fun y => decide (y ≤ x))).length

def SignIs (t s : ℝ) : Prop := (s = 1 ∧ 0 < t) ∨ (s = -1 ∧ t < 0)

noncomputable def dotN (D : ℕ) (u v : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range D, u j * v j

noncomputable def trunc (w : ℕ) (r : Row) : Row := fun j => if j < w then r j else 0

noncomputable def lift1 (l1 l2 : ℝ) (α : ℕ → ℝ) : ℕ → ℝ :=
  fun j => if j = 0 then l1 * α 0 else if j = 1 then l2 * α 0 else α (j - 1)

noncomputable def liftAll (ctx : List (ℕ × ℕ)) (sc : ℕ → ℝ) (α : ℕ → ℝ) : ℕ → ℝ :=
  ctx.foldl (fun a pr => lift1 (sc pr.1) (sc pr.2) a) α

noncomputable def Bc : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2
  | d + 2 => Bc (d + 1) ^ 2 / 6

structure SelOK (sel : ℕ → ℕ → ℕ → ℕ → OS) (sz w C : ℕ) : Prop where
  wf : ∀ W V b Y k r, w ≤ W → b + sz ≤ V → Y < V → (sel b Y k r).wf W V
  writes : ∀ b Y k r s, (sel b Y k r).writes s → (b ≤ s ∧ s < b + sz) ∨ s = r
  spec : ∀ (inp : ℤ → ℝ) (E : Env) (b Y k r k0 : ℕ), Y < b → k < b → r < b →
    E.sc k = (k0 : ℝ) → 1 ≤ k0 → k0 ≤ (E.ls Y).length →
    ∃ E' c, LExec inp (sel b Y k r) E E' c ∧ c ≤ C * ((E.ls Y).length + 1) ∧
      IsKth ((E.ls Y).map fun row => row 0) k0 (E'.sc r)

structure OracleOK (inp : ℤ → ℝ) (orc : OS) (Dtop qv σv doneV θv : ℕ) (Inv : Env → Prop)
    (X : ℝ → Set (ℕ → ℝ)) (Ko : ℕ) : Prop where
  antitone : ∀ θ θ' : ℝ, θ' ≤ θ → X θ' ⊆ X θ
  run : ∀ E, Inv E → ∃ E' c, LExec inp orc E E' c ∧ c ≤ Ko ∧ Inv E' ∧
    (E.sc doneV ≠ 0 → E'.sc doneV ≠ 0) ∧
    (E'.sc doneV = 0 → E'.sc θv ≤ E.sc θv ∧ ((X (E.sc θv)).Nonempty → (X (E'.sc θv)).Nonempty) ∧
      (E'.sc σv = 1 ∨ E'.sc σv = -1) ∧
      ((∃ j < Dtop, E.sc (qv + j) ≠ 0) → ∀ x ∈ X (E'.sc θv),
        SignIs (dotN Dtop (fun j => E.sc (qv + j)) x - E.sc (qv + Dtop)) (E'.sc σv)))

def MDSOut (d p Dtop : ℕ) (Λ : (ℕ → ℝ) → (ℕ → ℝ)) (Xs : Set (ℕ → ℝ)) (ins outs : List Row) :
    Prop :=
  (outs.map (trunc (d + 1 + p))).Perm (ins.map (trunc (d + 1 + p))) ∧
  (∀ o ∈ outs, o (d + 1 + p) ≠ 0 → (o (d + 1 + p) = 1 ∨ o (d + 1 + p) = -1) ∧
    ∀ x ∈ Xs, SignIs (dotN Dtop (Λ (trunc d o)) x - o d) (o (d + 1 + p))) ∧
  Bc d * (ins.length : ℝ) ≤ ((outs.filter fun o => decide (o (d + 1 + p) ≠ 0)).length : ℝ) ∧
  (ins ≠ [] → ∃ o ∈ outs, o (d + 1 + p) ≠ 0)

structure MDSOK
    (mds : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → OS → ℕ → ℕ → ℕ → ℕ → ℕ → OS)
    (sz w C A : ℕ → ℕ → ℕ) : Prop where
  wf : ∀ d p b inV outV ctx orc qv σv doneV θv Dtop W V, 1 ≤ d → w d p ≤ W → b + sz d p ≤ V →
    inV < V → outV < V → orc.wf W V →
    (mds d p b inV outV ctx orc qv σv doneV θv Dtop).wf W V
  writes : ∀ d p b inV outV ctx orc qv σv doneV θv Dtop s,
    (mds d p b inV outV ctx orc qv σv doneV θv Dtop).writes s →
      (b ≤ s ∧ s < b + sz d p) ∨ s = outV ∨ (qv ≤ s ∧ s ≤ qv + Dtop) ∨ orc.writes s
  spec : ∀ (d p b inV outV : ℕ) (ctx : List (ℕ × ℕ)) (orc : OS) (qv σv doneV θv Dtop : ℕ)
    (inp : ℤ → ℝ) (Inv : Env → Prop) (X : ℝ → Set (ℕ → ℝ)) (Ko : ℕ),
    1 ≤ d → ctx.length + d = Dtop →
    inV < b → outV < b → qv + Dtop < b → σv < b → doneV < b → θv < b →
    (∀ pr ∈ ctx, pr.1 < b ∧ pr.2 < b) →
    inV ≠ outV →
    (∀ s, (qv ≤ s ∧ s ≤ qv + Dtop) → s ≠ inV ∧ s ≠ outV ∧ s ≠ σv ∧ s ≠ doneV ∧ s ≠ θv ∧
      ∀ pr ∈ ctx, s ≠ pr.1 ∧ s ≠ pr.2) →
    outV ≠ σv → outV ≠ doneV → outV ≠ θv → (∀ pr ∈ ctx, outV ≠ pr.1 ∧ outV ≠ pr.2) →
    (∀ s, orc.writes s → ¬ (b ≤ s ∧ s < b + sz d p) ∧ s ≠ inV ∧ s ≠ outV ∧
      (∀ pr ∈ ctx, s ≠ pr.1 ∧ s ≠ pr.2) ∧ ¬ (qv ≤ s ∧ s ≤ qv + Dtop)) →
    OracleOK inp orc Dtop qv σv doneV θv Inv X Ko →
    (∀ E E', Inv E → (∀ s, ¬ ((b ≤ s ∧ s < b + sz d p) ∨ s = outV ∨ (qv ≤ s ∧ s ≤ qv + Dtop)) →
      E'.sc s = E.sc s ∧ E'.ls s = E.ls s) → Inv E') →
    ∀ E, Inv E → (∀ r ∈ E.ls inV, ∃ j < d, r j ≠ 0) →
      (∀ pr ∈ ctx, E.sc pr.1 ≠ 0 ∨ E.sc pr.2 ≠ 0) →
      ∃ E' c, LExec inp (mds d p b inV outV ctx orc qv σv doneV θv Dtop) E E' c ∧
        c ≤ C d p * ((E.ls inV).length + 1) + A d p * Ko ∧ Inv E' ∧
        (E.sc doneV ≠ 0 → E'.sc doneV ≠ 0) ∧
        (E'.sc doneV = 0 → E'.sc θv ≤ E.sc θv ∧
          ((X (E.sc θv)).Nonempty → (X (E'.sc θv)).Nonempty) ∧
          MDSOut d p Dtop (liftAll ctx E.sc) (X (E'.sc θv)) (E.ls inV) (E'.ls outV))

noncomputable def gval (D : ℕ) (r : Row) (y : ℕ → ℝ) : ℝ := r D - dotN D r y

def MMSpec (D : ℕ) (G : List Row) (fin val : ℝ) (x : ℕ → ℝ) : Prop :=
  (fin ≤ 0 ∧ ∀ M : ℝ, ∃ y : ℕ → ℝ, ∀ r ∈ G, gval D r y < M) ∨
  (0 < fin ∧ (∀ r ∈ G, gval D r x ≤ val) ∧ ∀ y : ℕ → ℝ, ∃ r ∈ G, val ≤ gval D r y)

structure MMOK (mm : ℕ → ℕ → OS) (sz w C : ℕ → ℕ) : Prop where
  szge : ∀ D, D + 2 ≤ sz D
  wf : ∀ D b W V, w D ≤ W → b + sz D ≤ V → (mm D b).wf W V
  writes : ∀ D b s, (mm D b).writes s → b ≤ s ∧ s < b + sz D
  spec : ∀ (D b : ℕ) (inp : ℤ → ℝ) (E : Env), ∃ E' c, LExec inp (mm D b) E E' c ∧
    c ≤ C D * ((E.ls b).length + 1) ∧
    MMSpec D (E.ls b) (E'.sc b) (E'.sc (b + 1)) (fun j => E'.sc (b + 2 + j))

end MegiddoLP.LL


namespace MegiddoLP.LL

theorem RS.run_frame (r : Row) (body : RS) (s : ℕ) (hs : ¬ body.writes s) :
    ∀ st : RSt, (body.run r st).sc s = st.sc s ∧ (body.run r st).out s = st.out s := by
  induction body with
  | skip => intro st; exact ⟨rfl, rfl⟩
  | seq a b iha ihb =>
    intro st
    simp only [RS.writes, not_or] at hs
    obtain ⟨h1, h2⟩ := iha hs.1 st
    obtain ⟨h3, h4⟩ := ihb hs.2 (a.run r st)
    exact ⟨by simp only [RS.run]; rw [h3, h1], by simp only [RS.run]; rw [h4, h2]⟩
  | set t e =>
    intro st
    simp only [RS.writes] at hs
    exact ⟨by simp only [RS.run]; rw [Function.update_of_ne hs], rfl⟩
  | ite e a b iha ihb =>
    intro st
    simp only [RS.writes, not_or] at hs
    simp only [RS.run]
    split_ifs
    · exact iha hs.1 st
    · exact ihb hs.2 st
  | emit L es =>
    intro st
    simp only [RS.writes] at hs
    exact ⟨rfl, by simp only [RS.run]; rw [Function.update_of_ne hs]⟩
  | next a b iha ihb =>
    intro st
    simp only [RS.writes, not_or] at hs
    simp only [RS.run]
    rcases st with ⟨sc, out, cur, r2⟩
    cases cur with
    | nil => exact ihb hs.2 _
    | cons h t => exact iha hs.1 _

theorem foldl_run_frame (body : RS) (s : ℕ) (hs : ¬ body.writes s) :
    ∀ (rows : List Row) (st : RSt),
      (rows.foldl (fun st r => body.run r st) st).sc s = st.sc s ∧
      (rows.foldl (fun st r => body.run r st) st).out s = st.out s := by
  intro rows
  induction rows with
  | nil => intro st; exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    intro st
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (body.run r st)
    obtain ⟨h3, h4⟩ := RS.run_frame r body s hs st
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem scanEnv_frame (E : Env) (Z : Option ℕ) (body : RS) (rows : List Row) (s : ℕ)
    (hs : ¬ body.writes s) : (scanEnv E Z body rows).sc s = E.sc s ∧
      (scanEnv E Z body rows).ls s = E.ls s := by
  unfold scanEnv
  exact foldl_run_frame body s hs rows _

theorem LExec.frame {inp : ℤ → ℝ} {P : OS} {E E' : Env} {c : ℕ} (h : LExec inp P E E' c) :
    ∀ s, ¬ P.writes s → E'.sc s = E.sc s ∧ E'.ls s = E.ls s := by
  induction h with
  | skip => intro s _; exact ⟨rfl, rfl⟩
  | seq _ _ ih1 ih2 =>
    intro s hs
    simp only [OS.writes, not_or] at hs
    obtain ⟨a1, a2⟩ := ih1 s hs.1
    obtain ⟨b1, b2⟩ := ih2 s hs.2
    exact ⟨b1.trans a1, b2.trans a2⟩
  | set =>
    intro s hs
    simp only [OS.writes] at hs
    exact ⟨by simp only; rw [Function.update_of_ne hs], rfl⟩
  | iteT _ _ ih =>
    intro s hs; simp only [OS.writes, not_or] at hs; exact ih s hs.1
  | iteF _ _ ih =>
    intro s hs; simp only [OS.writes, not_or] at hs; exact ih s hs.2
  | loopExit => intro s _; exact ⟨rfl, rfl⟩
  | loopStep _ _ _ ih1 ih2 =>
    intro s hs
    obtain ⟨a1, a2⟩ := ih1 s hs
    obtain ⟨b1, b2⟩ := ih2 s hs
    exact ⟨b1.trans a1, b2.trans a2⟩
  | clear =>
    intro s hs
    simp only [OS.writes] at hs
    exact ⟨rfl, by simp only; rw [Function.update_of_ne hs]⟩
  | scan =>
    intro s hs
    simp only [OS.writes] at hs
    exact scanEnv_frame _ _ _ _ s hs
  | scanLast k _ _ =>
    intro s hs
    simp only [OS.writes] at hs
    exact scanEnv_frame _ _ _ _ s hs
  | dropLast k _ _ =>
    intro s hs
    simp only [OS.writes] at hs
    exact ⟨rfl, by simp only; rw [Function.update_of_ne hs]⟩
  | loadLP n _ =>
    intro s hs
    simp only [OS.writes] at hs
    exact ⟨rfl, by simp only; rw [Function.update_of_ne hs]⟩

end MegiddoLP.LL


