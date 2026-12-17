-- Prove2me | Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
-- name    : IdentifyControl_Complexity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:46:17.733297+00:00
-- url     : https://prove2.me/theorems/6b3f439b-eb3d-5ebc-98fe-84cca0be6576
-- title:
--   $\mathrm P\neq\mathrm{NP}$, the Unique Games Conjecture and restricted $\Sigma^p_2$-hardness
-- statement:
--   On the published `CookPvsNP` Turing-machine model:
--
--   - $\mathrm P\neq\mathrm{NP}$: some language over a finite alphabet is in NP but not in P.
--   - A Unique Games instance has vertices $[n]$, alphabet $[N]$ and constraints $(u,v,\pi)$, $\pi$ a permutation, satisfied by a labeling $\ell$ when $\pi(\ell(u))=\ell(v)$; its value is the largest fraction of satisfied constraints. **UGC** (Khot 2002; the form used by Khot–Regev 2008): for all $\eta,\gamma>0$ there is $N$ such that every NP language reduces in polynomial time to Unique Games instances with alphabet $[N]$, members to value $\ge1-\eta$ and non-members to value $\le\gamma$.
--   - **$\Sigma^p_2$-hardness restricted to a class of instances**: every $\Sigma^p_2$ language (published `BudgetCoreExchange.Sigma2P`) reduces in polynomial time to the problem by a reduction whose outputs always lie in the class.
--   - The yes-language of a problem is the set of codes of its yes-instances.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorems 4.4, 4.10, 4.11, 6.2, C.1, C.2, C.4, pp. 11–24 (PDF 12–25)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P

set_option autoImplicit false

namespace IdentifyControl

/-- **P ≠ NP** in the published `CookPvsNP` model: some language over a finite alphabet is in
`NP` but not in `P`.

**Formalization Note** Over every finite alphabet with at least two letters this is equivalent to
`P Sym ≠ NP Sym` (`P ⊆ NP`, and languages can be recoded between such alphabets in polynomial
time). -/
def PneNP : Prop :=
  ∃ (Sym : Type) (_ : Fintype Sym) (L : CookPvsNP.Lang Sym),
    L ∈ CookPvsNP.NP Sym ∧ L ∉ CookPvsNP.P Sym

/-- A **Unique Games instance** with vertices `Fin n`, alphabet `[N] = Fin N` and a list of
constraints `(u, v, π)`, `π` a permutation of the alphabet; a labeling `ℓ` satisfies `(u, v, π)`
when `π(ℓ(u)) = ℓ(v)`. -/
structure UGInst where
  n : ℕ
  N : ℕ
  edges : List (Fin n × Fin n × Equiv.Perm (Fin N))

/-- The fraction of constraints satisfied by a labeling (`0` for a game without constraints). -/
noncomputable def UGInst.satFrac (G : UGInst) (ℓ : Fin G.n → Fin G.N) : ℝ :=
  ((G.edges.filter (fun e => decide (e.2.2 (ℓ e.1) = ℓ e.2.1))).length : ℝ) / G.edges.length

/-- The **value** of a Unique Games instance: the largest fraction of constraints satisfied by a
labeling (`0` when there is no labeling). -/
noncomputable def UGInst.val (G : UGInst) : ℝ :=
  ⨆ ℓ : Fin G.n → Fin G.N, G.satFrac ℓ

/-- The binary code of a Unique Games instance over the alphabet `Fin 3` (bits and a separator):
`n`, `N`, the number of constraints, then each constraint as `u`, `v`, `π(0), …, π(N−1)`. -/
def UGInst.enc (G : UGInst) : List (Fin 3) :=
  let encN : ℕ → List (Fin 3) := fun a => (Nat.bits a).map (fun b => if b then 1 else 0) ++ [2]
  encN G.n ++ encN G.N ++ encN G.edges.length ++
    G.edges.flatMap (fun e => encN e.1.val ++ encN e.2.1.val ++
      (List.ofFn fun i : Fin G.N => encN (e.2.2 i).val).flatten)

/-- The **Unique Games Conjecture** (Khot 2002, in the form used by Khot and Regev 2008, cited by
arXiv:2602.16311v1, proof of Theorem 4.4, p. 11 (PDF 12)): for all `η, γ > 0` there is an alphabet
size `N` such that it is NP-hard to distinguish Unique Games instances with alphabet `[N]` of value
at least `1 − η` from those of value at most `γ`. NP-hardness of the gap problem is Karp style:
every `NP` language over every finite nonempty alphabet maps in polynomial time to instances with
alphabet `[N]`, members to value `≥ 1 − η` and non-members to value `≤ γ`.

**Formalization Note** Stated on the `CookPvsNP` machine model, the model of every other
complexity statement of this mission (the published `RobustBoolPCSP.UGC69` uses a different
machine layer and restricts to loopless games with at least one edge). -/
def UGC : Prop :=
  ∀ η γ : ℝ, 0 < η → 0 < γ → ∃ N : ℕ,
    ∀ (Sym' : Type) [Fintype Sym'] [Nonempty Sym'] (L : CookPvsNP.Lang Sym'),
      L ∈ CookPvsNP.NP Sym' →
        ∃ red : List Sym' → UGInst,
          CookPvsNP.PolyTimeComputable (fun x => (red x).enc) ∧
          ∀ x, (red x).N = N ∧ (x ∈ L → 1 - η ≤ (red x).val) ∧ (x ∉ L → (red x).val ≤ γ)

/-- **Σᵖ₂-hardness of a problem restricted to a class of instances** ("this holds even when
restricted to instances where …", arXiv:2602.16311v1, Theorems C.1, C.2, C.4): every Σᵖ₂ language
over every finite nonempty alphabet reduces in polynomial time to the problem by a reduction whose
outputs always satisfy the restriction `Restr`, mapping members to yes-instances (`Yes`) and
non-members to no-instances. Instances are coded by `enc`. -/
def Sigma2HardOn {α : Type} {Sym : Type} (enc : α → List Sym) (Restr Yes : α → Prop) : Prop :=
  ∀ (Sym' : Type) [Fintype Sym'] [Nonempty Sym'] (L : CookPvsNP.Lang Sym'),
    L ∈ BudgetCoreExchange.Sigma2P Sym' →
      ∃ f : List Sym' → α, CookPvsNP.PolyTimeComputable (fun x => enc (f x)) ∧
        ∀ x, Restr (f x) ∧ (x ∈ L ↔ Yes (f x))

/-- The **language of yes-instances** of a problem: the codes of instances satisfying `Yes`. -/
def yesLang {α : Type} {Sym : Type} (enc : α → List Sym) (Yes : α → Prop) : CookPvsNP.Lang Sym :=
  {w | ∃ I, Yes I ∧ w = enc I}

end IdentifyControl


