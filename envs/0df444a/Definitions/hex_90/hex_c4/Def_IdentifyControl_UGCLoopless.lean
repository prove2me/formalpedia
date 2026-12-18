-- Prove2me | Definitions.hex_90.hex_c4.Def_IdentifyControl_UGCLoopless
-- name    : IdentifyControl_UGCLoopless
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T12:18:46.255773+00:00
-- url     : https://prove2.me/theorems/90c42aa4-a191-5c3f-8547-5360b38ad11f
-- title:
--   Unique Games Conjecture for loopless instances
-- statement:
--   The Unique Games Conjecture restricted to instances without self-loops.
--
--   For all $\eta,\gamma>0$ there is an alphabet size $N>0$ such that every $\mathsf{NP}$ language $\mathcal L$ over a finite nonempty alphabet has a polynomial-time reduction $x\mapsto G_x$ to Unique Games instances with alphabet $[N]$ such that
--
--   1. $G_x$ has at least one constraint and no constraint of the form $(u,u,\pi)$;
--   2. if $x\in\mathcal L$ then $\mathrm{val}(G_x)\ge1-\eta$;
--   3. if $x\notin\mathcal L$ then $\mathrm{val}(G_x)\le\gamma$.
--
--   Here $\mathrm{val}(G)$ is the largest fraction of constraints satisfied by a labeling, and polynomial time refers to the code `UGInst.enc` of $G_x$. Khot and Regev (Section 3) work with unique label cover instances in which every constraint joins two distinct variables; this statement is the form of the conjecture their transformations start from. The mission's `UGC` allows unary constraints $(u,u,\pi)$, which no bipartite cover can simulate, so the passage from `UGC` to this form is a separate step.
--
--   **Formalization Note** Stated on the `CookPvsNP` machine model, like `UGC` in `IdentifyControl_Complexity`.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 2.3 (Conjecture 2.2) and Section 3 (instances with constraints between distinct variables)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity

set_option autoImplicit false

/-!
# The Unique Games Conjecture for instances without self-loops

Khot and Regev (J. Comput. Syst. Sci. 74 (2008), §3) work with unique label cover instances whose
constraints always join two distinct variables. The mission's `UGC` allows constraints between a
variable and itself; `UGCLoopless` is the same gap statement restricted to instances with a positive
alphabet, at least one constraint, and no constraint of the form `(u, u, π)`.
-/

namespace IdentifyControl.KR

/-- **Unique Games Conjecture, loopless form**: for all `η, γ > 0` there is an alphabet size
`N > 0` such that every `NP` language over a finite nonempty alphabet reduces in polynomial time to
Unique Games instances with alphabet `[N]`, at least one constraint and no self-loops, mapping
members to instances of value at least `1 − η` and non-members to instances of value at most `γ`. -/
def UGCLoopless : Prop :=
  ∀ η γ : ℝ, 0 < η → 0 < γ → ∃ N : ℕ, 0 < N ∧
    ∀ (Sym' : Type) [Fintype Sym'] [Nonempty Sym'] (L : CookPvsNP.Lang Sym'),
      L ∈ CookPvsNP.NP Sym' →
        ∃ red : List Sym' → UGInst,
          CookPvsNP.PolyTimeComputable (fun x => (red x).enc) ∧
          ∀ x, (red x).N = N ∧ 0 < (red x).edges.length ∧ (∀ e ∈ (red x).edges, e.1 ≠ e.2.1) ∧
            (x ∈ L → 1 - η ≤ (red x).val) ∧ (x ∉ L → (red x).val ≤ γ)

end IdentifyControl.KR


