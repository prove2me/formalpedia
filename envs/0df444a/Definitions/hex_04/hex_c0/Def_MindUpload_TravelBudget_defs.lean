-- Prove2me | Definitions.hex_04.hex_c0.Def_MindUpload_TravelBudget_defs
-- name    : MindUpload_TravelBudget_defs
-- status  : Definition
-- author  : @YannFournier
-- created : 2026-12-14T11:42:29.131457+00:00
-- url     : https://prove2.me/theorems/04c0a9ce-eee2-500e-af62-632427bb468b
-- title:
--   Bounded-step trace predicate Travel and ceiling slots
-- statement:
--   Let $C\ge 1$ be a step capacity. A *trace* is built from a sequence of updates; each update is either a rise or a fall of the state by an amount $x$ with $0\le x\le C$ (an update of size $0$ leaves the state unchanged but still counts as a tick). The inductive predicate $\mathrm{Travel}_C(u,d,p,q)$ holds when a trace has exactly $u$ rising updates with total rise $p$ and $d$ falling updates with total fall $q$. It is built from the empty trace $\mathrm{Travel}_C(0,0,0,0)$ by appending a rising update of size $x\le C$, which turns $(u,d,p,q)$ into $(u+1,d,p+x,q)$, or a falling update of size $x\le C$, which turns $(u,d,p,q)$ into $(u,d+1,p,q+x)$.
--
--   The function $\mathrm{slots}(a,C)=\lfloor (a+C-1)/C\rfloor$ is the natural-number form of the ceiling $\lceil a/C\rceil$ for $C\ge1$: the least number of updates of size at most $C$ needed to add up to at least $a$.
--
--   These definitions are a faithful, self-contained re-publication of the local definitions in the preamble of the Prove2Me theorem cf6dd5ca-5bcc-5e67-8a4a-3a782e1f7c30 (MindUpload.TravelBudget), with identical Lean code, so that they can be imported as a platform definition module.
--
--   **Formalization Note** The namespace is MindUpload.TravelBudget; $\mathrm{Travel}$ is a Prop-valued inductive family and $\mathrm{slots}$ uses truncated natural-number subtraction, which is harmless since it is only used with $C>0$.
-- source:
--   https://mind-upload.com/science.html (clean re-publication of the local definitions of Prove2Me theorem cf6dd5ca-5bcc-5e67-8a4a-3a782e1f7c30)

import Mathlib.Data.Nat.Basic

namespace MindUpload.TravelBudget

inductive Travel (cap : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | nil : Travel cap 0 0 0 0
  | up {u d p q x : ℕ} : x ≤ cap → Travel cap u d p q →
      Travel cap (u+1) d (p+x) q
  | down {u d p q x : ℕ} : x ≤ cap → Travel cap u d p q →
      Travel cap u (d+1) p (q+x)

def slots (amount cap : ℕ) : ℕ := (amount + cap - 1) / cap

end MindUpload.TravelBudget


