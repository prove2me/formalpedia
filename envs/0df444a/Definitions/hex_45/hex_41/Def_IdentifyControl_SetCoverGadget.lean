-- Prove2me | Definitions.hex_45.hex_41.Def_IdentifyControl_SetCoverGadget
-- name    : IdentifyControl_SetCoverGadget
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T08:00:37.170717+00:00
-- url     : https://prove2.me/theorems/454127ea-40ae-5437-b33b-cbb31e81cc5a
-- title:
--   The explicit instance $X$ of the Set Cover reduction (Theorem 6.2)
-- statement:
--   The explicitly listed set $X \subseteq \{0,1\}^E$ built from a Set Cover instance in the proof of Theorem 6.2.
--
--   Let $I$ be a Set Cover instance with ground set $U = \{0, \dots, n-1\}$ and a list of sets $T_0, \dots, T_{r-1} \subseteq U$. Put $k = \lceil \log_2 n \rceil$ and $\ell = 2^k$. The arc set
--
--   $$
--   E = \{e_{T_t, i} : t < r,\ i < \ell\} \cup \{e'_j : j < k\}
--   $$
--
--   has $m = r\ell + k$ elements, numbered in the order $e_{T_0,0}, \dots, e_{T_0,\ell-1}, e_{T_1,0}, \dots, e_{T_{r-1},\ell-1}, e'_0, \dots, e'_{k-1}$. The instance `gadgetInst I` lists, as bit strings in this order:
--
--   1. for every $u < n$ and $i < \ell$ (with $u$ the outer index), the vector $x^{u,i}$, which is $1$ on $e_{T,i}$ exactly when $u \in T$, is $0$ on every $e_{T,i'}$ with $i' \neq i$, and carries the binary code of $u$ on $e'_0, \dots, e'_{k-1}$;
--   2. for every $h < \ell$, the vector $\bar x^h$, which is $0$ on every $e_{T,i}$ and carries the binary code of $h$ on $e'_0, \dots, e'_{k-1}$.
--
--   So the instance lists the set $X = \{x^{u,i}\} \cup \{\bar x^h\}$ of the paper as an `ExplicitInst`, the input format of Theorem 6.2. This makes the reduction from Set Cover to minimum identifying sets an actual map between instance codes.
--
--   **Formalization Note** The Set Cover instance is the published `SetCoverThreshold.SetCover.SCInstance` (ground set `Fin n`, a list of `Finset (Fin n)`); `ll` and `kk` are $\ell$ and $k$ from `IdentifyControl_SetCoverX`. A vector is stored as the function `p ↦ (bit string).getD p false` on `Fin m`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 6.2, p. 18 (PDF 19), definition of E, x-bar^h, x^{u,i} and X

import Mathlib
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX
import Definitions.hex_ab.hex_49.Def_SetCoverThreshold_SetCover_Instance

set_option autoImplicit false

/-! # The explicit instance `X` built from a set cover instance (proof of Theorem 6.2)

Klimm and Matuschke, arXiv:2602.16311v1, proof of Theorem 6.2, p. 18 (PDF 19). For a set cover
instance `I` (ground set `U = {0, …, n − 1}`, sets `T_0, …, T_{r−1}`, the published
`SetCoverThreshold.SetCover.SCInstance`), `gadgetInst I` lists the vectors of
`X = {x^{u,i}} ∪ {x̄^h}` explicitly. The arcs are numbered `e_{T_0,0}, …, e_{T_0,ℓ−1}, e_{T_1,0}, …,
e_{T_{r−1},ℓ−1}, e'_0, …, e'_{k−1}` (so `m = r ℓ + k`), and a vector is listed as its bit string in
this order. -/

namespace IdentifyControl.SCX

open SetCoverThreshold.SetCover

/-- The bit string of `x^{u,i}`: on `e_{T,i'}` the indicator of `i' = i ∧ u ∈ T`, then the binary
code of `u` on `e'_0, …, e'_{k−1}`. -/
def xrowList (I : SCInstance) (u : Fin I.n) (i : ℕ) : List Bool :=
  I.sets.flatMap (fun T => (List.range (ll I.n)).map (fun i' => decide (i' = i ∧ u ∈ T))) ++
    (List.range (kk I.n)).map (fun j => u.val.testBit j)

/-- The bit string of `x̄^h`: zero on every `e_{T,i}`, then the binary code of `h`. -/
def browList (I : SCInstance) (h : ℕ) : List Bool :=
  List.replicate (I.sets.length * ll I.n) false ++ (List.range (kk I.n)).map (fun j => h.testBit j)

/-- The explicit instance: `m = r ℓ + k` arcs and the list `x^{u,i}` (`u < n`, `i < ℓ`, `u`
major), then `x̄^h` (`h < ℓ`). -/
def gadgetInst (I : SCInstance) : ExplicitInst where
  m := I.sets.length * ll I.n + kk I.n
  X := (List.finRange I.n).flatMap (fun u => (List.range (ll I.n)).map
          (fun i (p : Fin (I.sets.length * ll I.n + kk I.n)) => (xrowList I u i).getD p.val false)) ++
       (List.range (ll I.n)).map
          (fun h (p : Fin (I.sets.length * ll I.n + kk I.n)) => (browList I h).getD p.val false)

end IdentifyControl.SCX


