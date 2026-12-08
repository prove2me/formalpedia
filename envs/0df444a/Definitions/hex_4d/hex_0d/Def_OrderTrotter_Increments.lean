-- Prove2me | Definitions.hex_4d.hex_0d.Def_OrderTrotter_Increments
-- name    : OrderTrotter_Increments
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:32:34.383278+00:00
-- url     : https://prove2.me/theorems/4d0d1489-7b11-5894-9f8b-5bce9c2f22da
-- title:
--   Increments $U_k,S_k,\mathcal A_{c,k},F_{k,q},C_{k,q}$, sliced increments, the recursion $W^{[L]}_{\ell,q}$ and the tails $\beta^{[L]}_{F,k,q},\beta^{[L]}_{C,k,q}$
-- statement:
--   For the chain and a gate list: $U_k=e^{-iH_{[1,k]}\tau}$; $S_k$ is the formula with every gate of label $>k$ deleted; $\mathcal A_{c,k}=U_k-S_k$; $F_{k,q}=U_{k-q}^\dagger U_k$, $C_{k,q}=S_{k-q}^\dagger S_k$; $F^{[L]}_{k,q}=e^{iH_{[k-L+1,k-q]}\tau}e^{-iH_{[k-L+1,k]}\tau}$; $C^{[L]}_{k,q}$ is the gate product $S_{k-q}^\dagger S_k$ with every gate of label $\le k-L$ deleted; $\beta^{[L]}_{F,k,q}=\int_0^\tau(\tau-s)\|[H_{k-L},e^{isH_{[k-L+1,k-q]}}H_{[k-q+1,k]}e^{-isH_{[k-L+1,k-q]}}]\|ds$; with $S_k=G_1\cdots G_{M_k}$, $W^{[L]}_{0,q}=I$ and $W^{[L]}_{\ell,q}=W^{[L]}_{\ell-1,q}G_\ell$ ($k-q<j_\ell\le k$), $G_\ell^\dagger W^{[L]}_{\ell-1,q}G_\ell$ ($k-L<j_\ell\le k-q$), $W^{[L]}_{\ell-1,q}$ ($j_\ell\le k-L$); $\beta^{[L]}_{C,k,q}=\sum_{\ell\le M_k,\,j_\ell=k-L}\|[W^{[L]}_{\ell-1,q},G_\ell]\|$. The $q=1$ objects of Sections IV A-C are the $q=1$ instances.
--
--   **Formalization Note** Labels are natural numbers; every theorem using these objects has $q\le L<k$, so the subtractions do not truncate. The $\beta$'s are the paper's explicit expressions.
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Eqs. (27)-(35), (48)-(52), (58)-(67), pp. 8-12

import Mathlib
import Definitions.hex_d2.hex_91.Def_OrderTrotter_Commutator
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_c7.hex_4e.Def_OrderTrotter_ProductFormula

set_option autoImplicit false

/-!
Increments, slices and the nonlocal tails of the full Trotter error bound
(arXiv:2610.03672v1, Section IV, Eqs. (27)-(35), (47)-(52), (56), (58)-(67), pp. 8-12).

Everything is for the chain with local operators `h` (`term n h j = H_j`) and an arbitrary
product formula given by a gate list `gs` (Eq. (8)); `τ` is the step size. Label arithmetic is
on `ℕ`; every statement that uses these objects has `q ≤ L < k`, so no truncation occurs there.
The `q = 1` objects of Sections IV A-C are the `q = 1` instances (`F_k = F_{k,1}`,
`C_k = C_{k,1}`, `F^{[L]}_k = F^{[L]}_{k,1}`, `C^{[L]}_k = C^{[L]}_{k,1}`, `W^{[L]}_ℓ = W^{[L]}_{ℓ,1}`).
-/

namespace OrderTrotter

variable (n : ℕ) (h : ℕ → TwoQubit)

/-- `U_k(τ) := e^{−i H_[1,k] τ}` (Eq. (27)). -/
noncomputable def U (k : ℕ) (τ : ℝ) : Op n := evol (Hsum n h 1 k) τ

/-- The gates of `S_k`: the gate list with every gate of label `> k` deleted (Eq. (28)). -/
def gatesUpTo (gs : GateList) (k : ℕ) : GateList := keep (· ≤ k) gs

/-- `S_k(τ)`: the product formula with every gate of label `> k` replaced by `I` (Eq. (28)). -/
noncomputable def Strunc (gs : GateList) (k : ℕ) (τ : ℝ) : Op n :=
  prodFormula (term n h) (gatesUpTo gs k) τ

/-- `A_{c,k} := U_k − S_k` (Eq. (29)); `A_{c,n} = e^{−iHτ} − S(τ)`. -/
noncomputable def accErr (gs : GateList) (k : ℕ) (τ : ℝ) : Op n :=
  U n h k τ - Strunc n h gs k τ

/-- `F_{k,q} := U_{k−q}† U_k` (Eqs. (30), (59)). -/
noncomputable def evolInc (k q : ℕ) (τ : ℝ) : Op n :=
  star (U n h (k - q) τ) * U n h k τ

/-- `C_{k,q} := S_{k−q}† S_k` (Eqs. (30), (59)). -/
noncomputable def circInc (gs : GateList) (k q : ℕ) (τ : ℝ) : Op n :=
  star (Strunc n h gs (k - q) τ) * Strunc n h gs k τ

/-- The sliced evolution increment `F^{[L]}_{k,q} := e^{i H_[k−L+1,k−q] τ} e^{−i H_[k−L+1,k] τ}`
(Eqs. (35), (61)). -/
noncomputable def evolIncSl (k q L : ℕ) (τ : ℝ) : Op n :=
  evol (Hsum n h (k - L + 1) (k - q)) (-τ) * evol (Hsum n h (k - L + 1) k) τ

/-- The sliced circuit increment `C^{[L]}_{k,q}`: the gate product `S_{k−q}† S_k` with every gate
of label `≤ k − L` deleted (Eqs. (34), p. 12), i.e. `(S_{k−q} restricted to labels in
(k−L, k−q])† (S_k restricted to labels in (k−L, k])`. -/
noncomputable def circIncSl (gs : GateList) (k q L : ℕ) (τ : ℝ) : Op n :=
  star (prodFormula (term n h) (keep (fun j => k - L < j ∧ j ≤ k - q) gs) τ) *
    prodFormula (term n h) (keep (fun j => k - L < j ∧ j ≤ k) gs) τ

/-- The evolution tail `β^{[L]}_{F,k,q} := ∫_0^τ (τ − s) ‖[H_{k−L},
e^{i s H_[k−L+1,k−q]} H_[k−q+1,k] e^{−i s H_[k−L+1,k−q]}]‖ ds` (right-hand side of Eq. (63);
Eq. (47) for `q = 1`). -/
noncomputable def betaF (k q L : ℕ) (τ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..τ, (τ - s) *
    ‖comm (term n h (k - L))
      (evol (Hsum n h (k - L + 1) (k - q)) (-s) * Hsum n h (k - q + 1) k *
        evol (Hsum n h (k - L + 1) (k - q)) s)‖

/-- One step of the sliced gate recursion (Eq. (66)) for the gate `G_ℓ = e^{−i α_ℓ τ H_{j_ℓ}}`:
right-multiply if `k − q < j_ℓ ≤ k`, conjugate `G_ℓ† (·) G_ℓ` if `k − L < j_ℓ ≤ k − q`, unchanged
if `j_ℓ ≤ k − L`. -/
noncomputable def wStep (k q L : ℕ) (τ : ℝ) (W : Op n) (g : ℕ × ℝ) : Op n :=
  if k - q < g.1 ∧ g.1 ≤ k then W * gate (term n h) τ g
  else if k - L < g.1 ∧ g.1 ≤ k - q then star (gate (term n h) τ g) * W * gate (term n h) τ g
  else W

/-- `W^{[L]}_{ℓ,q}` (Eq. (66)): the sliced increment after the first `ℓ` gates `G_1, …, G_ℓ` of
`S_k = G_1 ⋯ G_{M_k}`, starting from `W^{[L]}_{0,q} = I`. -/
noncomputable def Wsl (gs : GateList) (k q L : ℕ) (τ : ℝ) (ℓ : ℕ) : Op n :=
  ((gatesUpTo gs k).take ℓ).foldl (wStep n h k q L τ) 1

/-- The circuit tail `β^{[L]}_{C,k,q} := ∑_{1 ≤ ℓ ≤ M_k, j_ℓ = k−L} ‖[W^{[L]}_{ℓ−1,q}, G_ℓ]‖`
(right-hand side of Eq. (67); Eq. (56) for `q = 1`). The sum runs over the 0-based index
`i = ℓ − 1` of the gates of `S_k`. -/
noncomputable def betaC (gs : GateList) (k q L : ℕ) (τ : ℝ) : ℝ :=
  ∑ i : Fin (gatesUpTo gs k).length,
    if ((gatesUpTo gs k).get i).1 = k - L then
      ‖comm (Wsl n h gs k q L τ i) (gate (term n h) τ ((gatesUpTo gs k).get i))‖
    else 0

end OrderTrotter


