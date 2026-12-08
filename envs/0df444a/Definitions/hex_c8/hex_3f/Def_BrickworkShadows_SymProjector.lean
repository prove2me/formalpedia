-- Prove2me | Definitions.hex_c8.hex_3f.Def_BrickworkShadows_SymProjector
-- name    : BrickworkShadows_SymProjector
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:06.37726+00:00
-- url     : https://prove2.me/theorems/c83fe288-1d0f-597a-b00f-98f698501b27
-- title:
--   Flip $F$, permutation operators, the symmetric projector $P_{\mathrm{sym}3}$ on $(\mathbb C^d)^{\otimes3}$ and the partial trace $\mathrm{Tr}_3$
-- statement:
--   $F$ is the flip on $\mathbb C^d\otimes\mathbb C^d$, $F|x,y\rangle=|y,x\rangle$. For $\pi\in S_3$, $P_\pi$ permutes the three tensor factors of $(\mathbb C^d)^{\otimes3}$; $P_{\mathrm{sym}3}=\frac16\sum_{\pi\in S_3}P_\pi$ is the projector onto the symmetric subspace; $\mathrm{Tr}_3$ is the partial trace over the third factor.
-- source:
--   arXiv:2211.09835v2, App. A, p. 16; App. C, Lemma 7, p. 21, Lemma 8, p. 22

import Mathlib

/-!
# Swap, permutation operators, the symmetric projector on three copies and the partial trace

Arienzo, Heinrich, Roth, Kliesch, arXiv:2211.09835v2, App. A, Lemma 6 (`F`), p. 16; App. C,
Lemma 7, Eq. (60), p. 21, and Lemma 8, Eq. (66), p. 22.

* `swapOp ι` is the flip `F` on `ℂ^ι ⊗ ℂ^ι`: `F|x, y⟩ = |y, x⟩`.
* `permOp d π` permutes the three tensor factors of `(ℂ^d)^{⊗3}` (basis labels `Fin 3 → Fin d`):
  `⟨a|P_π|b⟩ = [a = b ∘ π]`.
* `symProj3 d = (1/6) Σ_{π ∈ S₃} P_π`, the projector onto the symmetric subspace of `(ℂ^d)^{⊗3}`.
* `ptrace3 d X` is the partial trace over the third factor, an operator on `ℂ^d ⊗ ℂ^d`.
-/

namespace BrickworkShadows

/-- The flip `F` on `ℂ^ι ⊗ ℂ^ι`, `F|x, y⟩ = |y, x⟩`. -/
def swapOp (ι : Type) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

/-- The operator `P_π` permuting the three tensor factors of `(ℂ^d)^{⊗3}`. -/
def permOp (d : ℕ) (π : Equiv.Perm (Fin 3)) : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ :=
  fun a b => if a = b ∘ π then 1 else 0

/-- The projector onto the symmetric subspace of `(ℂ^d)^{⊗3}`, `P_sym3 = (1/6) Σ_{π ∈ S₃} P_π`. -/
noncomputable def symProj3 (d : ℕ) : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ :=
  (1 / 6 : ℂ) • ∑ π : Equiv.Perm (Fin 3), permOp d π

/-- The partial trace `Tr₃` over the third tensor factor of `(ℂ^d)^{⊗3}`. -/
def ptrace3 (d : ℕ) (X : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun x y => ∑ z : Fin d, X ![x.1, x.2, z] ![y.1, y.2, z]

end BrickworkShadows


