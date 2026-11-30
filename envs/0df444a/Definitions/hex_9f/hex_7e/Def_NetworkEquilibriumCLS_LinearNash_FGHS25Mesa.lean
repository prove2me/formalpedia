-- Prove2me | Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa
-- name    : NetworkEquilibriumCLS_LinearNash_FGHS25Mesa
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:15:52.416387+00:00
-- url     : https://prove2.me/theorems/9f7e2692-d161-5f32-a894-40384d70b1c8
-- title:
--   Mesa functions and the mesa construction (FGHS25 §4.1)
-- statement:
--   The **mesa functions** of Fearnley, Goldberg, Hollender and Savani (FGHS25, Section 4.1).
--
--   Fix a side length $\ell>0$ and a boundary slope $\Gamma>0$. A mesa is determined by a center $p\in\mathbb R^2$, a gradient $g\in\mathbb R^2$ and a vector of values $A=(a_c,a_r,a_t,a_l,a_b)\in\mathbb R^5$ (Remark 1). It is the minimum of five affine functions:
--   $$P_c(x)=(x_1-p_1)g_1+(x_2-p_2)g_2+a_c,$$
--   $$P_r(x)=(x_1-p_1)(-\Gamma+g_1)+(x_2-p_2)g_2+a_r+\Gamma\ell/2,$$
--   $$P_t(x)=(x_1-p_1)g_1+(x_2-p_2)(-\Gamma+g_2)+a_t+\Gamma\ell/2,$$
--   $$P_l(x)=(x_1-p_1)(\Gamma+g_1)+(x_2-p_2)g_2+a_l+\Gamma\ell/2,$$
--   $$P_b(x)=(x_1-p_1)g_1+(x_2-p_2)(\Gamma+g_2)+a_b+\Gamma\ell/2,$$
--   $$M(x;p,A,g)=\min\{P_c,P_r,P_t,P_l,P_b\}(x).$$
--   When all five values equal $a$ this is $M(x;p,a,g)$ of §4.1: a plateau with gradient $g$ around $p$, surrounded by steep walls of slope $\Gamma$.
--
--   For $\ell=1/N$ the grid is $G=\{0,\ell,2\ell,\dots,1\}^2$. Given values $A^p$ and gradients $g^p$ for every $p\in G$, the mesa construction is
--   $$f(x)=\max_{p\in G}M(x;p,A^p,g^p).$$
--   These are the building blocks of the CLS-hardness proof for 2D-linear-KKT (Lemmas 4.2–4.5).
--
--   **Formalization Note** Coordinates are 0-based: the paper's $x_1,x_2$ are `x 0`, `x 1`. The value vector is `Fin 5 → ℝ` in the order $(c,r,t,l,b)$. Grid points are indexed by $(i,j)\in\{0,\dots,N\}^2$ with `gridPt N (i,j) = (i/N, j/N)`, and the data $A^p,g^p$ are functions of this index. `dInf` is the $\ell_\infty$ distance on $\mathbb R^2$, and `mesaMax` is $f$.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Section 4.1 (The Mesa Functions, Remark 1) and the function f of Lemma 4.4, pp. 24-26

import Mathlib

noncomputable section

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

def dInf (x y : Fin 2 → ℝ) : ℝ := max |x 0 - y 0| |x 1 - y 1|

def mPc (p : Fin 2 → ℝ) (a : ℝ) (g x : Fin 2 → ℝ) : ℝ :=
  (x 0 - p 0) * g 0 + (x 1 - p 1) * g 1 + a

def mPr (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (a : ℝ) (g x : Fin 2 → ℝ) : ℝ :=
  (x 0 - p 0) * (-Γ + g 0) + (x 1 - p 1) * g 1 + a + Γ * ℓ / 2

def mPt (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (a : ℝ) (g x : Fin 2 → ℝ) : ℝ :=
  (x 0 - p 0) * g 0 + (x 1 - p 1) * (-Γ + g 1) + a + Γ * ℓ / 2

def mPl (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (a : ℝ) (g x : Fin 2 → ℝ) : ℝ :=
  (x 0 - p 0) * (Γ + g 0) + (x 1 - p 1) * g 1 + a + Γ * ℓ / 2

def mPb (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (a : ℝ) (g x : Fin 2 → ℝ) : ℝ :=
  (x 0 - p 0) * g 0 + (x 1 - p 1) * (Γ + g 1) + a + Γ * ℓ / 2

def mesa (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (A : Fin 5 → ℝ) (g x : Fin 2 → ℝ) : ℝ :=
  min (mPc p (A 0) g x) (min (mPr ℓ Γ p (A 1) g x) (min (mPt ℓ Γ p (A 2) g x)
    (min (mPl ℓ Γ p (A 3) g x) (mPb ℓ Γ p (A 4) g x))))

def gridPt (N : ℕ) (q : Fin (N + 1) × Fin (N + 1)) : Fin 2 → ℝ :=
  ![(q.1 : ℝ) / N, (q.2 : ℝ) / N]

def mesaMax (N : ℕ) (Γ : ℝ) (A : Fin (N + 1) × Fin (N + 1) → Fin 5 → ℝ)
    (g : Fin (N + 1) × Fin (N + 1) → Fin 2 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun q => mesa (1 / (N : ℝ)) Γ (gridPt N q) (A q) (g q) x)

end NetworkEquilibriumCLS.LinearNash.FGHS25


