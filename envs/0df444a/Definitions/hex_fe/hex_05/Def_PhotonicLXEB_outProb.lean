-- Prove2me | Definitions.hex_fe.hex_05.Def_PhotonicLXEB_outProb
-- name    : PhotonicLXEB_outProb
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:59.074993+00:00
-- url     : https://prove2.me/theorems/fe05eb3d-c584-5a96-8b54-dc46fe5a4fec
-- title:
--   Interferometer action $U^{\otimes n}$, output probability $p_{\rho,U}(\mathbf n)$ and the collision-free input $|\mathbf n_0\rangle$
-- statement:
--   - $(U^{\otimes n})_{i,j}=\prod_aU_{i_aj_a}$; its restriction to $\mathrm{Sym}^n(\mathbb C^m)$ is $\varphi_n(U)$ (Eq. (4)).
--   - $p_{\rho,U}(\mathbf n)=\operatorname{Tr}[\varphi_n(U)\rho\varphi_n(U)^\dagger|\mathbf n\rangle\langle\mathbf n|]$ (Eq. (6)), computed on $(\mathbb C^m)^{\otimes n}$ (which agrees for $\rho$ supported on $\mathrm{Sym}^n$, preserved by $U^{\otimes n}$); `outProb` is the real part of this trace (real for states).
--   - $\mathbf n_0=(1,\dots,1,0,\dots,0)$ with $n$ ones and $m-n$ zeros and $|\mathbf n_0\rangle\langle\mathbf n_0|$ (Eq. (8)); every statement about it assumes $n\le m$.
--   - `padOcc m v` $=(v_1,\dots,v_d,0,\dots,0)$, an occupation tuple of $d\le m$ modes padded with empty modes (Sec. VI B–C).
-- source:
--   arXiv:2604.15258v2, Sec. II, Eqs. (4), (6), (8), p. 5

import Mathlib
import Definitions.hex_20.hex_4d.Def_PhotonicLXEB_fockVec

namespace PhotonicLXEB

/-!
# Interferometer action, output probability and the collision-free input

Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Sec. II, Eqs. (4), (6), (8), p. 5.

* `tensorPow U n` is `U^{⊗n}` on `(ℂ^m)^{⊗n}`: `(U^{⊗n})_{i,j} = ∏_a U_{i_a j_a}`. Its restriction
  to `Sym^n(ℂ^m)` is the interferometer action `φ_n(U)` of Eq. (4).
* `outProb ρ U n = p_{ρ,U}(n) = Tr[φ_n(U) ρ φ_n(U)† |n⟩⟨n|]` (Eq. (6)). For `ρ` supported on
  `Sym^n(ℂ^m)` (which `U^{⊗n}` preserves) the trace over `(ℂ^m)^{⊗n}` equals the trace over
  `Sym^n(ℂ^m)`. The Born-rule trace is real for a density operator; `outProb` is its real part.
* `n0occ m n = (1, …, 1, 0, …, 0)` (`n` ones, `m − n` zeros) and `n0proj m n = |n₀⟩⟨n₀|` is the
  collision-free Fock input of Boson Sampling (Eq. (8)); it is an `n`-photon state exactly when
  `n ≤ m`, which every statement about it assumes.
* `padOcc m v` embeds an occupation tuple `v` of `d` modes into `m ≥ d` modes, putting `0` photons
  in modes `d + 1, …, m` (the vacuum modes of Scattershot and Gaussian Boson Sampling, Sec. VI B–C,
  pp. 13–14).
-/

open Matrix

/-- `U^{⊗n}` on `(ℂ^m)^{⊗n}`: `(U^{⊗n})_{i,j} = ∏_a U_{i_a, j_a}` (Eq. (4) before restriction). -/
def tensorPow {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) : Op m n :=
  Matrix.of fun i j => ∏ a, U (i a) (j a)

/-- The output probability `p_{ρ,U}(n) = Tr[φ_n(U) ρ φ_n(U)† |n⟩⟨n|]` (Eq. (6)). -/
noncomputable def outProb {m n : ℕ} (ρ : Op m n) (U : Matrix (Fin m) (Fin m) ℂ)
    (v : Fin m → ℕ) : ℝ :=
  (Matrix.trace (tensorPow U n * ρ * (tensorPow U n)ᴴ * fockProj v)).re

/-- The occupation tuple `n₀ = (1, …, 1, 0, …, 0)` with `n` ones and `m − n` zeros (Eq. (8)). -/
def n0occ (m n : ℕ) : Fin m → ℕ := fun i => if (i : ℕ) < n then 1 else 0

/-- The collision-free Fock input `|n₀⟩⟨n₀|` on `(ℂ^m)^{⊗n}` (Eq. (8)). -/
noncomputable def n0proj (m n : ℕ) : Op m n := fockProj (n0occ m n)

/-- The occupation tuple `(v_1, …, v_d, 0, …, 0)` on `m` modes (`d ≤ m`; modes `d + 1, …, m` are
empty). -/
def padOcc (m : ℕ) {d : ℕ} (v : Fin d → ℕ) : Fin m → ℕ :=
  fun i => if h : (i : ℕ) < d then v ⟨i, h⟩ else 0

end PhotonicLXEB


