-- Prove2me | Definitions.hex_68.hex_da.Def_PhotonicLXEB_Dmn
-- name    : PhotonicLXEB_Dmn
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:06.272089+00:00
-- url     : https://prove2.me/theorems/68da78a1-66f3-58f3-9fe0-4930c20cbae3
-- title:
--   The average outcome projector $\mathbb D_{m,n}$ (Eq. (32))
-- statement:
--   $\mathbb D_{m,n}=\mathbb E_{\mathbf n\sim\mathcal U_{m,n}}|\mathbf n\rangle\langle\mathbf n|^{\otimes2}=|\mathcal S_{m,n}|^{-1}\sum_{\mathbf n\in\mathcal S_{m,n}}|\mathbf n\rangle\langle\mathbf n|\otimes|\mathbf n\rangle\langle\mathbf n|$, an operator on $(\mathbb C^m)^{\otimes2n}$ supported on $\mathrm{Sym}^n(\mathbb C^m)^{\otimes2}$.
-- source:
--   arXiv:2604.15258v2, Eq. (32), p. 11

import Mathlib
import Definitions.hex_ce.hex_0c.Def_PhotonicLXEB_bswap

namespace PhotonicLXEB

/-!
# The average outcome projector `D_{m,n}` (Eq. (32))

Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Eq. (32), p. 11:
`D_{m,n} = E_{n∼U_{m,n}}[|n⟩⟨n|^{⊗2}] = |S_{m,n}|⁻¹ Σ_{n∈S_{m,n}} |n⟩⟨n| ⊗ |n⟩⟨n|`,
an operator on `Sym^n(ℂ^m)^{⊗2} ⊂ (ℂ^m)^{⊗2n}`.
-/

/-- `D_{m,n} = |S_{m,n}|⁻¹ Σ_{n∈S_{m,n}} |n⟩⟨n|^{⊗2}` (Eq. (32)). -/
noncomputable def Dmn (m n : ℕ) : Op m (2 * n) :=
  ((occPatterns m n).card : ℂ)⁻¹ •
    ∑ v ∈ occPatterns m n, otimes (fockProj (n := n) v) (fockProj (n := n) v)

end PhotonicLXEB


