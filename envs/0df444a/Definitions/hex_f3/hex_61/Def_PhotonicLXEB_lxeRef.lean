-- Prove2me | Definitions.hex_f3.hex_61.Def_PhotonicLXEB_lxeRef
-- name    : PhotonicLXEB_lxeRef
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:01.193725+00:00
-- url     : https://prove2.me/theorems/f36190cb-c368-514f-95fe-f54cb16e9fac
-- title:
--   LXEB reference value $\mathrm{LXE}^{(n)}_{\mathrm{ref}}(\rho)$ and the joint probability over $U\sim\mathrm{Haar}(m)$, $\mathbf n\sim\mathcal U_{m,n}$
-- statement:
--   - $\mathrm{LXE}^{(n)}_{\mathrm{ref}}(\rho)=\mathbb E_{U\sim\mathrm{Haar}(m)}\sum_{\mathbf n\in\mathcal S_{m,n}}p_{\rho,U}(\mathbf n)^2=\sum_{\mathbf n}\int p_{\rho,U}(\mathbf n)^2\,d\mathrm{Haar}(U)$ (Eq. (13)), with the published normalized Haar measure on $U(m)$.
--   - $\Pr_{U\sim\mathrm{Haar}(m),\mathbf n\sim\mathcal U_{m,n}}[A]=|\mathcal S_{m,n}|^{-1}\sum_{\mathbf n\in\mathcal S_{m,n}}\mathrm{Haar}\{U:(U,\mathbf n)\in A\}$ for independent Haar $U$ and uniform $\mathbf n$ (Eqs. (11), (70)).
--
--   **Formalization Note** $U\mapsto p_{\rho,U}(\mathbf n)$ is a polynomial in the entries of $U$, so every integrand is continuous and bounded on the compact group and the Bochner integral is the genuine expectation.
-- source:
--   arXiv:2604.15258v2, Eqs. (10), (11), (13), p. 6; Eq. (70), p. 18

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_fe.hex_05.Def_PhotonicLXEB_outProb

namespace PhotonicLXEB

/-!
# LXEB reference value and the joint probability over `U ∼ Haar(m)`, `n ∼ U_{m,n}`

Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Eqs. (10)–(11), (13), p. 6;
Eqs. (69)–(70), p. 18.

* `Haar(m)` is the published normalized Haar measure `QAdvFew.PoQOracle.Supplement.haarU (Fin m)`
  on `Matrix.unitaryGroup (Fin m) ℂ` (Borel σ-algebra, total mass `1`), so
  `E_{U∼Haar(m)} f(U) = ∫ f dHaar` (Eq. (10)).
* `lxeRef ρ = LXE^{(n)}_ref(ρ) = E_{U∼Haar(m)} Σ_{n∈S_{m,n}} p_{ρ,U}(n)²` (Eq. (13)), written as the
  finite sum of the Haar integrals (`p_{ρ,U}(n)` is continuous in `U`, so every integrand is
  bounded and integrable on the compact group).
* `prJoint m n A` is `Pr_{U∼Haar(m), n∼U_{m,n}}[(U, n) ∈ A]` for `U` Haar-distributed and `n`
  uniform on `S_{m,n}`, independent (Eqs. (11), (70)):
  `|S_{m,n}|⁻¹ Σ_{n∈S_{m,n}} Haar{U : (U, n) ∈ A}`.
-/

open MeasureTheory

/-- `LXE^{(n)}_ref(ρ) = E_{U∼Haar(m)} Σ_{n∈S_{m,n}} p_{ρ,U}(n)²` (Eq. (13)). -/
noncomputable def lxeRef {m n : ℕ} (ρ : Op m n) : ℝ :=
  ∑ v ∈ occPatterns m n,
    ∫ U, (outProb ρ (U : Matrix (Fin m) (Fin m) ℂ) v) ^ 2 ∂QAdvFew.PoQOracle.Supplement.haarU (Fin m)

/-- `Pr_{U∼Haar(m), n∼U_{m,n}}[A]` for independent Haar `U` and uniform `n ∈ S_{m,n}` (Eq. (70)). -/
noncomputable def prJoint (m n : ℕ) (A : Set (Matrix.unitaryGroup (Fin m) ℂ × (Fin m → ℕ))) : ℝ :=
  ((occPatterns m n).card : ℝ)⁻¹ *
    ∑ v ∈ occPatterns m n,
      (QAdvFew.PoQOracle.Supplement.haarU (Fin m)).real {U | (U, v) ∈ A}

end PhotonicLXEB


