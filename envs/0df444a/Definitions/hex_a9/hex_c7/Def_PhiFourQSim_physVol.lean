-- Prove2me | Definitions.hex_a9.hex_c7.Def_PhiFourQSim_physVol
-- name    : PhiFourQSim_physVol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:21.236801+00:00
-- url     : https://prove2.me/theorems/a9c7f80f-bc65-597c-99db-61ca751dbc34
-- title:
--   Physical volume $\mathcal V = V a^d$ of the lattice
-- statement:
--   For a finite lattice $\Omega$ with lattice spacing $a$ in $d$ spatial dimensions, the **physical volume** is $\mathcal V = |\Omega|\,a^d$, the number of lattice sites times the volume $a^d$ of one lattice cell.
--
--   **Formalization Note** The lattice is any finite type $\Omega$; for the periodic lattice $a\mathbb Z^d_{\hat L}$ of p. 5 the number of sites is $V=\hat L^d$.
-- source:
--   arXiv:1111.3633v2, p. 11 and Proposition 4, p. 26

import Mathlib

set_option autoImplicit false

namespace PhiFourQSim

/-- **Physical volume of the lattice** `𝒱 = V a^d`, where `V` is the number of lattice sites,
`a` the lattice spacing and `d` the number of spatial dimensions
(Jordan, Lee, Preskill, *Quantum Algorithms for Quantum Field Theories*, arXiv:1111.3633v2,
p. 11 (`V = 𝒱/a^d`) and Proposition 4, p. 26 ("where V is the physical volume")).

**Formalization Note** The lattice is any finite type `Ω` of sites; `Fintype.card Ω` is the
number of sites (`V = L̂^d` for the periodic lattice `aℤ^d_L̂` of p. 5). -/
noncomputable def physVol (Ω : Type*) [Fintype Ω] (a : ℝ) (d : ℕ) : ℝ :=
  (Fintype.card Ω : ℝ) * a ^ d

end PhiFourQSim


