-- Prove2me | Definitions.hex_18.hex_a6.Def_RPLib_FX_EtH2C_007
-- name    : RPLib_FX_EtH2C_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:01:09.820412+00:00
-- url     : https://prove2.me/theorems/18a6e52b-3f77-5246-bed4-cbf5d0ef5c12
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 007
-- statement:
--   File 007 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_LinC`: S4-EtPBC-C3, part 3b: `H^2(P^1, Λ) ≃ₗ[Λ] Ext^1(j_!Λ_{U ∩ V}, Λ)` (Nonempty)
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_8e.hex_67.Def_RPLib_FX_EtH2W_014
import Definitions.hex_95.hex_da.Def_RPLib_FX_EtH2C_001
import Definitions.hex_db.hex_1a.Def_RPLib_FX_EtH2C_002

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 007

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C3_LinC`: S4-EtPBC-C3, part 3b: `H^2(P^1, Λ) ≃ₗ[Λ] Ext^1(j_!Λ_{U ∩ V}, Λ)` (Nonempty)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C3_LinC =====
section

/-!
# S4-EtPBC-C3, part 3b: `H^2(P^1, Λ) ≃ₗ[Λ] Ext^1(j_!Λ_{U ∩ V}, Λ)` (Nonempty)

`P1.h2EquivGm` made `Λ`-linear, first half: the Mayer-Vietoris boundary is `Ext.precompOfLinear`.
One `Nonempty` theorem per file: the kernel check of these linear chains is the cost
(`scratch/kb/kernel_tax_linear_chain_c3.md`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ]

/-- **`H^2(P^1, Λ) ≃ₗ[Λ] Ext^1(j_!Λ_{U ∩ V}, Λ)`** when `H^1(A^1, Λ) = H^2(A^1, Λ) = 0` (the Mayer-Vietoris
boundary `Ext.precompOfLinear`, bijective). -/
theorem P1.nonempty_h2EquivExtL (h1 : Subsingleton (H Λ (unitSh Λ (A1 K)) 1))
    (h2 : Subsingleton (H Λ (unitSh Λ (A1 K)) 2)) :
    Nonempty (H Λ (unitSh Λ (P1 K)) 2 ≃ₗ[Λ] Abelian.Ext.{u}
      (openCut Λ ((chartA1 K).opensRange ⊓ (chartA1' K).opensRange) (unitSh Λ (P1 K))) (unitSh Λ (P1 K)) 1) :=
  haveI := h1
  haveI := h2
  ⟨(LinearEquiv.ofBijective ((mvS_shortExact (F := unitSh Λ (P1 K)) (P1.cover K)).extClass.precompOfLinear Λ
    (unitSh Λ (P1 K)) (show 1 + 1 = 2 from rfl))
    (precomp_extClass_bijective (mvS_shortExact (F := unitSh Λ (P1 K)) (P1.cover K))
    (unitSh Λ (P1 K)) (show 1 + 1 = 2 from rfl)
    (subsingleton_ext_biprod (cutH (chartA1 K) 1).toEquiv.subsingleton
      (cutH (chartA1' K) 1).toEquiv.subsingleton)
    (subsingleton_ext_biprod (cutH (chartA1 K) 2).toEquiv.subsingleton
      (cutH (chartA1' K) 2).toEquiv.subsingleton))).symm⟩

end RamanujanPetersson.EtPBC.C3

end

end


