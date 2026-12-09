-- Prove2me | Definitions.hex_d4.hex_9b.Def_RPLib_FX_EtArithC1_022
-- name    : RPLib_FX_EtArithC1_022
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:13:45.23387+00:00
-- url     : https://prove2.me/theorems/d49b83c9-1097-5a02-a111-b0a65cb38594
-- title:
--   Degree-0 compactly supported cohomology of lisse sheaves on punctured lines, library file 022
-- statement:
--   File 022 of the library for degree-0 compactly supported cohomology of lisse sheaves on punctured lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_RelSq2`: S4-EtCompact, O9c assembly A6c (Sq2): `Φ ∘ bdδ = -v • bdryToH1c ∘ α₁`
--
--   **Formalization note.** One file of a library formalizing compactly supported étale cohomology of sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) on open subschemes $U$ of the projective line $\mathbb P^1_k$ over an algebraically closed field: the compactification `P1.cptOf j` ($U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$), $H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G)$, the comparison of $H^0_c$ with $H^0(\mathbb P^1_k, j_* G)$ and the boundary map to the points of $\mathbb P^1_k \setminus U$, and the description of $H^0$ of a lisse sheaf through the étale fundamental group, leading to `hc_zero_A1` ($H^0_c(\mathbb A^1_k, G) = 0$) and `hc_zero_U` ($H^0_c(U, G) = 0$ for $U = \mathbb A^1_K \setminus Z(g)$) for lisse $G$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_e2.hex_2a.Def_RPLib_FX_EtArithC1_021

/-!
# Degree-0 compactly supported cohomology of lisse sheaves on the affine line and on punctured lines, library file 022

Declarations of the formalization of H^0_c(U, G) = 0 for lisse étale sheaves G of Λ-modules on U = A^1
and on U = A^1 minus the zeros of a polynomial over an algebraically closed field, computed with the
compactification U ⊆ P^1 → Spec k: comparison of H^0_c with H^0(P^1, j_* G), the boundary map to the points
at infinity and the fundamental-group description of H^0 of a lisse sheaf (hc_zero_A1, hc_zero_U), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_RelSq2`: S4-EtCompact, O9c assembly A6c (Sq2): `Φ ∘ bdδ = -v • bdryToH1c ∘ α₁`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_RelSq2 =====
section

/-!
# S4-EtCompact, O9c assembly A6c (Sq2): `Φ ∘ bdδ = -v • bdryToH1c ∘ α₁`

* `alpha1_apply`; **`sq2`** (`alpha1` in RelA1d).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

theorem alpha1_apply (z : H Λ (bdQ j G) 0) (b : Bd j) :
    (alpha1 j K hG z : Bd j → stalk Λ G (genPt A)) b =
      (spHom' j b.1 (bd_closed j b) G).hom ((bdStkIso j G b.1 b.2).hom.hom (h0Eval Λ (bdQ j G) b.1 z)) := rfl

end RamanujanPetersson.EtCompact.RelDat

end

end


