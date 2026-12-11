-- Prove2me | Definitions.hex_41.hex_88.Def_RPLib_FX_FourB_010
-- name    : RPLib_FX_FourB_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T21:57:08.379815+00:00
-- url     : https://prove2.me/theorems/418810dd-af98-5c47-97e2-1c2781b6c451
-- title:
--   Fourier inversion on the affine line, library file 010
-- statement:
--   File 010 of the library for Fourier inversion (involutivity of the naive Fourier transform) on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierB_XY`: S4-FourierB, part 7b: Routes X and Y compute the same total integral (Laumon 1.2.2.1)
--
--   **Formalization note.** One file of a library formalizing Fourier inversion for the naive Fourier transform of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$ algebraic over $\mathbb F_q$: for a sheaf $G$ on $\mathbb A^1_K$, $\mathrm{NFT}_q(G) = R^q \mathrm{pr}_{2!}(\mathrm{pr}_1^* G \otimes \mathcal L_\psi(xy))$ (`NFT`) and $\overline{\mathrm{NFT}}_q$ (`NFTbar`, kernel $\mathcal L_\psi(-xy)$); the result is $\overline{\mathrm{NFT}}_1(\mathrm{NFT}_1(G)) \cong G$ (`nftInvIsoGeom`, Laumon 1.2.2.1) when $G$ is lisse with free stalks and all breaks at $\infty$ greater than $1$, proved by computing the total integral over $\mathbb A^1 \times \mathbb A^1 \times \mathbb A^1$ in both orders: the orthogonality isomorphism $R^2 \mathrm{pr}_! \mathcal L_\psi(t(x - y)) \cong \Delta_* \Lambda$ (`p8IsoOne`) on one side, base change and the projection formula on the other. It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987); N. M. Katz, Travaux de Laumon, Sém. Bourbaki 691 (1988); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_ea.hex_fd.Def_RPLib_FX_FourB_006
import Definitions.hex_fa.hex_3f.Def_RPLib_FX_FourB_008

/-!
# Fourier inversion on the affine line, library file 010

Declarations of the formalization of the involutivity of the naive Fourier transform
NFT_q(G) = R^q pr_2! (pr_1^* G tensor L_psi(x y)) on the affine line over the algebraic closure of a
finite field: NFTbar_1(NFT_1(G)) is isomorphic to G for lisse G with free stalks whose breaks at infinity
are all > 1 (nftInvIsoGeom, Laumon 1.2.2.1), with the orthogonality isomorphism R^2 pr_! L_psi(t h) =
i_* Lambda behind it (P8) and the two orders of the total integral over A^1 x A^1 x A^1,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Artin-Schreier sheaf and auxiliary sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtLpsi_*, RPLib_FX_EtFinite_*, RPLib_FX_EtOrth_*,
RPLib_FX_Lisse2D_* and RPLib_FX_AuxSheaf_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_FourierB_XY`: S4-FourierB, part 7b: Routes X and Y compute the same total integral (Laumon 1.2.2.1)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierB_XY =====
section

/-!
# S4-FourierB, part 7b: Routes X and Y compute the same total integral (Laumon 1.2.2.1)

* `swapRel` : the swap of `W3 = B ×_{A^1} B` does not change `R^n(W3 ⟶ A^1)_!` (`cptTr` of `prodSwap`);
* **`xyTotIso`**: `R^n(W3 ⟶ A^1)_!(FXa G) ≅ R^n(W3 ⟶ A^1)_!(FY G)` (with `xyCoordIso`).
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Polynomial MonoidalCategory

noncomputable section

namespace RamanujanPetersson.FourierB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C1 RamanujanPetersson.FourierA
  RamanujanPetersson.EtLeray

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

/-- **Routes X and Y agree**: `R^n(W3 ⟶ A^1)_!(FXa G) ≅ R^n(W3 ⟶ A^1)_!(FY G)`. -/
def xyTotIso (G : EtSh Λ (A1 K)) (n : ℕ) :
    (((cE K).prod (cE K)).Rshriek Λ n).obj (FXa Fq K Λ ψ G) ≅
      (((cE K).prod (cE K)).Rshriek Λ n).obj (FY Fq K Λ ψ G) :=
  (((cE K).prod (cE K)).Rshriek Λ n).mapIso (xyCoordIso Fq K Λ ψ G) ≪≫ (swapRel Fq K Λ ψ G n).symm

end RamanujanPetersson.FourierB

end

end


