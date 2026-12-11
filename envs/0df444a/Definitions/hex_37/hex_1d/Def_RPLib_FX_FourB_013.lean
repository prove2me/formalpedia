-- Prove2me | Definitions.hex_37.hex_1d.Def_RPLib_FX_FourB_013
-- name    : RPLib_FX_FourB_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T22:04:39.896557+00:00
-- url     : https://prove2.me/theorems/371d1be9-718c-5cc1-a2e4-eba12358e34a
-- title:
--   Fourier inversion on the affine line, library file 013
-- statement:
--   File 013 of the library for Fourier inversion (involutivity of the naive Fourier transform) on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierB_YTot`: S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
--   * `S4.Def_RP_FourierB_XTot`: S4-FourierB, part 6: Route X of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
--   * `S4.Def_RP_FourierB_Inv`: S4-FourierB, part 8: Fourier involutivity (Laumon 1.2.2.1; K11 part 2)
--
--   **Formalization note.** One file of a library formalizing Fourier inversion for the naive Fourier transform of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$ algebraic over $\mathbb F_q$: for a sheaf $G$ on $\mathbb A^1_K$, $\mathrm{NFT}_q(G) = R^q \mathrm{pr}_{2!}(\mathrm{pr}_1^* G \otimes \mathcal L_\psi(xy))$ (`NFT`) and $\overline{\mathrm{NFT}}_q$ (`NFTbar`, kernel $\mathcal L_\psi(-xy)$); the result is $\overline{\mathrm{NFT}}_1(\mathrm{NFT}_1(G)) \cong G$ (`nftInvIsoGeom`, Laumon 1.2.2.1) when $G$ is lisse with free stalks and all breaks at $\infty$ greater than $1$, proved by computing the total integral over $\mathbb A^1 \times \mathbb A^1 \times \mathbb A^1$ in both orders: the orthogonality isomorphism $R^2 \mathrm{pr}_! \mathcal L_\psi(t(x - y)) \cong \Delta_* \Lambda$ (`p8IsoOne`) on one side, base change and the projection formula on the other. It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987); N. M. Katz, Travaux de Laumon, Sém. Bourbaki 691 (1988); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_41.hex_88.Def_RPLib_FX_FourB_010
import Definitions.hex_80.hex_27.Def_RPLib_FX_FourB_011
import Definitions.hex_9b.hex_a4.Def_RPLib_FX_FourB_012

/-!
# Fourier inversion on the affine line, library file 013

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

* `S4.Def_RP_FourierB_YTot`: S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
* `S4.Def_RP_FourierB_XTot`: S4-FourierB, part 6: Route X of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
* `S4.Def_RP_FourierB_Inv`: S4-FourierB, part 8: Fourier involutivity (Laumon 1.2.2.1; K11 part 2)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierB_YTot =====
section

/-!
# S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)

`E := (A^1 ×_K A^1 ⟶ A^1)` (first factor integrated, the compactification of `NFT`), `W3 := B ×_{A^1} B`
(`B = A^1 ×_K A^1`) with `E.prod E : W3 ⟶ A^1`. With `FY G` the pull-back of `yInSh G` along the canonical
iso `W3 ≅ A^1 × B` (`bcbcIso`):
* `yInRel` : the inner `R^q` of the relative Leray along `E.baseChange pr_s` is `R^q pr_!(yInSh G)`;
* **`yTotIso`**: `R^(m+2)(W3 ⟶ A^1)_!(FY G) ≅ R^m E_!(Δ_* G)`;
* **`yTotTwo`**: `R^2(W3 ⟶ A^1)_!(FY G) ≅ G`;
* **`yTot_isZero`**: `R^n(W3 ⟶ A^1)_!(FY G) = 0` for `n ≠ 2`.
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
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- **Route Y, degree 2**: `R^2(W3 ⟶ A^1)_!(FY G) ≅ G`. -/
def yTotTwo (hψ : ∃ a, IsUnit (ψ a - 1)) (G : EtSh Λ (A1 K)) (hGf : FreeClosedStalks Λ G) :
    (((cE K).prod (cE K)).Rshriek Λ 2).obj (FY Fq K Λ ψ G) ≅ G :=
  yTotIso Fq K Λ ψ p l hl m hΛ hψ G hGf 0 ≪≫
    rshriekSectIsoZero (cE K) ((cE K).i ≫ (cE K).fbar ≫ A1.toSpecK K) (diagA K) (diagA_snd K) G

end RamanujanPetersson.FourierB

end

end

-- ===== S4.Def_RP_FourierB_XTot =====
section

/-!
# S4-FourierB, part 6: Route X of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)

`W3 := B ×_{A^1} B` (`B = A^1 ×_K A^1`), `E.prod E : W3 ⟶ A^1` as in part 4. With `FXa G` the pull-back of
`xInSh G` along the canonical iso `W3 ≅ A^1 × B` (`bcbcIso`, `B` over `K` through its first factor):
* `xInRel` : the inner `R^q` of the relative Leray is `R^q pr_!(xInSh G)`;
* **`xTotIso`**: `R^(n+1)(W3 ⟶ A^1)_!(FXa G) ≅ NFTbar_n (NFT_1 G)`;
* `xTot_isZero_zero` : `R^0(W3 ⟶ A^1)_!(FXa G) = 0`.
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
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- **Route X**: `R^(n+1)(W3 ⟶ A^1)_!(FXa G) ≅ NFTbar_n (NFT_1 G)`. -/
def xTotIso (G : EtSh Λ (A1 K)) (hG : IsLisse Λ G) (hGb : EtH2W.UpperNoFix K G 1) (n : ℕ) :
    (((cE K).prod (cE K)).Rshriek Λ (n + 1)).obj (FXa Fq K Λ ψ G) ≅
      NFTbar Fq K Λ ψ n (NFT Fq K Λ ψ 1 G) :=
  relLerayIso (cE K) (cE K) ((cE K).i ≫ (cE K).fbar ≫ A1.toSpecK K)
      (fun x hx _ => kunGood Λ K p l hl m hΛ (A1.toSpecK K) (cE K) (isTower_bcA1 K (A1.toSpecK K)) (cE K)
        (isTower_bcA1 K (A1.toSpecK K)) x hx) (FXa Fq K Λ ψ G) 1
      (fun q hq => xRel_isZero Fq K Λ ψ p l hl m hΛ G hG hGb q hq) n ≪≫
    ((cE K).Rshriek Λ n).mapIso (xInRel Fq K Λ ψ G 1 ≪≫ xInIsoOne Fq K Λ ψ p l hl m hΛ G)

end RamanujanPetersson.FourierB

end

end

-- ===== S4.Def_RP_FourierB_Inv =====
section

/-!
# S4-FourierB, part 8: Fourier involutivity (Laumon 1.2.2.1; K11 part 2)

For `G` lisse on `A^1_K` with free closed stalks and `H^2_c(A^1, G ⊗ L_ψ(c·x)) = 0` for all `c` (`UpperNoFix`):
* Routes X (`xTotIso`) and Y (`yTotTwo`, `yTot_isZero`) joined by `xyTotIso`:
* **`nftInvIsoGeom`**: `NFTbar_1 (NFT_1 G) ≅ G` ("`NFT_ψ̄(1) ∘ NFT_ψ = id`");
* **`nftInv_isZero`**: `NFTbar_q (NFT_1 G) = 0` for `q ≠ 1`;
* **`hc_nft_tens_Lpsibar_subsingleton`** (K11 step 3): `H^q_c(A^1, NFT_1 G ⊗ L_ψ(-a·y)) = 0` for `q ≠ 1`.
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
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- **Fourier involutivity** (Laumon 1.2.2.1): `NFTbar_1 (NFT_1 G) ≅ G`. -/
def nftInvIsoGeom (hψ : ∃ a, IsUnit (ψ a - 1)) (G : EtSh Λ (A1 K)) (hG : IsLisse Λ G)
    (hGb : EtH2W.UpperNoFix K G 1) (hGf : FreeClosedStalks Λ G) :
    NFTbar Fq K Λ ψ 1 (NFT Fq K Λ ψ 1 G) ≅ G :=
  (xTotIso Fq K Λ ψ p l hl m hΛ G hG hGb 1).symm ≪≫ xyTotIso Fq K Λ ψ G 2 ≪≫
    yTotTwo Fq K Λ ψ p l hl m hΛ hψ G hGf

end RamanujanPetersson.FourierB

end

end


