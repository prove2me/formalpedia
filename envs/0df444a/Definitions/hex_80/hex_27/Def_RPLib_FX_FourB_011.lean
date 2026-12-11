-- Prove2me | Definitions.hex_80.hex_27.Def_RPLib_FX_FourB_011
-- name    : RPLib_FX_FourB_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T21:57:31.674638+00:00
-- url     : https://prove2.me/theorems/8027f11d-fb04-5121-bf00-e5fcf96b7eda
-- title:
--   Fourier inversion on the affine line, library file 011
-- statement:
--   File 011 of the library for Fourier inversion (involutivity of the naive Fourier transform) on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierB_XIn`: S4-FourierB, part 5: the inner integral of Route X (Laumon 1.2.2.1, `x` first)
--   * `S4.Def_RP_FourierB_XTot`: S4-FourierB, part 6: Route X of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
--
--   **Formalization note.** One file of a library formalizing Fourier inversion for the naive Fourier transform of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$ algebraic over $\mathbb F_q$: for a sheaf $G$ on $\mathbb A^1_K$, $\mathrm{NFT}_q(G) = R^q \mathrm{pr}_{2!}(\mathrm{pr}_1^* G \otimes \mathcal L_\psi(xy))$ (`NFT`) and $\overline{\mathrm{NFT}}_q$ (`NFTbar`, kernel $\mathcal L_\psi(-xy)$); the result is $\overline{\mathrm{NFT}}_1(\mathrm{NFT}_1(G)) \cong G$ (`nftInvIsoGeom`, Laumon 1.2.2.1) when $G$ is lisse with free stalks and all breaks at $\infty$ greater than $1$, proved by computing the total integral over $\mathbb A^1 \times \mathbb A^1 \times \mathbb A^1$ in both orders: the orthogonality isomorphism $R^2 \mathrm{pr}_! \mathcal L_\psi(t(x - y)) \cong \Delta_* \Lambda$ (`p8IsoOne`) on one side, base change and the projection formula on the other. It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987); N. M. Katz, Travaux de Laumon, Sém. Bourbaki 691 (1988); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_ea.hex_fd.Def_RPLib_FX_FourB_006
import Definitions.hex_20.hex_9a.Def_RPLib_FX_FourB_007

/-!
# Fourier inversion on the affine line, library file 011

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

* `S4.Def_RP_FourierB_XIn`: S4-FourierB, part 5: the inner integral of Route X (Laumon 1.2.2.1, `x` first)
* `S4.Def_RP_FourierB_XTot`: S4-FourierB, part 6: Route X of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierB_XIn =====
section

/-!
# S4-FourierB, part 5: the inner integral of Route X (Laumon 1.2.2.1, `x` first)

Base `B := A^1 ×_K A^1` (coordinates `T` = first factor, `s` = second), structure map `hX = pr_T ≫ A^1 → K`,
fibre coordinate `t`. With `lBar := L_ψ(-T·s)` on `B` and `G` on `A^1`,
`xInSh G := (1 × pr_T)^*(L_ψ(t·T) ⊗ pr^* G) ⊗ pr^* lBar`:
* `xInProj` : `R^q pr_!(xInSh G) ≅ pr_T^*(NFT_q G) ⊗ lBar` (projection formula and `nftBC`);
* **`xIn_isZero`**: `R^q pr_!(xInSh G) = 0` for `q ≠ 1` (`G` lisse with no `H^2_c`);
* `lineShBarIso` : `pr_T^* M ⊗ lBar ≅ lineSh 0 (-X) M`;
* **`xInIsoOne`**: `R^1 pr_!(xInSh G) ≅ lineSh 0 (-X) (NFT_1 G)` (the kernel of `NFTbar`);
* `eWX`, `FXa` : the Route X total sheaf on `W3 = B ×_{A^1} B`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Polynomial MonoidalCategory

noncomputable section

namespace RamanujanPetersson.FourierB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4 RamanujanPetersson.FourierA

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- The projection formula and base change for the inner integral of Route X. -/
def xInProj (G : EtSh Λ (A1 K)) (q : ℕ) :
    ((A1.cptOver K (hX K)).Rshriek Λ q).obj (xInSh Fq K Λ ψ G) ≅
      (pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ).obj (NFT Fq K Λ ψ q G) ⊗ lBar Fq K Λ ψ :=
  have hL : FreeClosedStalks Λ (lBar Fq K Λ ψ) := freeClosedStalks_Lpsi Fq Λ ψ _ _
  haveI := tensorRight_preservesHomology (hX K) (flatClosedStalks_of_free hL)
  haveI := tensorRight_preservesHomology ((A1.cptOver K (hX K)).fbar ≫ hX K)
    (flatClosedStalks_pull Λ (hX K) (A1.cptOver K (hX K)).fbar (flatClosedStalks_of_free hL))
  haveI := tensorRight_preservesMono ((A1.cptOver K (hX K)).fbar ≫ hX K)
    (flatClosedStalks_pull Λ (hX K) (A1.cptOver K (hX K)).fbar (flatClosedStalks_of_free hL))
  (projIso K Λ p l hl m hΛ (hX K) (A1.cptOver K (hX K)) (isTower_bcA1 K (hX K)) _ hL q _).symm ≪≫
    whiskerRightIso (nftBC Fq K Λ ψ p l hl m hΛ (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) q G).symm _

include p l hl m hΛ in
/-- **Route X inner rows**: `R^q pr_!(xInSh G) = 0` for `q ≠ 1`. -/
theorem xIn_isZero (G : EtSh Λ (A1 K)) (hG : IsLisse Λ G) (hGb : EtH2W.UpperNoFix K G 1) (q : ℕ) (hq : q ≠ 1) :
    IsZero (((A1.cptOver K (hX K)).Rshriek Λ q).obj (xInSh Fq K Λ ψ G)) :=
  IsZero.of_iso (Functor.map_isZero (tensorRight _) (Functor.map_isZero
      (pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ)
      (nft_isZero Fq K Λ ψ p l hl m hΛ G hG hGb q hq)))
    (xInProj Fq K Λ ψ p l hl m hΛ G q)

include p l hl m hΛ in
/-- **Route X inner integral**: `R^1 pr_!(xInSh G) ≅ lineSh 0 (-X) (NFT_1 G)`. -/
def xInIsoOne (G : EtSh Λ (A1 K)) :
    ((A1.cptOver K (hX K)).Rshriek Λ 1).obj (xInSh Fq K Λ ψ G) ≅
      lineSh Fq K Λ ψ 0 (-(γA K[X] X)) (NFT Fq K Λ ψ 1 G) :=
  xInProj Fq K Λ ψ p l hl m hΛ G 1 ≪≫ lineShBarIso Fq K Λ ψ (NFT Fq K Λ ψ 1 G)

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
theorem xRel_isZero (G : EtSh Λ (A1 K)) (hG : IsLisse Λ G) (hGb : EtH2W.UpperNoFix K G 1) (q : ℕ) (hq : q ≠ 1) :
    IsZero ((((cE K).baseChange (pullback.snd (A1.toSpecK K) (A1.toSpecK K))).Rshriek Λ q).obj
      (FXa Fq K Λ ψ G)) :=
  (xIn_isZero Fq K Λ ψ p l hl m hΛ G hG hGb q hq).of_iso (xInRel Fq K Λ ψ G q)

end RamanujanPetersson.FourierB

end

end


