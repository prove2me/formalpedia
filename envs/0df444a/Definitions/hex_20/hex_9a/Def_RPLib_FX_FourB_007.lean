-- Prove2me | Definitions.hex_20.hex_9a.Def_RPLib_FX_FourB_007
-- name    : RPLib_FX_FourB_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T21:55:55.347109+00:00
-- url     : https://prove2.me/theorems/209a5328-7800-554f-86f5-8f480fa928d1
-- title:
--   Fourier inversion on the affine line, library file 007
-- statement:
--   File 007 of the library for Fourier inversion (involutivity of the naive Fourier transform) on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierB_YIn`: S4-FourierB, part 3: the inner integral of Route Y (Laumon 1.2.2.1, `y` first)
--   * `S4.Def_RP_FourierA_NftStk`: S4-FourierA, part N2: stalks and base change of the naive Fourier transform
--   * `S4.Def_RP_FourierB_YTot`: S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
--
--   **Formalization note.** One file of a library formalizing Fourier inversion for the naive Fourier transform of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$ algebraic over $\mathbb F_q$: for a sheaf $G$ on $\mathbb A^1_K$, $\mathrm{NFT}_q(G) = R^q \mathrm{pr}_{2!}(\mathrm{pr}_1^* G \otimes \mathcal L_\psi(xy))$ (`NFT`) and $\overline{\mathrm{NFT}}_q$ (`NFTbar`, kernel $\mathcal L_\psi(-xy)$); the result is $\overline{\mathrm{NFT}}_1(\mathrm{NFT}_1(G)) \cong G$ (`nftInvIsoGeom`, Laumon 1.2.2.1) when $G$ is lisse with free stalks and all breaks at $\infty$ greater than $1$, proved by computing the total integral over $\mathbb A^1 \times \mathbb A^1 \times \mathbb A^1$ in both orders: the orthogonality isomorphism $R^2 \mathrm{pr}_! \mathcal L_\psi(t(x - y)) \cong \Delta_* \Lambda$ (`p8IsoOne`) on one side, base change and the projection formula on the other. It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987); N. M. Katz, Travaux de Laumon, Sém. Bourbaki 691 (1988); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_21.hex_f0.Def_RPLib_FX_FourB_002
import Definitions.hex_0c.hex_fc.Def_RPLib_FX_FourB_003
import Definitions.hex_f0.hex_72.Def_RPLib_FX_FourB_004
import Definitions.hex_35.hex_ee.Def_RPLib_FX_FourB_005

/-!
# Fourier inversion on the affine line, library file 007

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

* `S4.Def_RP_FourierB_YIn`: S4-FourierB, part 3: the inner integral of Route Y (Laumon 1.2.2.1, `y` first)
* `S4.Def_RP_FourierA_NftStk`: S4-FourierA, part N2: stalks and base change of the naive Fourier transform
* `S4.Def_RP_FourierB_YTot`: S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierB_YIn =====
section

/-!
# S4-FourierB, part 3: the inner integral of Route Y (Laumon 1.2.2.1, `y` first)

Base `B := A^1 ×_K A^1` (coordinates `T` = first factor, `s` = second), structure map `hY = pr_s ≫ A^1 → K`,
fibre coordinate `t`. For `G` on `A^1` with free closed stalks, `yInSh G := L_ψ(t·(T - s)) ⊗ pr^*(pr_T^* G)`:
* **`yIn_isZero`**: `R^q pr_!(yInSh G) = 0` for `q ≠ 2`;
* **`yInIso`**: `R^2 pr_!(yInSh G) ≅ Δ_* G` (`Δ` the diagonal), by the projection formula, FourierA's P8
  (`p8IsoOne` with `iV = Δ`) and the projection formula for the closed immersion `Δ`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Polynomial MonoidalCategory

noncomputable section

namespace RamanujanPetersson.FourierB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4 RamanujanPetersson.FourierA RamanujanPetersson.EtLeray

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- **Route Y inner rows**: `R^q pr_!(yInSh G) = 0` for `q ≠ 2`. -/
theorem yIn_isZero (G : EtSh Λ (A1 K)) (hGf : FreeClosedStalks Λ G) (q : ℕ) (hq : q ≠ 2) :
    IsZero (((A1.cptOver K (hY K)).Rshriek Λ q).obj (yInSh Fq K Λ ψ G)) :=
  have hL : FreeClosedStalks Λ ((pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ).obj G) :=
    freeClosedStalks_pull (A1.toSpecK K) (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) hGf
  haveI := tensorRight_preservesHomology (hY K) (flatClosedStalks_of_free hL)
  IsZero.of_iso (Functor.map_isZero (tensorRight _) (p8_isZero_one Fq K Λ ψ p l hl m hΛ (hY K) 0 (hD K) q hq))
    (yInProj Fq K Λ ψ p l hl m hΛ G hGf q)

end RamanujanPetersson.FourierB

end

end

-- ===== S4.Def_RP_FourierA_NftStk =====
section

/-!
# S4-FourierA, part N2: stalks and base change of the naive Fourier transform

* `exists_coordA1`: a `K`-rational geometric point `s` of `A^1` has a coordinate `a ∈ K`;
* **`nftStalkL`** (NFT-STALK): `(NFT_q G)_s ≃ₗ[Λ] H^q_c(A^1_K, G ⊗ L_psi(a·x))` at a `K`-rational geometric point
  `s` of coordinate `a` (canonical: S4-Lisse2D `rshriekStalkA1L` and `nftFibIso`); `nftbarStalkL` for `NFTbar`;
* **`nftBC`** (NFT-BC): `g^* NFT_q G ≅ R^q pr_! ((1 × g)^* (pr_1^* G ⊗ L_psi(x·y)))` for `g : S' ⟶ A^1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- **NFT-BC**: `g^* NFT_q G ≅ R^q pr_! ((1 × g)^* (pr_1^* G ⊗ L_psi(x·y)))` for `g : S' ⟶ A^1`. -/
def nftBC {S' : Scheme.{0}} [IsNoetherian S'] (g : S' ⟶ A1 K) [LocallyOfFiniteType (g ≫ A1.toSpecK K)]
    (q : ℕ) (G : EtSh Λ (A1 K)) :
    (pull g Λ).obj (NFT Fq K Λ ψ q G) ≅
      ((A1.cptOver K (g ≫ A1.toSpecK K)).Rshriek Λ q).obj
        ((pull (bcMap K (A1.toSpecK K) g) Λ).obj (lineSh Fq K Λ ψ 0 (γA K[X] X) G)) :=
  bcA1Iso K Λ p l hl m hΛ (A1.toSpecK K) g q _

end RamanujanPetersson.FourierA

end

end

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

/-- The inner `R^q` of the relative Leray is `R^q pr_!(yInSh G)`. -/
def yInRel (G : EtSh Λ (A1 K)) (q : ℕ) :
    (((cE K).baseChange (pullback.snd (A1.toSpecK K) (A1.toSpecK K))).Rshriek Λ q).obj (FY Fq K Λ ψ G) ≅
      ((A1.cptOver K (hY K)).Rshriek Λ q).obj (yInSh Fq K Λ ψ G) :=
  ((cptTr (eW K) Λ q).app _).symm ≪≫ (pullIdIso Λ _).app _

include p l hl m hΛ in
theorem yRel_isZero (G : EtSh Λ (A1 K)) (hGf : FreeClosedStalks Λ G) (q : ℕ) (hq : q ≠ 2) :
    IsZero ((((cE K).baseChange (pullback.snd (A1.toSpecK K) (A1.toSpecK K))).Rshriek Λ q).obj
      (FY Fq K Λ ψ G)) :=
  (yIn_isZero Fq K Λ ψ p l hl m hΛ G hGf q hq).of_iso (yInRel Fq K Λ ψ G q)

end RamanujanPetersson.FourierB

end

end


