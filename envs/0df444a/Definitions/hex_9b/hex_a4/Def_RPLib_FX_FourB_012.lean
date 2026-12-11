-- Prove2me | Definitions.hex_9b.hex_a4.Def_RPLib_FX_FourB_012
-- name    : RPLib_FX_FourB_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T22:02:37.503305+00:00
-- url     : https://prove2.me/theorems/9ba4dca5-cd22-574f-9e6e-5fceb1e3038c
-- title:
--   Fourier inversion on the affine line, library file 012
-- statement:
--   File 012 of the library for Fourier inversion (involutivity of the naive Fourier transform) on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierA_P8One`: S4-FourierA, part 4: **P8 for `n = 1` with parameters** (Laumon 1.2.2.2)
--   * `S4.Def_RP_FourierB_YIn`: S4-FourierB, part 3: the inner integral of Route Y (Laumon 1.2.2.1, `y` first)
--   * `S4.Def_RP_FourierB_YTot`: S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
--
--   **Formalization note.** One file of a library formalizing Fourier inversion for the naive Fourier transform of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$ algebraic over $\mathbb F_q$: for a sheaf $G$ on $\mathbb A^1_K$, $\mathrm{NFT}_q(G) = R^q \mathrm{pr}_{2!}(\mathrm{pr}_1^* G \otimes \mathcal L_\psi(xy))$ (`NFT`) and $\overline{\mathrm{NFT}}_q$ (`NFTbar`, kernel $\mathcal L_\psi(-xy)$); the result is $\overline{\mathrm{NFT}}_1(\mathrm{NFT}_1(G)) \cong G$ (`nftInvIsoGeom`, Laumon 1.2.2.1) when $G$ is lisse with free stalks and all breaks at $\infty$ greater than $1$, proved by computing the total integral over $\mathbb A^1 \times \mathbb A^1 \times \mathbb A^1$ in both orders: the orthogonality isomorphism $R^2 \mathrm{pr}_! \mathcal L_\psi(t(x - y)) \cong \Delta_* \Lambda$ (`p8IsoOne`) on one side, base change and the projection formula on the other. It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987); N. M. Katz, Travaux de Laumon, Sém. Bourbaki 691 (1988); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_20.hex_9a.Def_RPLib_FX_FourB_007
import Definitions.hex_55.hex_11.Def_RPLib_FX_FourB_009

/-!
# Fourier inversion on the affine line, library file 012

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

* `S4.Def_RP_FourierA_P8One`: S4-FourierA, part 4: **P8 for `n = 1` with parameters** (Laumon 1.2.2.2)
* `S4.Def_RP_FourierB_YIn`: S4-FourierB, part 3: the inner integral of Route Y (Laumon 1.2.2.1, `y` first)
* `S4.Def_RP_FourierB_YTot`: S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierA_P8One =====
section

/-!
# S4-FourierA, part 4: **P8 for `n = 1` with parameters** (Laumon 1.2.2.2)

`S` noetherian, locally of finite type over `K` (algebraically closed, `F_q ⊆ K`, `K/F_q` algebraic),
`h ∈ Γ(S, ⊤)`, `pr : A^1_S ⟶ S` with the compactification `A1.cptOver K gS`, `t` the fibre coordinate. Let
`iV : V ⟶ S` be a closed immersion with `iV^* h = 0` whose image contains every closed point where `h` vanishes
(for example `V = Spec (A ⧸ (h))` when `S = Spec A`).
* **`p8_isZero_one`**: `R^q pr_! L_psi(g + t·h) = 0` for `q ≠ 2` (S4-EtOrth FOV-REL; any `g`, `h`);
* **`p8IsoOne`**: `R^2 pr_! L_psi(t·h) ≅ iV_* Λ_V`;
* `p8IsoOneTw`: the twisted form `R^2 pr_! L_psi(t·h) ≅ iV_* Λ_V(-1)`;
* `p8IsoOneCut`: the cut form `R^2 pr_! L_psi(t·h) ≅ (Λ_S)_(range iV)` (`cut`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C3

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

variable (hψ : ∃ a, IsUnit (ψ a - 1)) (h : Γ(S, ⊤)) {V : Scheme.{0}} [IsNoetherian V] (iV : V ⟶ S)
  [IsClosedImmersion iV] [LocallyOfFiniteType (iV ≫ gS)] (hV0 : iV.appTop.hom h = 0)
  (hV : ∀ x : S, IsClosed ({x} : Set S) → x ∉ Set.range iV → x ∈ S.basicOpen h)

/-- **P8, `n = 1`, with parameters**: `R^2 pr_! L_psi(t·h) ≅ iV_* Λ_V`. -/
def p8IsoOne :
    ((A1.cptOver K gS).Rshriek Λ 2).obj (Lpsi Fq Λ ψ _ (ιP Fq K gS) (linP K gS 0 h)) ≅
      (push iV Λ).obj (unitSh Λ V) :=
  unitIsoOfClosed gS iV _ (fun x hx hr =>
    isZero_stalk_lpsiLin_off K Λ p l hl m hΛ gS Fq ψ hψ 0 h x hx (hV x hx hr) 2) ≪≫
    (push iV Λ).mapIso (p8Res K Λ p l hl m hΛ gS iV Fq ψ h hV0)

end RamanujanPetersson.FourierA

end

end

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
/-- **Route Y inner integral**: `R^2 pr_!(L_ψ(t·(T - s)) ⊗ pr^* pr_T^* G) ≅ Δ_* G`. -/
def yInIso (hψ : ∃ a, IsUnit (ψ a - 1)) (G : EtSh Λ (A1 K)) (hGf : FreeClosedStalks Λ G) :
    ((A1.cptOver K (hY K)).Rshriek Λ 2).obj (yInSh Fq K Λ ψ G) ≅ (push (diagA K) Λ).obj G :=
  haveI := isIso_projCell_closed (hY K) (diagA K)
    ((pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ).obj G) (unitSh Λ (A1 K))
  yInProj Fq K Λ ψ p l hl m hΛ G hGf 2 ≪≫
    whiskerRightIso (p8IsoOne Fq K Λ ψ p l hl m hΛ (hY K) hψ (hD K) (diagA K) (diagA_appTop_hD K)
      (fun x _ hx => mem_basicOpen_hD K x hx)) _ ≪≫
    asIso ((projCell Λ (diagA K) ((pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ).obj G)).app
      (unitSh Λ (A1 K))) ≪≫
    (push (diagA K) Λ).mapIso (λ_ _ ≪≫
      ((pullCompIso Λ (diagA K) (pullback.fst (A1.toSpecK K) (A1.toSpecK K))).app G).symm ≪≫
      (pullCongr Λ (diagA_fst K)).app G ≪≫ (pullIdIso Λ (A1 K)).app G)

end RamanujanPetersson.FourierB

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

include p l hl m hΛ in
/-- **Route Y**: `R^(n+2)(W3 ⟶ A^1)_!(FY G) ≅ R^n E_!(Δ_* G)`. -/
def yTotIso (hψ : ∃ a, IsUnit (ψ a - 1)) (G : EtSh Λ (A1 K)) (hGf : FreeClosedStalks Λ G) (n : ℕ) :
    (((cE K).prod (cE K)).Rshriek Λ (n + 2)).obj (FY Fq K Λ ψ G) ≅
      ((cE K).Rshriek Λ n).obj ((push (diagA K) Λ).obj G) :=
  relLerayIso (cE K) (cE K) ((cE K).i ≫ (cE K).fbar ≫ A1.toSpecK K)
      (fun x hx _ => kunGood Λ K p l hl m hΛ (A1.toSpecK K) (cE K) (isTower_bcA1 K (A1.toSpecK K)) (cE K)
        (isTower_bcA1 K (A1.toSpecK K)) x hx) (FY Fq K Λ ψ G) 2
      (fun q hq => yRel_isZero Fq K Λ ψ p l hl m hΛ G hGf q hq) n ≪≫
    ((cE K).Rshriek Λ n).mapIso (yInRel Fq K Λ ψ G 2 ≪≫ yInIso Fq K Λ ψ p l hl m hΛ hψ G hGf)

end RamanujanPetersson.FourierB

end

end


