-- Prove2me | Definitions.hex_21.hex_f0.Def_RPLib_FX_FourB_002
-- name    : RPLib_FX_FourB_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T21:53:32.06523+00:00
-- url     : https://prove2.me/theorems/21f09ec4-d346-5d0b-917b-8aa0c0617974
-- title:
--   Fourier inversion on the affine line, library file 002
-- statement:
--   File 002 of the library for Fourier inversion (involutivity of the naive Fourier transform) on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierA_NftDef`: S4-FourierA, part N1: the naive Fourier transform on `A^1` and its fibres
--   * `S4.Def_RP_EtPBC_C4_Kun`: S4-EtPBC-C4, part 16: relative Künneth formula, single-degree form (P6')
--   * `S4.Def_RP_FourierA_P8One`: S4-FourierA, part 4: **P8 for `n = 1` with parameters** (Laumon 1.2.2.2)
--   * `S4.Def_RP_FourierB_XIn`: S4-FourierB, part 5: the inner integral of Route X (Laumon 1.2.2.1, `x` first)
--   * `S4.Def_RP_FourierB_Coord`: S4-FourierB, part 7: the two total sheaves of Laumon 1.2.2.1 agree up to the swap of `W3`
--
--   **Formalization note.** One file of a library formalizing Fourier inversion for the naive Fourier transform of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$ algebraic over $\mathbb F_q$: for a sheaf $G$ on $\mathbb A^1_K$, $\mathrm{NFT}_q(G) = R^q \mathrm{pr}_{2!}(\mathrm{pr}_1^* G \otimes \mathcal L_\psi(xy))$ (`NFT`) and $\overline{\mathrm{NFT}}_q$ (`NFTbar`, kernel $\mathcal L_\psi(-xy)$); the result is $\overline{\mathrm{NFT}}_1(\mathrm{NFT}_1(G)) \cong G$ (`nftInvIsoGeom`, Laumon 1.2.2.1) when $G$ is lisse with free stalks and all breaks at $\infty$ greater than $1$, proved by computing the total integral over $\mathbb A^1 \times \mathbb A^1 \times \mathbb A^1$ in both orders: the orthogonality isomorphism $R^2 \mathrm{pr}_! \mathcal L_\psi(t(x - y)) \cong \Delta_* \Lambda$ (`p8IsoOne`) on one side, base change and the projection formula on the other. It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987); N. M. Katz, Travaux de Laumon, Sém. Bourbaki 691 (1988); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_74.hex_19.Def_RPLib_FX_FourA_001

/-!
# Fourier inversion on the affine line, library file 002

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

* `S4.Def_RP_FourierA_NftDef`: S4-FourierA, part N1: the naive Fourier transform on `A^1` and its fibres
* `S4.Def_RP_EtPBC_C4_Kun`: S4-EtPBC-C4, part 16: relative Künneth formula, single-degree form (P6')
* `S4.Def_RP_FourierA_P8One`: S4-FourierA, part 4: **P8 for `n = 1` with parameters** (Laumon 1.2.2.2)
* `S4.Def_RP_FourierB_XIn`: S4-FourierB, part 5: the inner integral of Route X (Laumon 1.2.2.1, `x` first)
* `S4.Def_RP_FourierB_Coord`: S4-FourierB, part 7: the two total sheaves of Laumon 1.2.2.1 agree up to the swap of `W3`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierA_NftDef =====
section

/-!
# S4-FourierA, part N1: the naive Fourier transform on `A^1` and its fibres

`NFT q G = R^q pr_2! (pr_1^* G ⊗ L_psi(x·y))` on `A^1_x × A^1_y ⟶ A^1_y`, with the kernel sheaf
`lineSh Fq K Λ ψ 0 (γA K[X] X) G` of S4-EtOrth (first factor `x` integrated, FOV-LINE convention);
`NFTbar` uses `L_psi(-x·y)`.
* `lineφ K s = fibSec ≫ swap`: the fibre section `x ↦ (x, s)` in the `fovSh` coordinates of `lineSh`;
* **`lineFibIso`**: `fibSec^* lineSh 0 l' G ≅ G ⊗ L_psi(a·l')` when `s` has coordinate `a`;
* **`nftFibIso`**: `fibSec^* (pr_1^* G ⊗ L_psi(x·y)) ≅ G ⊗ L_psi(a·x)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

section Def

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

/-- The conjugate transform `R^q pr_2! (pr_1^* G ⊗ L_psi(-x·y))`. -/
abbrev NFTbar (q : ℕ) (G : EtSh Λ (A1 K)) : EtSh Λ (A1 K) :=
  (((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ q).obj (lineSh Fq K Λ ψ 0 (-(γA K[X] X)) G)

end Def

section Fib

end Fib

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_EtPBC_C4_Kun =====
section

/-!
# S4-EtPBC-C4, part 16: relative Künneth formula, single-degree form (P6')

For tower compactifications `c1` of `f1 : X1 ⟶ S` and `c2` of `f2 : X2 ⟶ S`, `K1` with
`R^q f1_! K1 = 0` for `q ≠ a` and `R^a f1_! K1` with free closed stalks, and `K2` with free closed
stalks and `R^q f2_! K2 = 0` for `q ≠ b`:
`isZero_kunneth`: `R^q (X1 ×_S X2 ⟶ S)_!(pr1^*K1 ⊗ pr2^*K2) = 0` for `q ≠ a + b`, and
`kunnethIso`: `R^(a+b) (X1 ×_S X2 ⟶ S)_!(pr1^*K1 ⊗ pr2^*K2) ≅ R^a f1_! K1 ⊗ R^b f2_! K2`.
Route: `kunRelIso` (projection formula along `pr2` + base change), the relative one-row Leray
`EtLeray.relLerayIso` along `X1 ×_S X2 ⟶ X2 ⟶ S`, and the projection formula along `f2` with
coefficient `R^a f1_! K1`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

/-- **The symmetry** `A ⊗ B ≅ B ⊗ A` of etale sheaves (Mathlib's `Sheaf.braidedCategory`). -/
def tensSwap {Λ : Type} [CommRing Λ] {Y : Scheme.{0}} (A B : EtSh Λ Y) : A ⊗ B ≅ B ⊗ A :=
  letI := Sheaf.braidedCategory Y.smallEtaleTopology (ModuleCat.{0} Λ)
  β_ A B

variable (Λ : Type) [CommRing Λ] (K : Type) [Field K] [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
  {X1 X2 : Scheme.{0}} {f1 : X1 ⟶ S} {f2 : X2 ⟶ S} [IsNoetherian X2] [LocallyOfFiniteType (f2 ≫ gS)]
  (c1 : Cpt f1) (hc1 : C2.IsTower K gS c1.fbar) (c2 : Cpt f2) (hc2 : C2.IsTower K gS c2.fbar)

omit [AlgebraicGeometry.IsNoetherian X2] [LocallyOfFiniteType (f2 ≫ gS)] in
include p l hl m hΛ hc1 hc2 in
/-- Proper base change for `P1 ×_S Z2 ⟶ Z2` at the closed points of `Z2`. -/
theorem kunGood (x : c2.Z) (hx : IsClosed ({x} : Set c2.Z)) :
    PBCGood Λ (EtLeray.prZ c1 c2) (geomPtAt x) :=
  haveI : IsProper c2.fbar := hc2.isProper
  haveI : IsNoetherian c2.P := hc2.isNoetherian
  haveI : IsLocallyNoetherian c2.Z := LocallyOfFiniteType.isLocallyNoetherian c2.i
  haveI : CompactSpace c2.Z := c2.i.isClosedEmbedding.compactSpace
  haveI : IsNoetherian c2.Z := { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
  (C2.good_tower_bc K Λ p l hl m hΛ gS (c2.i ≫ c2.fbar) hc1 x hx).2

end RamanujanPetersson.EtPBC.C4

end

end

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

include p hl hΛ in
/-- **P8, `n = 1`, degrees `q ≠ 2`**: `R^q pr_! L_psi(g + t·h) = 0`. -/
theorem p8_isZero_one (g h : Γ(S, ⊤)) (q : ℕ) (hq : q ≠ 2) :
    IsZero (((A1.cptOver K gS).Rshriek Λ q).obj (Lpsi Fq Λ ψ _ (ιP Fq K gS) (linP K gS g h))) := by
  by_cases hq1 : q ≤ 1
  · exact isZero_rshriek_lpsiLin Fq K Λ ψ p l hl m hΛ gS (lpsiLin Fq K Λ ψ l hl m hΛ) g h q hq1
  · obtain ⟨n, rfl⟩ : ∃ n, q = n + 3 := ⟨q - 3, by omega⟩
    exact isZero_rshriek_A1_add_three K Λ p l hl m hΛ gS _ n

end RamanujanPetersson.FourierA

end

end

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

/-- The structure map of `B = A^1 ×_K A^1` through the first factor. -/
abbrev hX (K : Type) [Field K] : pullback (A1.toSpecK K) (A1.toSpecK K) ⟶ Spec (CommRingCat.of K) :=
  pullback.fst (A1.toSpecK K) (A1.toSpecK K) ≫ A1.toSpecK K

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- `L_ψ(-T·s)` on `B`, in the form `pullLpsiIso` produces along the swap of `B`. -/
abbrev lBar : EtSh Λ (pullback (A1.toSpecK K) (A1.toSpecK K)) :=
  Lpsi Fq Λ ψ _
    ((pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom.appTop.hom.comp (ιP Fq K (A1.toSpecK K)))
    ((pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom.appTop.hom (linP K (A1.toSpecK K) 0 (-(γA K[X] X))))

/-- `W3 = B ×_{A^1} B ≅ A^1 × B` with `B` over `K` through its first factor (`B ×_{A^1} B` integrates the first
copy of `B` over `pr_s`). -/
abbrev eWX (K : Type) [Field K] :=
  (bcbcIso (A1.cpt K) (A1.toSpecK K) (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) (h := hX K)
    pullback.condition.symm)

/-- `pr_T^* M ⊗ L_ψ(-T·s) ≅ lineSh 0 (-X) M`. -/
def lineShBarIso (M : EtSh Λ (A1 K)) :
    (pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ).obj M ⊗ lBar Fq K Λ ψ ≅
      lineSh Fq K Λ ψ 0 (-(γA K[X] X)) M :=
  tensSwap _ _ ≪≫
    (pullTensIsoGen Λ (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom _ _ ≪≫
      tensorIso (pullLpsiIso Fq Λ ψ (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom _ _)
        ((pullCompIso Λ (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom
            (pullback.snd (A1.toSpecK K) (A1.toSpecK K))).symm.app M ≪≫
          (pullCongr Λ (pullbackSymmetry_hom_comp_snd (A1.toSpecK K) (A1.toSpecK K))).app M)).symm

end RamanujanPetersson.FourierB

end

end

-- ===== S4.Def_RP_FourierB_Coord =====
section

/-!
# S4-FourierB, part 7: the two total sheaves of Laumon 1.2.2.1 agree up to the swap of `W3`

`W3 = B ×_{A^1} B` with projections `b₁, b₂` (`B = A^1_T ×_K A^1_s`); write `T_i = T ∘ b_i`, `s = s ∘ b_1 = s ∘ b_2`.
* `FXa G ≅ L_ψ(T₂·T₁) ⊗ T₁^* G ⊗ L_ψ(-s·T₂)` and `swap^* FY G ≅ L_ψ(T₂·(T₁ - s)) ⊗ T₁^* G`;
* **`xyCoordIso`**: `FXa G ≅ swap^*(FY G)` (by `sumIso`).
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Polynomial MonoidalCategory

noncomputable section

namespace RamanujanPetersson.FourierB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4 RamanujanPetersson.FourierA

section Maps

variable (K : Type) [Field K]

/-- The first projection `b₁` of `W3 = B ×_{A^1} B`. -/
abbrev w3b1 : pullback (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) ⟶
    pullback (A1.toSpecK K) (A1.toSpecK K) :=
  pullback.fst _ _

/-- The second projection `b₂` of `W3 = B ×_{A^1} B`. -/
abbrev w3b2 : pullback (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) ⟶
    pullback (A1.toSpecK K) (A1.toSpecK K) :=
  pullback.snd _ _

theorem eWX_snd : (eWX K).eX.hom ≫ pullback.snd (A1.toSpecK K) (hX K) = w3b2 K := by
  rw [bcbcIso_eX_snd]

theorem w3b_snd : w3b2 K ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K) =
    w3b1 K ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K) :=
  pullback.condition.symm

/-- `b₂ ≫ T ≫ (A^1 → K) = b₁ ≫ T ≫ (A^1 → K)`. -/
theorem w3b_K : w3b2 K ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K) ≫ A1.toSpecK K =
    w3b1 K ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K) ≫ A1.toSpecK K := by
  rw [pullback.condition, ← Category.assoc, w3b_snd, Category.assoc]

end Maps

section Ring

variable (Fq : Type) [Field Fq] (K : Type) [Field K] [Algebra Fq K]

/-- The common `F_q`-structure of `W3`. -/
abbrev ιW :=
  ιOf Fq K (w3b1 K ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K) ≫ A1.toSpecK K)

theorem bar_ι : (w3b2 K).appTop.hom.comp
    ((pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom.appTop.hom.comp (ιP Fq K (A1.toSpecK K))) = ιW Fq K := by
  rw [ιOf_comp, ιOf_comp, pullbackSymmetry_hom_comp_snd_assoc, w3b_K]

/-- The `L_ψ` exponent of the `lBar` factor of `FXa`: `-s·T₂`. -/
abbrev barLin : Γ(pullback (pullback.snd (A1.toSpecK K) (A1.toSpecK K))
    (pullback.snd (A1.toSpecK K) (A1.toSpecK K)), ⊤) :=
  (w3b2 K).appTop.hom ((pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom.appTop.hom
    (linP K (A1.toSpecK K) 0 (-(γA K[X] X))))

end Ring

end RamanujanPetersson.FourierB

end

end


