-- Prove2me | Definitions.hex_55.hex_11.Def_RPLib_FX_FourB_009
-- name    : RPLib_FX_FourB_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T21:56:37.551173+00:00
-- url     : https://prove2.me/theorems/5511a455-aec3-56b0-8102-e06eb2cb4716
-- title:
--   Fourier inversion on the affine line, library file 009
-- statement:
--   File 009 of the library for Fourier inversion (involutivity of the naive Fourier transform) on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierA_P8Res`: S4-FourierA, part 3: base change of `R^q pr_!` on `A^1_S` and `R^2 pr_! L_psi(t·h)` over `V(h)`
--
--   **Formalization note.** One file of a library formalizing Fourier inversion for the naive Fourier transform of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$ algebraic over $\mathbb F_q$: for a sheaf $G$ on $\mathbb A^1_K$, $\mathrm{NFT}_q(G) = R^q \mathrm{pr}_{2!}(\mathrm{pr}_1^* G \otimes \mathcal L_\psi(xy))$ (`NFT`) and $\overline{\mathrm{NFT}}_q$ (`NFTbar`, kernel $\mathcal L_\psi(-xy)$); the result is $\overline{\mathrm{NFT}}_1(\mathrm{NFT}_1(G)) \cong G$ (`nftInvIsoGeom`, Laumon 1.2.2.1) when $G$ is lisse with free stalks and all breaks at $\infty$ greater than $1$, proved by computing the total integral over $\mathbb A^1 \times \mathbb A^1 \times \mathbb A^1$ in both orders: the orthogonality isomorphism $R^2 \mathrm{pr}_! \mathcal L_\psi(t(x - y)) \cong \Delta_* \Lambda$ (`p8IsoOne`) on one side, base change and the projection formula on the other. It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987); N. M. Katz, Travaux de Laumon, Sém. Bourbaki 691 (1988); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_d8.hex_f2.Def_RPLib_FX_FourB_001
import Definitions.hex_0c.hex_fc.Def_RPLib_FX_FourB_003
import Definitions.hex_f0.hex_72.Def_RPLib_FX_FourB_004

/-!
# Fourier inversion on the affine line, library file 009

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

* `S4.Def_RP_FourierA_P8Res`: S4-FourierA, part 3: base change of `R^q pr_!` on `A^1_S` and `R^2 pr_! L_psi(t·h)` over `V(h)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierA_P8Res =====
section

/-!
# S4-FourierA, part 3: base change of `R^q pr_!` on `A^1_S` and `R^2 pr_! L_psi(t·h)` over `V(h)`

`S` noetherian, locally of finite type over `K`, `g : S' ⟶ S` with `S'` noetherian, `g ≫ gS` locally of finite type.
* `bcA1LpsiIso`: `bcA1Iso` for `F = L_psi(g + t·h)`;
* **`p8Res`**: for `iV : V ⟶ S` with `iV^* h = 0`, `iV^* R^2 pr_! L_psi(t·h) ≅ Λ_V`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

section Bc

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : S' ⟶ S) [LocallyOfFiniteType (g ≫ gS)]

variable (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] (ψ : AddChar Fq Λ)

/-- `bcA1Iso` for `L_psi(a + t·b)`: `g^* R^q pr_! L_psi(a + t·b) ≅ R^q pr_! L_psi(g^*a + t·g^*b)`. -/
def bcA1LpsiIso (q : ℕ) (a b : Γ(S, ⊤)) :
    (pull g Λ).obj (((A1.cptOver K gS).Rshriek Λ q).obj (Lpsi Fq Λ ψ _ (ιP Fq K gS) (linP K gS a b))) ≅
      ((A1.cptOver K (g ≫ gS)).Rshriek Λ q).obj
        (Lpsi Fq Λ ψ _ (ιP Fq K (g ≫ gS)) (linP K (g ≫ gS) (g.appTop.hom a) (g.appTop.hom b))) :=
  bcA1Iso K Λ p l hl m hΛ gS g q _ ≪≫ ((A1.cptOver K (g ≫ gS)).Rshriek Λ q).mapIso
    (pullLpsiIso Fq Λ ψ (bcMap K gS g) _ _ ≪≫ lpsiCongr Fq Λ ψ (bcMap_ιP K gS g Fq) (bcMap_linP K gS g a b))

/-- **P8 over `V(h)`**: for `iV : V ⟶ S` with `iV^* h = 0`, `iV^* R^2 pr_! L_psi(t·h) ≅ Λ_V`. -/
def p8Res (h : Γ(S, ⊤)) (hV0 : g.appTop.hom h = 0) :
    (pull g Λ).obj (((A1.cptOver K gS).Rshriek Λ 2).obj (Lpsi Fq Λ ψ _ (ιP Fq K gS) (linP K gS 0 h))) ≅
      unitSh Λ S' :=
  bcA1LpsiIso K Λ p l hl m hΛ gS g Fq ψ 2 0 h ≪≫ ((A1.cptOver K (g ≫ gS)).Rshriek Λ 2).mapIso
    (lpsiCongr Fq Λ ψ rfl (by rw [map_zero, hV0, linP_zero_zero]) ≪≫ zeroIso Fq Λ ψ _ _) ≪≫
    A1.rUnit K Λ p l hl m hΛ (g ≫ gS)

end Bc

end RamanujanPetersson.FourierA

end

end


