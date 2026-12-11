-- Prove2me | Definitions.hex_0c.hex_fc.Def_RPLib_FX_FourB_003
-- name    : RPLib_FX_FourB_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T21:52:42.672692+00:00
-- url     : https://prove2.me/theorems/0cfc7f8f-8a89-5de4-8bb4-856e56df7a98
-- title:
--   Fourier inversion on the affine line, library file 003
-- statement:
--   File 003 of the library for Fourier inversion (involutivity of the naive Fourier transform) on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierA_P8Map`: S4-FourierA, part 3a: the map `1 × g : A^1_{S'} ⟶ A^1_S`
--   * `S4.Def_RP_FourierA_P8Bc`: S4-FourierA, part 3b: base change of `R^q pr_!` on `A^1_S`
--   * `S4.Def_RP_FourierA_P8Kun`: S4-FourierA, part 6: `R^2 pr_! pr^* L_psi(g) ≅ L_psi(g)` on `A^1_S ⟶ S`
--
--   **Formalization note.** One file of a library formalizing Fourier inversion for the naive Fourier transform of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$ algebraic over $\mathbb F_q$: for a sheaf $G$ on $\mathbb A^1_K$, $\mathrm{NFT}_q(G) = R^q \mathrm{pr}_{2!}(\mathrm{pr}_1^* G \otimes \mathcal L_\psi(xy))$ (`NFT`) and $\overline{\mathrm{NFT}}_q$ (`NFTbar`, kernel $\mathcal L_\psi(-xy)$); the result is $\overline{\mathrm{NFT}}_1(\mathrm{NFT}_1(G)) \cong G$ (`nftInvIsoGeom`, Laumon 1.2.2.1) when $G$ is lisse with free stalks and all breaks at $\infty$ greater than $1$, proved by computing the total integral over $\mathbb A^1 \times \mathbb A^1 \times \mathbb A^1$ in both orders: the orthogonality isomorphism $R^2 \mathrm{pr}_! \mathcal L_\psi(t(x - y)) \cong \Delta_* \Lambda$ (`p8IsoOne`) on one side, base change and the projection formula on the other. It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987); N. M. Katz, Travaux de Laumon, Sém. Bourbaki 691 (1988); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_ee.hex_77.Def_RPLib_FX_Lisse2D_030

/-!
# Fourier inversion on the affine line, library file 003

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

* `S4.Def_RP_FourierA_P8Map`: S4-FourierA, part 3a: the map `1 × g : A^1_{S'} ⟶ A^1_S`
* `S4.Def_RP_FourierA_P8Bc`: S4-FourierA, part 3b: base change of `R^q pr_!` on `A^1_S`
* `S4.Def_RP_FourierA_P8Kun`: S4-FourierA, part 6: `R^2 pr_! pr^* L_psi(g) ≅ L_psi(g)` on `A^1_S ⟶ S`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierA_P8Map =====
section

/-!
# S4-FourierA, part 3a: the map `1 × g : A^1_{S'} ⟶ A^1_S`

* `bcMap K gS g`, `bcMap_fst`, `bcMap_snd`, `bcMap_eq` (against S4-EtOrth `bcbcIso`);
* `bcMap_linP`, `bcMap_ιP`: `1 × g` pulls `g + t·h` back to `g^*g + t·g^*h`; `linP_zero_zero`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

section Map

variable (K : Type) [Field K] {S S' : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) (g : S' ⟶ S)

set_option backward.isDefEq.respectTransparency false in
/-- `1 × g : A^1_{S'} ⟶ A^1_S`. -/
abbrev bcMap : pullback (A1.toSpecK K) (g ≫ gS) ⟶ pullback (A1.toSpecK K) gS :=
  pullback.map _ _ _ _ (𝟙 _) g (𝟙 _) (by simp) (by simp)

set_option backward.isDefEq.respectTransparency false in
theorem bcMap_fst : bcMap K gS g ≫ pullback.fst (A1.toSpecK K) gS = pullback.fst (A1.toSpecK K) (g ≫ gS) := by
  simp [bcMap]

set_option backward.isDefEq.respectTransparency false in
theorem bcMap_snd : bcMap K gS g ≫ pullback.snd (A1.toSpecK K) gS = pullback.snd (A1.toSpecK K) (g ≫ gS) ≫ g := by
  simp [bcMap]

set_option backward.isDefEq.respectTransparency false in
theorem bcMap_eq :
    pullback.fst (pullback.snd (A1.toSpecK K) gS) g =
      (bcbcIso (A1.cpt K) gS g rfl).eX.hom ≫ bcMap K gS g := by
  apply pullback.hom_ext
  · simp [bcMap]
    rw [bcbcIso_eX_fst]
  · simpa [bcMap, bcbcIso_eX_snd_assoc] using
      (pullback.condition (f := pullback.snd (A1.toSpecK K) gS) (g := g))

theorem bcMap_linP (a b : Γ(S, ⊤)) :
    (bcMap K gS g).appTop.hom (linP K gS a b) = linP K (g ≫ gS) (g.appTop.hom a) (g.appTop.hom b) := by
  simp only [linP, liftP, tP, map_add, map_mul]
  rw [← appTop_comp_apply, ← appTop_comp_apply, ← appTop_comp_apply, bcMap_fst, bcMap_snd,
    appTop_comp_apply, appTop_comp_apply]

theorem bcMap_ιP (Fq : Type) [Field Fq] [Algebra Fq K] :
    (bcMap K gS g).appTop.hom.comp (ιP Fq K gS) = ιP Fq K (g ≫ gS) := by
  rw [ιOf_comp, ← Category.assoc, bcMap_snd, Category.assoc]

end Map

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_FourierA_P8Bc =====
section

/-!
# S4-FourierA, part 3b: base change of `R^q pr_!` on `A^1_S`

* **`bcA1Iso`** (NFT-BC shape): for `g : S' ⟶ S` (`S'` noetherian, `g ≫ gS` locally of finite type),
  `g^* R^q pr_! F ≅ R^q pr_! ((1 × g)^* F)` (S4-EtPBC-C3 `bcIsoBC` + `cptTr` along S4-EtOrth `bcbcIso`).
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

/-- **Base change for `A^1_S ⟶ S`**: `g^* R^q pr_! F ≅ R^q pr_! ((1 × g)^* F)`. -/
def bcA1Iso (q : ℕ) (F : EtSh Λ (pullback (A1.toSpecK K) gS)) :
    (pull g Λ).obj (((A1.cptOver K gS).Rshriek Λ q).obj F) ≅
      ((A1.cptOver K (g ≫ gS)).Rshriek Λ q).obj ((pull (bcMap K gS g) Λ).obj F) :=
  bcIsoBC K Λ p l hl m hΛ gS g ((A1.cpt K).baseChange gS) (isTower_bcA1 K gS) q F ≪≫
    ((((A1.cpt K).baseChange gS).baseChange g).Rshriek Λ q).mapIso
      ((pullCongr Λ (bcMap_eq K gS g)).app F ≪≫
        (pullCompIso Λ (bcbcIso (A1.cpt K) gS g rfl).eX.hom (bcMap K gS g)).app F) ≪≫
    ((cptTr (bcbcIso (A1.cpt K) gS g rfl) Λ q).app _).symm ≪≫
      (RamanujanPetersson.EtLeray.pullIdIso Λ S').app _

end Bc

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_FourierA_P8Kun =====
section

/-!
# S4-FourierA, part 6: `R^2 pr_! pr^* L_psi(g) ≅ L_psi(g)` on `A^1_S ⟶ S`

* `freeClosedStalks_Lpsi`: `L_psi(f)` has free stalks of rank one (S4-EtLpsi `stalkIso`);
* `lpsiLiftBox`: `L_psi(g + t·0) ≅ pr_1^* Λ ⊠ L_psi(g)` on `A^1_S`;
* `r2UnitK`: `R^2 (A^1_K ⟶ Spec K)_! Λ ≅ Λ` (S4-EtPBC-C3 `A1.rTrK` + `twTrivL`);
* **`r2LpsiLift`**: `R^2 pr_! L_psi(g + t·0) ≅ L_psi(g)` (S4-EtPBC-C4 `kunRelIso`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C3

section Free

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- `L_psi(f)` has free closed stalks of rank one. -/
theorem freeClosedStalks_Lpsi {X : Scheme.{0}} (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    C4.FreeClosedStalks Λ (Lpsi Fq Λ ψ X ι f) := fun y _ =>
  ⟨Module.Free.of_equiv (stalkIso Fq Λ ψ X ι f (geomPtAt y)).toLinearEquiv.symm,
    Module.Finite.equiv (stalkIso Fq Λ ψ X ι f (geomPtAt y)).toLinearEquiv.symm⟩

end Free

section Box

end Box

section Kun

end Kun

end RamanujanPetersson.FourierA

end

end


