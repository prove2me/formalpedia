-- Prove2me | Definitions.hex_ea.hex_fd.Def_RPLib_FX_FourB_006
-- name    : RPLib_FX_FourB_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T21:55:49.965415+00:00
-- url     : https://prove2.me/theorems/eafdd4eb-bc05-5950-970a-a0d16058d77b
-- title:
--   Fourier inversion on the affine line, library file 006
-- statement:
--   File 006 of the library for Fourier inversion (involutivity of the naive Fourier transform) on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierB_XIn`: S4-FourierB, part 5: the inner integral of Route X (Laumon 1.2.2.1, `x` first)
--   * `S4.Def_RP_FourierB_Coord`: S4-FourierB, part 7: the two total sheaves of Laumon 1.2.2.1 agree up to the swap of `W3`
--   * `S4.Def_RP_FourierB_XTot`: S4-FourierB, part 6: Route X of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
--
--   **Formalization note.** One file of a library formalizing Fourier inversion for the naive Fourier transform of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$ algebraic over $\mathbb F_q$: for a sheaf $G$ on $\mathbb A^1_K$, $\mathrm{NFT}_q(G) = R^q \mathrm{pr}_{2!}(\mathrm{pr}_1^* G \otimes \mathcal L_\psi(xy))$ (`NFT`) and $\overline{\mathrm{NFT}}_q$ (`NFTbar`, kernel $\mathcal L_\psi(-xy)$); the result is $\overline{\mathrm{NFT}}_1(\mathrm{NFT}_1(G)) \cong G$ (`nftInvIsoGeom`, Laumon 1.2.2.1) when $G$ is lisse with free stalks and all breaks at $\infty$ greater than $1$, proved by computing the total integral over $\mathbb A^1 \times \mathbb A^1 \times \mathbb A^1$ in both orders: the orthogonality isomorphism $R^2 \mathrm{pr}_! \mathcal L_\psi(t(x - y)) \cong \Delta_* \Lambda$ (`p8IsoOne`) on one side, base change and the projection formula on the other. It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987); N. M. Katz, Travaux de Laumon, Sém. Bourbaki 691 (1988); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_d8.hex_f2.Def_RPLib_FX_FourB_001
import Definitions.hex_21.hex_f0.Def_RPLib_FX_FourB_002
import Definitions.hex_0c.hex_fc.Def_RPLib_FX_FourB_003
import Definitions.hex_f0.hex_72.Def_RPLib_FX_FourB_004
import Definitions.hex_35.hex_ee.Def_RPLib_FX_FourB_005

/-!
# Fourier inversion on the affine line, library file 006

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
* `S4.Def_RP_FourierB_Coord`: S4-FourierB, part 7: the two total sheaves of Laumon 1.2.2.1 agree up to the swap of `W3`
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

/-- **The Route X inner sheaf** `(1 × pr_T)^*(L_ψ(t·T) ⊗ pr^* G) ⊗ pr^* lBar` on `A^1 × B`. -/
abbrev xInSh (G : EtSh Λ (A1 K)) : EtSh Λ (pullback (A1.toSpecK K) (hX K)) :=
  (pull (bcMap K (A1.toSpecK K) (pullback.fst (A1.toSpecK K) (A1.toSpecK K))) Λ).obj
      (lineSh Fq K Λ ψ 0 (γA K[X] X) G) ⊗
    (pull (pullback.snd (A1.toSpecK K) (hX K)) Λ).obj (lBar Fq K Λ ψ)

/-- **The Route X total sheaf** on `W3 = B ×_{A^1} B`. -/
abbrev FXa (G : EtSh Λ (A1 K)) :
    EtSh Λ (pullback (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) (pullback.snd (A1.toSpecK K) (A1.toSpecK K))) :=
  (pull (eWX K).eX.hom Λ).obj (xInSh Fq K Λ ψ G)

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

/-- The map `W3 ⟶ B` carrying the `lineSh` factor of `FXa`: `(T₂, T₁)` in `fovSh` coordinates. -/
abbrev xMap : pullback (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) ⟶
    pullback (A1.toSpecK K) (A1.toSpecK K) :=
  ((eWX K).eX.hom ≫ bcMap K (A1.toSpecK K) (pullback.fst (A1.toSpecK K) (A1.toSpecK K))) ≫
    (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom

/-- The map `W3 ⟶ A^1 × B` carrying `swap^* FY`. -/
abbrev yMap : pullback (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) ⟶
    pullback (A1.toSpecK K) (hY K) :=
  (pullbackSymmetry (pullback.snd (A1.toSpecK K) (A1.toSpecK K))
    (pullback.snd (A1.toSpecK K) (A1.toSpecK K))).hom ≫ (eW K).eX.hom

theorem xMap_snd : xMap K ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K) =
    w3b1 K ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K) := by
  rw [Category.assoc, pullbackSymmetry_hom_comp_snd, Category.assoc, bcMap_fst, bcbcIso_eX_fst]

theorem xMap_fst : xMap K ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K) =
    w3b2 K ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K) := by
  rw [Category.assoc, pullbackSymmetry_hom_comp_fst, Category.assoc, bcMap_snd, ← Category.assoc,
    bcbcIso_eX_snd]

theorem xMap_snd_assoc {Z : Scheme.{0}} (h : A1 K ⟶ Z) : xMap K ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K) ≫ h =
    w3b1 K ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K) ≫ h := by
  rw [← Category.assoc, xMap_snd, Category.assoc]

theorem yMap_sndY : yMap K ≫ pullback.snd (A1.toSpecK K) (hY K) = w3b1 K := by
  rw [Category.assoc, bcbcIso_eX_snd, pullbackSymmetry_hom_comp_snd]

theorem yMap_sndY_assoc {Z : Scheme.{0}} (h : pullback (A1.toSpecK K) (A1.toSpecK K) ⟶ Z) :
    yMap K ≫ pullback.snd (A1.toSpecK K) (hY K) ≫ h = w3b1 K ≫ h := by
  rw [← Category.assoc, yMap_sndY]

theorem yMap_fstY : yMap K ≫ pullback.fst (A1.toSpecK K) (hY K) =
    w3b2 K ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K) := by
  rw [Category.assoc, bcbcIso_eX_fst, ← Category.assoc, pullbackSymmetry_hom_comp_fst]

end Maps

section Ring

variable (Fq : Type) [Field Fq] (K : Type) [Field K] [Algebra Fq K]

theorem xMap_ι : (xMap K).appTop.hom.comp (ιP Fq K (A1.toSpecK K)) = ιW Fq K := by
  rw [ιOf_comp, xMap_snd_assoc]

theorem yMap_ι : (yMap K).appTop.hom.comp (ιP Fq K (hY K)) = ιW Fq K := by
  rw [ιOf_comp, yMap_sndY_assoc, hY, ← pullback.condition]

/-- The `L_ψ` exponent of the `lineSh` factor of `FXa`: `T₂·T₁`. -/
abbrev xLin : Γ(pullback (pullback.snd (A1.toSpecK K) (A1.toSpecK K))
    (pullback.snd (A1.toSpecK K) (A1.toSpecK K)), ⊤) :=
  (xMap K).appTop.hom (linP K (A1.toSpecK K) 0 (γA K[X] X))

/-- `T₂·T₁ + (-s·T₂) = T₂·(T₁ - s)`. -/
theorem xLin_add_barLin : xLin K + barLin K = (yMap K).appTop.hom (linP K (hY K) 0 (hD K)) := by
  simp only [xLin, barLin, linP, liftP, tP, hD, map_zero, zero_add, map_mul, map_neg, map_sub,
    ← appTop_comp_apply, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd, xMap_fst, xMap_snd,
    yMap_fstY, yMap_sndY_assoc, w3b_snd]
  ring

end Ring

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

/-- `FXa G ≅ (L_ψ(T₂·T₁) ⊗ T₁^* G) ⊗ L_ψ(-s·T₂)`. -/
def fxaIso (G : EtSh Λ (A1 K)) :
    FXa Fq K Λ ψ G ≅ (Lpsi Fq Λ ψ _ (ιW Fq K) (xLin K) ⊗
      (pull (w3b1 K ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ).obj G) ⊗ Lpsi Fq Λ ψ _ (ιW Fq K) (barLin K) :=
  pullTensIsoGen Λ (eWX K).eX.hom _ _ ≪≫
    tensorIso
      ((pullCompIso Λ (eWX K).eX.hom (bcMap K (A1.toSpecK K) (pullback.fst (A1.toSpecK K) (A1.toSpecK K)))).symm.app _ ≪≫
        (pullCompIso Λ ((eWX K).eX.hom ≫ bcMap K (A1.toSpecK K) (pullback.fst (A1.toSpecK K) (A1.toSpecK K)))
          (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom).symm.app _ ≪≫
        pullTensIsoGen Λ (xMap K) _ _ ≪≫
        tensorIso (pullLpsiIso Fq Λ ψ (xMap K) _ _ ≪≫ lpsiCongr Fq Λ ψ (xMap_ι Fq K) rfl)
          ((pullCompIso Λ (xMap K) (pullback.snd (A1.toSpecK K) (A1.toSpecK K))).symm.app G ≪≫
            (pullCongr Λ (xMap_snd K)).app G))
      ((pullCompIso Λ (eWX K).eX.hom (pullback.snd (A1.toSpecK K) (hX K))).symm.app _ ≪≫
        (pullCongr Λ (eWX_snd K)).app _ ≪≫ pullLpsiIso Fq Λ ψ (w3b2 K) _ _ ≪≫ lpsiCongr Fq Λ ψ (bar_ι Fq K) rfl)

/-- `swap^* FY G ≅ L_ψ(T₂·T₁ + (-s·T₂)) ⊗ T₁^* G`. -/
def fyIso (G : EtSh Λ (A1 K)) :
    (pull (pullbackSymmetry (pullback.snd (A1.toSpecK K) (A1.toSpecK K))
      (pullback.snd (A1.toSpecK K) (A1.toSpecK K))).hom Λ).obj (FY Fq K Λ ψ G) ≅
      Lpsi Fq Λ ψ _ (ιW Fq K) (xLin K + barLin K) ⊗
        (pull (w3b1 K ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ).obj G :=
  (pullCompIso Λ (pullbackSymmetry (pullback.snd (A1.toSpecK K) (A1.toSpecK K))
      (pullback.snd (A1.toSpecK K) (A1.toSpecK K))).hom (eW K).eX.hom).symm.app _ ≪≫
    pullTensIsoGen Λ (yMap K) _ _ ≪≫
    tensorIso (pullLpsiIso Fq Λ ψ (yMap K) _ _ ≪≫ lpsiCongr Fq Λ ψ (yMap_ι Fq K) (xLin_add_barLin K).symm)
      ((pullCompIso Λ (yMap K) (pullback.snd (A1.toSpecK K) (hY K))).symm.app _ ≪≫
        (pullCongr Λ (yMap_sndY K)).app _ ≪≫
        (pullCompIso Λ (w3b1 K) (pullback.fst (A1.toSpecK K) (A1.toSpecK K))).symm.app G)

/-- **The coordinate change of Laumon 1.2.2.1**: `FXa G ≅ swap^*(FY G)` on `W3`. -/
def xyCoordIso (G : EtSh Λ (A1 K)) :
    FXa Fq K Λ ψ G ≅ (pull (pullbackSymmetry (pullback.snd (A1.toSpecK K) (A1.toSpecK K))
      (pullback.snd (A1.toSpecK K) (A1.toSpecK K))).hom Λ).obj (FY Fq K Λ ψ G) :=
  fxaIso Fq K Λ ψ G ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (tensSwap _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (sumIso Fq Λ ψ _ (ιW Fq K) (xLin K) (barLin K)).symm _ ≪≫ (fyIso Fq K Λ ψ G).symm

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

/-- The inner `R^q` of the relative Leray is `R^q pr_!(xInSh G)`. -/
def xInRel (G : EtSh Λ (A1 K)) (q : ℕ) :
    (((cE K).baseChange (pullback.snd (A1.toSpecK K) (A1.toSpecK K))).Rshriek Λ q).obj (FXa Fq K Λ ψ G) ≅
      ((A1.cptOver K (hX K)).Rshriek Λ q).obj (xInSh Fq K Λ ψ G) :=
  ((cptTr (eWX K) Λ q).app _).symm ≪≫ (pullIdIso Λ _).app _

end RamanujanPetersson.FourierB

end

end


