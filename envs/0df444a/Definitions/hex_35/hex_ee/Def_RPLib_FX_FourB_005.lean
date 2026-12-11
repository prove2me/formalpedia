-- Prove2me | Definitions.hex_35.hex_ee.Def_RPLib_FX_FourB_005
-- name    : RPLib_FX_FourB_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T21:53:16.042325+00:00
-- url     : https://prove2.me/theorems/35ee7760-e1b8-5c37-bcd0-0c595e298676
-- title:
--   Fourier inversion on the affine line, library file 005
-- statement:
--   File 005 of the library for Fourier inversion (involutivity of the naive Fourier transform) on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierB_Diag`: S4-FourierB, part 2: the diagonal of `A^1 × A^1` as the zero locus of `T - s`
--   * `S4.Def_RP_FourierB_YIn`: S4-FourierB, part 3: the inner integral of Route Y (Laumon 1.2.2.1, `y` first)
--   * `S4.Def_RP_FourierA_P8Kun`: S4-FourierA, part 6: `R^2 pr_! pr^* L_psi(g) ≅ L_psi(g)` on `A^1_S ⟶ S`
--   * `S4.Def_RP_FourierB_YTot`: S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
--
--   **Formalization note.** One file of a library formalizing Fourier inversion for the naive Fourier transform of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$ algebraic over $\mathbb F_q$: for a sheaf $G$ on $\mathbb A^1_K$, $\mathrm{NFT}_q(G) = R^q \mathrm{pr}_{2!}(\mathrm{pr}_1^* G \otimes \mathcal L_\psi(xy))$ (`NFT`) and $\overline{\mathrm{NFT}}_q$ (`NFTbar`, kernel $\mathcal L_\psi(-xy)$); the result is $\overline{\mathrm{NFT}}_1(\mathrm{NFT}_1(G)) \cong G$ (`nftInvIsoGeom`, Laumon 1.2.2.1) when $G$ is lisse with free stalks and all breaks at $\infty$ greater than $1$, proved by computing the total integral over $\mathbb A^1 \times \mathbb A^1 \times \mathbb A^1$ in both orders: the orthogonality isomorphism $R^2 \mathrm{pr}_! \mathcal L_\psi(t(x - y)) \cong \Delta_* \Lambda$ (`p8IsoOne`) on one side, base change and the projection formula on the other. It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987); N. M. Katz, Travaux de Laumon, Sém. Bourbaki 691 (1988); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_e7.hex_6b.Def_RPLib_FX_EtPBCC4_007
import Definitions.hex_b9.hex_3e.Def_RPLib_FX_Lisse2D_019

/-!
# Fourier inversion on the affine line, library file 005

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

* `S4.Def_RP_FourierB_Diag`: S4-FourierB, part 2: the diagonal of `A^1 × A^1` as the zero locus of `T - s`
* `S4.Def_RP_FourierB_YIn`: S4-FourierB, part 3: the inner integral of Route Y (Laumon 1.2.2.1, `y` first)
* `S4.Def_RP_FourierA_P8Kun`: S4-FourierA, part 6: `R^2 pr_! pr^* L_psi(g) ≅ L_psi(g)` on `A^1_S ⟶ S`
* `S4.Def_RP_FourierB_YTot`: S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierB_Diag =====
section

/-!
# S4-FourierB, part 2: the diagonal of `A^1 × A^1` as the zero locus of `T - s`

On `B := A^1 ×_K A^1` (`T` = first factor, `s` = second factor):
* `diagA` : the diagonal `A^1 ⟶ B` (a closed immersion);
* `hD` : the function `T - s`;
* **`diagA_appTop_hD`**: `Δ^*(T - s) = 0`;
* **`mem_basicOpen_hD`**: every point off the diagonal lies in `D(T - s)`;
* `freeClosedStalks_pull`: free closed stalks pull back along maps of finite type `K`-schemes.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Polynomial

noncomputable section

namespace RamanujanPetersson.FourierB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4

section Diag

variable (K : Type) [Field K]

/-- The diagonal `A^1 ⟶ A^1 ×_K A^1`. -/
abbrev diagA : A1 K ⟶ pullback (A1.toSpecK K) (A1.toSpecK K) := pullback.diagonal (A1.toSpecK K)

instance isClosedImmersion_diagA : IsClosedImmersion (diagA K) := inferInstance

/-- The function `T - s` on `A^1 ×_K A^1`. -/
def hD : Γ(pullback (A1.toSpecK K) (A1.toSpecK K), ⊤) :=
  (pullback.fst (A1.toSpecK K) (A1.toSpecK K)).appTop.hom (γA K[X] X) -
    (pullback.snd (A1.toSpecK K) (A1.toSpecK K)).appTop.hom (γA K[X] X)

theorem diagA_fst : diagA K ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K) = 𝟙 (A1 K) :=
  pullback.diagonal_fst _

theorem diagA_snd : diagA K ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K) = 𝟙 (A1 K) :=
  pullback.diagonal_snd _

theorem diagA_appTop_hD : (diagA K).appTop.hom (hD K) = 0 := by
  rw [hD, map_sub, ← appTop_comp_apply, ← appTop_comp_apply, diagA_fst, diagA_snd, sub_self]

theorem isUnit_of_ne_zero_specΩ {Ω : Type} [Field Ω] (c : Γ(Spec (CommRingCat.of Ω), ⊤)) (hc : c ≠ 0) :
    IsUnit c := by
  let e := Scheme.ΓSpecIso (CommRingCat.of Ω)
  have h1 : e.hom.hom c ≠ 0 := fun h2 => hc (by rw [← e.hom_inv_id_apply c, h2, map_zero])
  have h2 : IsUnit (e.inv.hom (e.hom.hom c)) := (IsUnit.mk0 _ h1).map e.inv.hom
  rwa [e.hom_inv_id_apply] at h2

/-- Two points `Spec Ω ⟶ A^1 ×_K A^1` with `T - s ↦ 0` have equal coordinates. -/
theorem fst_eq_snd_of_hD {Ω : Type} [Field Ω] (t : Spec (CommRingCat.of Ω) ⟶ pullback (A1.toSpecK K) (A1.toSpecK K))
    (h0 : t.appTop.hom (hD K) = 0) :
    t ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K) = t ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K) := by
  apply ext_of_isAffine
  have key : ((t ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K)).appTop.hom).comp (γA K[X]) =
      ((t ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K)).appTop.hom).comp (γA K[X]) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, appTop_comp_apply, fst_const_eq_snd]
    · simp only [RingHom.comp_apply, appTop_comp_apply]
      rw [← sub_eq_zero, ← map_sub]
      exact h0
  ext y
  obtain ⟨p, rfl⟩ : ∃ p, γA K[X] p = y :=
    ⟨(Scheme.ΓSpecIso (CommRingCat.of K[X])).hom.hom y, (Scheme.ΓSpecIso _).hom_inv_id_apply y⟩
  exact congrArg (fun φ => φ p) key

/-- **Points off the diagonal lie in `D(T - s)`**. -/
theorem mem_basicOpen_hD (x : ↥(pullback (A1.toSpecK K) (A1.toSpecK K))) (hx : x ∉ Set.range (diagA K)) :
    x ∈ (pullback (A1.toSpecK K) (A1.toSpecK K)).basicOpen (hD K) := by
  by_contra hxb
  apply hx
  have h0 : (geomPtAt x).pt.appTop.hom (hD K) = 0 := by
    by_contra hne
    have hmem : (default : Spec (CommRingCat.of (geomPtAt x).Ω)) ∈
        (geomPtAt x).pt ⁻¹ᵁ (pullback (A1.toSpecK K) (A1.toSpecK K)).basicOpen (hD K) := by
      rw [Scheme.preimage_basicOpen_top, Scheme.mem_basicOpen_top]
      exact (isUnit_of_ne_zero_specΩ _ hne).map _
    have e1 : (geomPtAt x).pt default = x := center_geomPtAt x
    exact hxb (e1 ▸ hmem)
  have hpt := fst_eq_snd_of_hD K (geomPtAt x).pt h0
  have hfac : (geomPtAt x).pt = ((geomPtAt x).pt ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K)) ≫ diagA K := by
    apply pullback.hom_ext
    · rw [Category.assoc, diagA_fst, Category.comp_id]
    · rw [Category.assoc, diagA_snd, Category.comp_id, hpt]
  refine ⟨((geomPtAt x).pt ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K)) default, ?_⟩
  have e1 : (geomPtAt x).pt default = x := center_geomPtAt x
  have e2 : (geomPtAt x).pt default =
      (diagA K) (((geomPtAt x).pt ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K)) default) := by
    conv_lhs => rw [hfac]
    rfl
  rw [← e2, e1]

end Diag

section FreePull

variable {Λ : Type} [CommRing Λ] {K : Type} [Field K] [IsAlgClosed K] {X S : Scheme.{0}}
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (k : X ⟶ S) [LocallyOfFiniteType (k ≫ gS)]

include gS in
/-- Free closed stalks pull back along maps of finite type `K`-schemes. -/
theorem freeClosedStalks_pull {L : EtSh Λ S} (hL : FreeClosedStalks Λ L) : FreeClosedStalks Λ ((pull k Λ).obj L) :=
  fun y hy => by
    obtain ⟨h1, h2⟩ := hL (k y) (isClosed_image_closed gS k y hy)
    exact ⟨Module.Free.of_equiv (stalkPullClosedIso Λ gS k y hy L).toLinearEquiv.symm,
      Module.Finite.equiv (stalkPullClosedIso Λ gS k y hy L).toLinearEquiv.symm⟩

end FreePull

end RamanujanPetersson.FourierB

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtLeray

instance isNoetherian_A1A1 (K : Type) [Field K] : IsNoetherian (pullback (A1.toSpecK K) (A1.toSpecK K)) :=
  { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }

/-- The structure map of `B = A^1 ×_K A^1` through the second factor. -/
abbrev hY (K : Type) [Field K] : pullback (A1.toSpecK K) (A1.toSpecK K) ⟶ Spec (CommRingCat.of K) :=
  pullback.snd (A1.toSpecK K) (A1.toSpecK K) ≫ A1.toSpecK K

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- **The Route Y inner sheaf** `L_ψ(t·(T - s)) ⊗ pr^*(pr_T^* G)` on `A^1 × B`. -/
abbrev yInSh (G : EtSh Λ (A1 K)) : EtSh Λ (pullback (A1.toSpecK K) (hY K)) :=
  fovSh Fq K Λ ψ (hY K) 0 (hD K) ((pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ).obj G)

include p l hl m hΛ in
/-- The projection formula for the inner integral. -/
def yInProj (G : EtSh Λ (A1 K)) (hGf : FreeClosedStalks Λ G) (q : ℕ) :
    ((A1.cptOver K (hY K)).Rshriek Λ q).obj (yInSh Fq K Λ ψ G) ≅
      ((A1.cptOver K (hY K)).Rshriek Λ q).obj (Lpsi Fq Λ ψ _ (ιP Fq K (hY K)) (linP K (hY K) 0 (hD K))) ⊗
        (pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ).obj G :=
  have hL : FreeClosedStalks Λ ((pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ).obj G) :=
    freeClosedStalks_pull (A1.toSpecK K) (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) hGf
  haveI := tensorRight_preservesHomology (hY K) (flatClosedStalks_of_free hL)
  haveI := tensorRight_preservesHomology ((A1.cptOver K (hY K)).fbar ≫ hY K)
    (flatClosedStalks_pull Λ (hY K) (A1.cptOver K (hY K)).fbar (flatClosedStalks_of_free hL))
  haveI := tensorRight_preservesMono ((A1.cptOver K (hY K)).fbar ≫ hY K)
    (flatClosedStalks_pull Λ (hY K) (A1.cptOver K (hY K)).fbar (flatClosedStalks_of_free hL))
  (projIso K Λ p l hl m hΛ (hY K) (A1.cptOver K (hY K)) (isTower_bcA1 K (hY K)) _ hL q _).symm

end RamanujanPetersson.FourierB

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

end Free

section Box

end Box

section Kun

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

instance loft_comp_id : LocallyOfFiniteType (gS ≫ 𝟙 (Spec (CommRingCat.of K))) := by
  rw [Category.comp_id]
  infer_instance

end Kun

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

/-- `W3 = B ×_{A^1} B ≅ A^1 × B` (first `T` integrated over the second copy of `B`). -/
abbrev eW (K : Type) [Field K] :=
  (bcbcIso (A1.cpt K) (A1.toSpecK K) (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) (h := hY K) rfl)

/-- **The Route Y total sheaf** on `W3`. -/
abbrev FY (G : EtSh Λ (A1 K)) :
    EtSh Λ (pullback (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) (pullback.snd (A1.toSpecK K) (A1.toSpecK K))) :=
  (pull (eW K).eX.hom Λ).obj (yInSh Fq K Λ ψ G)

end RamanujanPetersson.FourierB

end

end


