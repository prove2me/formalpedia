-- Prove2me | Definitions.hex_c3.hex_f5.Def_RPLib_FX_EtArtinVan_022
-- name    : RPLib_FX_EtArtinVan_022
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:40:17.250591+00:00
-- url     : https://prove2.me/theorems/c3f5e994-23f0-5c7e-8884-e69df5afed48
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 022
-- statement:
--   File 022 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
--   * `S4.Def_RP_EtCompact_GlobQ`: S4-EtCompact, part 54: the global Kummer section at a closed point (F7c of plan v5)
--   * `S4.Def_RP_EtCompact_PtCd`: S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)
--   * `S4.Def_RP_EtCompact_R2Gen`: S4-EtCompact, A4: `R²g_* = 0` out of a `C₁` field point (hypothesis `hR` of `R1Gen.H_push_gen_eq_zero`)
--   * `S4.Def_RP_EtCompact_CechFin`: S4-EtCompact: sheaves supported on closed points are Cech-exact (O8c (B), file C6d)
--   * `S4.Def_RP_EtCompact_R1Gen`: S4-EtCompact, B1: `R¹g_* N` has vanishing generic stalk, hence no higher cohomology on a curve
--   * `S4.Def_RP_EtArtinVan_GlobL`: S4-EtArtinVan, DED-GLS part 2: the global Kummer section, good wherever `π` is locally a `d`-th power
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_fa.hex_6c.Def_RPLib_FX_EtArtinVan_020
import Definitions.hex_b3.hex_2e.Def_RPLib_FX_EtArtinVan_021

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 022

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
* `S4.Def_RP_EtCompact_GlobQ`: S4-EtCompact, part 54: the global Kummer section at a closed point (F7c of plan v5)
* `S4.Def_RP_EtCompact_PtCd`: S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)
* `S4.Def_RP_EtCompact_R2Gen`: S4-EtCompact, A4: `R²g_* = 0` out of a `C₁` field point (hypothesis `hR` of `R1Gen.H_push_gen_eq_zero`)
* `S4.Def_RP_EtCompact_CechFin`: S4-EtCompact: sheaves supported on closed points are Cech-exact (O8c (B), file C6d)
* `S4.Def_RP_EtCompact_R1Gen`: S4-EtCompact, B1: `R¹g_* N` has vanishing generic stalk, hence no higher cohomology on a curve
* `S4.Def_RP_EtArtinVan_GlobL`: S4-EtArtinVan, DED-GLS part 2: the global Kummer section, good wherever `π` is locally a `d`-th power
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_EssSurj =====
section

/-!
# S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations

`A` is a noetherian integrally closed domain with fraction field `K`, `η` the generic point of `Spec A`.
* `full`: every Galois-equivariant map of generic stalks `F_η̄ → G_η̄` (`G` lisse) is the stalk of a sheaf map;
* `fibRep`: the Galois action on the generic stalk of a lisse `F` factors through `π₁ = Pi1 A K`, with open kernel
  (`isOpen_ker_fibRep`);
* `nonempty_iso_of_stalk`: lisse sheaves with equivariantly isomorphic generic stalks are isomorphic;
* **`essSurj`**: every lisse `F` is isomorphic to the sheaf `F_V` of its fibre representation `V = F_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.EssSurj

open GenBr TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

section Full

end Full

section Rep

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

/-- **Essential surjectivity (O10f)**: every lisse sheaf `F` on `Spec A` is isomorphic to the sheaf `F_V` of a
representation of a finite unramified Galois group `Gal(L/K)` on `V = F_η̄` inflating to the fibre
representation of `F`. -/
theorem essSurj (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : IsLisse Λ F) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
      (ρ : Representation Λ (coverOf A K L hL).G (stalk Λ F (genPt A))),
      piRep L hL Λ ρ = fibRep A K F hF ∧ Nonempty (F ≅ FV (coverOf A K L hL) Λ ρ) := by
  have : Module.Finite Λ (stalk Λ F (genPt A)) := hF.finite_stalkF _
  obtain ⟨L, hL, ρ, hρ, hlis, e, he⟩ :=
    exists_lisse_of_rep A K Λ (fibRep A K F hF) (isOpen_ker_fibRep A K F hF)
  have he' : ∀ (σ : Gal (genPt A)) (w : stalk Λ (FV (coverOf A K L hL) Λ ρ) (genPt A)),
      e.hom.hom (galRep Λ (FV (coverOf A K L hL) Λ ρ) (genPt A) σ w) =
        galRep Λ F (genPt A) σ (e.hom.hom w) := fun σ w =>
    (he σ w).trans (LinearMap.congr_fun (fibRep_genToPi1 A K F hF σ) _)
  obtain ⟨E⟩ := nonempty_iso_of_stalk A hlis hF e he'
  exact ⟨L, hL, ρ, hρ, ⟨E.symm⟩⟩

end Rep

end RamanujanPetersson.EtSheaves.EssSurj

end

end

-- ===== S4.Def_RP_EtCompact_GlobQ =====
section

/-!
# S4-EtCompact, part 54: the global Kummer section at a closed point (F7c of plan v5)

`A` a domain, `g = gen A`, `Ω = κ(η)^sep`, `ι : Ns ⟶ I`, `p : I ⟶ Q` on `Spec κ(η)` with `ι ≫ p = 0`, exact on
stalks, `I` injective, `Gal` trivial on `Ns_x̄`, `d • Ns_x̄ = 0`, `d` a unit of `A`, `ζ ∈ Ω` a primitive `d`-th root
fixed by `Gal`. For `π ≠ 0` in `A` and `r ∈ Ns_x̄`:

* `ϖ ^ d = π`, the character `σ ↦ (dlog(σϖ/ϖ)).val • r` (additive, open kernel), its twist lift `m ∈ I_x̄`;
* `alpha y₀ : Λ_Y ⟶ Q` (stalk `1 ↦ y₀` for a fixed `y₀`), `aMap y₀ := uC g ≫ g_* alpha : Λ_{Spec A} ⟶ g_* Q`;
* **`exists_globQ`**: a global `a : Λ ⟶ g_* Q` whose germs are all `p m`, and `a ≫ c` vanishes near every point of
  `D(π)` for every `c` killing `g_* p` (local triviality over `A[1/π]` with the unit `π`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GlobQ

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.Kummer
  RamanujanPetersson.EtCompact.LT

section Char

end Char

variable (A : Type) [CommRing A] [IsDomain A]

section Alpha

variable {Λ : Type} [CommRing Λ] {Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))}

theorem germ_aMap (y₀ : stalk Λ Q (x0 A)) (hy : ∀ σ, galRep Λ Q (x0 A) σ y₀ = y₀) (V : (Spec (CommRingCat.of A)).Etale)
    (b : (geomPtAt (x0 A)).point.fiber.obj ((etPull (gen A)).obj V)) :
    ((geomPtAt (x0 A)).point.toPresheafFiber _ b Q.obj).hom (Supp.sc (aMap A y₀ hy) V) = y₀ := by
  rw [sc_aMap]
  exact (Supp.stalk_sc (alpha A y₀ hy) (x0 A) _ b).symm.trans (alpha_stalk A y₀ hy)

end Alpha

section Main

end Main

end RamanujanPetersson.EtCompact.GlobQ

end

end

-- ===== S4.Def_RP_EtCompact_PtCd =====
section

/-!
# S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)

`X ≅ Spec κ(x0)` (`IsIso (X.fromSpecResidueField x0)`), `G = Gal x0`.

* `PtH2 x0 F`: every locally constant 2-cocycle of `G` in `F_x̄` is the coboundary of a locally constant cochain;
* `coboundary_of_coker`: if `PtH2 x0 F`, every locally constant 1-cocycle in `(I/F)_x̄` (`F ↪ I` injective) is a
  coboundary (lift it to `I_x̄`, correct the lift by a cochain in `F_x̄`, use `coboundary_of_injective`);
* `h1_coker_eq_zero`: then `H¹(X, I/F) = 0` (an extension of `Λ_X` by `I/F` splits on stalks, hence as sheaves);
* **`pt_H_eq_zero`**: if `PtH2 x0 F` for all `F`, then `H^(n+2)(X, F) = 0` (dimension shifting);
* **`pt_H_eq_zero_of_hypL`**: the same when `Gal x0` satisfies `HypL ℓ` and `ℓ^k = 0` in `Λ` (`h2_lcCob`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Topology

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne

universe u

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] {Λ : Type u} [CommRing Λ]

/-- **`H^(n+2)(X, F) = 0`** on `X ≅ Spec κ(x0)` when `H²(Gal x0, -)` vanishes on all stalks. -/
theorem pt_H_eq_zero (hF : ∀ F : EtSh Λ X, PtH2 x0 F) (n : ℕ) (F : EtSh Λ X) (e : H Λ F (n + 2)) : e = 0 :=
  ext_eq_zero_of_coker (unitSh Λ X) (fun F e => h1_coker_eq_zero x0 F (hF F) e) n F e

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_R2Gen =====
section

/-!
# S4-EtCompact, A4: `R²g_* = 0` out of a `C₁` field point (hypothesis `hR` of `R1Gen.H_push_gen_eq_zero`)

`Y ≅ Spec κ(y0)`, `g : Y ⟶ Z` any morphism, `HypL ℓ (Gal y0)`, `ℓ^k = 0` in `Λ`.

* `exists_open_stab`, `stab`, `stab_isOpen`: stabilisers of fibre points are open subgroups of `Gal y0`;
* **`app_surjective`**: `I(W) → (I/Qt M)(W)` is surjective for every étale `W → Y` (lift the germs with
  `PtSub.lift_fixed_sub` + `PtSub.coboundary_of_coker_sub` for `H = stab a`, glue with
  `GalLift.exists_lift_of_fixed`), i.e. `H¹(W, Qt M) = 0`;
* **`isZero_R1_qt`**: `R¹g_*(Qt M) = 0` (`≅ R²g_* M`): `g_*` of `I → I/Qt M` is surjective on sections;
* **`isZero_R1_qt_of_C1`**: the same at `Spec κ(y)` for a `C₁` residue field with a primitive `ℓ`-th root of 1.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Topology

noncomputable section

namespace RamanujanPetersson.EtCompact.R2Gen

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact RamanujanPetersson.Tsen

universe u

section Stab

end Stab

section Field

variable {Y : Scheme.{u}} (y0 : Y) [IsIso (Y.fromSpecResidueField y0)] {Λ : Type u} [CommRing Λ]

/-- **`H¹(W, Qt M) = 0` for every étale `W` over a field point**: `I(W) → (I/Qt M)(W)` is surjective. -/
theorem app_surjective (l : ℕ) [Fact l.Prime] (hL : HypL l (Gal y0)) (k : ℕ) (hΛ : ((l ^ k : ℕ) : Λ) = 0)
    (M : EtSh Λ Y) (W : Y.Etale) :
    Function.Surjective ((cokernel.π (Injective.ι (Qt Λ M))).hom.app (op W)).hom := by
  intro q
  refine GalLift.exists_lift_of_fixed y0 (cokernel.π (Injective.ι (Qt Λ M))) W q fun a => ?_
  have hH := stab_isOpen y0 W a
  obtain ⟨m, hm, hmπ⟩ := PtSub.lift_fixed_sub y0 (Qt Λ M) (stab y0 W a)
    (fun c hc hcl => PtSub.coboundary_of_coker_sub y0 M (stab y0 W a) hH
      (PtSub.ptH2Sub_of_hypL y0 l hL k hΛ _ hH M) hc hcl)
    (((geomPtAt y0).point.toPresheafFiber W a (cokernel (Injective.ι (Qt Λ M))).obj).hom q)
    (fun s hs => by
      rw [← galRep_germ Λ _ y0 s W a q, show (galAct y0 s).app W a = a from hs])
  exact ⟨m, fun σ hσ => hm σ hσ, hmπ⟩

end Field

end RamanujanPetersson.EtCompact.R2Gen

end

end

-- ===== S4.Def_RP_EtCompact_CechFin =====
section

/-!
# S4-EtCompact: sheaves supported on closed points are Cech-exact (O8c (B), file C6d)

Hypotheses: `Y` locally noetherian, the stalks of `F` vanish at non-closed points (`hF`), `Gal y` is trivial at
closed points (`hG`).
* **`cechExact_of_closed`**: `F` is Cech-exact. A Cech cocycle `c` has finite support over a finite set `Z` of closed
  points; for `y ∈ Z`, `ux y c` is a cocycle of the (exact) Cech complex of the skyscraper `ȳ_* F_ȳ`, hence a
  coboundary `d b'_y`; `b'_y = ux y b_y` with `b_y` supported over `y` (`exists_ux_eq`), and `d (∑ b_y) = c` since
  both sides have the same image under every `ux y` (`eq_of_ux`).
* **`H_eq_zero_of_closed`**: on affine `Y` such sheaves have no higher cohomology (Cartan's lemma).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace AlgebraicTopology Simplicial
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

/-- **On affine `Y`, sheaves supported on closed points (trivial Galois groups there) have no higher
cohomology.** -/
theorem H_eq_zero_of_closed [IsAffine Y] [IsLocallyNoetherian Y]
    (hF : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → IsZero (Mx F y))
    (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y)) (n : ℕ) (e : H Λ F (n + 1)) : e = 0 :=
  H_eq_zero_of_cechExact n F (cechExact_of_closed F hF hG) e

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_R1Gen =====
section

/-!
# S4-EtCompact, B1: `R¹g_* N` has vanishing generic stalk, hence no higher cohomology on a curve

`A` a noetherian integrally closed domain of dimension `≤ 1`, `g = gen A : Spec κ(η) ⟶ Spec A`.

* **`isZero_R1_gen`**: the stalk of `R¹g_* N` at `η` vanishes (`GenStalk.epi_push` + `GPtIso.isZero_stalk_cokernel`);
* `eq_genPt`: the only non-closed point of `Spec A` is `η`; `hF_R1`;
* **`H_R1_eq_zero`**: `H^(n+1)(Spec A, R¹g_* N) = 0` when the closed points have trivial Galois groups
  (`Cech.H_eq_zero_of_closed`);
* **`H_push_gen_eq_zero`**: `H^(n+3)(Spec A, g_* N) = 0` given `H²(η, -) = 0` and `R²g_* = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.R1Gen

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac

variable {A : Type} [CommRing A] [IsDomain A] {Λ : Type} [CommRing Λ]

/-- **B1**: the generic stalk of `R¹g_* N` vanishes. -/
theorem isZero_R1_gen [IsIntegrallyClosed A]
    (N : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) :
    IsZero (stalk Λ (R1 (gen A) Λ N) (GenBr.genPt A)) :=
  GPtIso.isZero_stalk_cokernel _ (GenStalk.epi_push (cokernel.π (Injective.ι N)))

end RamanujanPetersson.EtCompact.R1Gen

end

end

-- ===== S4.Def_RP_EtArtinVan_GlobL =====
section

/-!
# S4-EtArtinVan, DED-GLS part 2: the global Kummer section, good wherever `π` is locally a `d`-th power

**`exists_globQ'`**: `GlobQ.exists_globQ` with the stronger goodness statement: `a ≫ c` vanishes near every point
`y` at which `π` is a unit times a `d`-th power (`LocPow d y π`), not only on `D(π)`. Local triviality over
`A[1/(s w)]` with the unit `w / s ^ n` and its root `ϖ / t`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.Kummer RamanujanPetersson.EtCompact.LT RamanujanPetersson.EtCompact.GlobQ

variable {A : Type} [CommRing A] [IsDomain A] {Λ : Type} [CommRing Λ]
  {Ns I Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))} (ι : Ns ⟶ I) (p : I ⟶ Q)

/-- **The global Kummer section at `π`**, good wherever `π` is locally a unit times a `d`-th power. -/
theorem exists_globQ' (hex : ∀ y, (((geomPtAt (x0 A)).stalkF Λ).map p).hom y = 0 →
      ∃ x, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom x = y)
    (hN : ∀ (σ : Gal (x0 A)) (v : stalk Λ Ns (x0 A)), galRep Λ Ns (x0 A) σ v = v)
    [Injective I] [Mono ι] (hιp : ι ≫ p = 0)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (hζG : ∀ σ : Gal (x0 A), σ ζ = ζ) (hd : ∀ v : stalk Λ Ns (x0 A), d • v = 0)
    (π : A) (hπ : π ≠ 0) (r : stalk Λ Ns (x0 A)) :
    ∃ (ϖ : SeparableClosure (κ0 A)) (m : stalk Λ I (x0 A))
      (a : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push (gen A) Λ).obj Q),
      ϖ ^ d = algebraMap A (SeparableClosure (κ0 A)) π ∧
      (∀ σ : Gal (x0 A), galRep Λ I (x0 A) σ m - m =
        (((geomPtAt (x0 A)).stalkF Λ).map ι).hom ((dlog hζ (σ ϖ / ϖ)).val • r)) ∧
      (∀ (V : (Spec (CommRingCat.of A)).Etale) (b : (geomPtAt (x0 A)).point.fiber.obj ((etPull (gen A)).obj V)),
        ((geomPtAt (x0 A)).point.toPresheafFiber _ b Q.obj).hom (Supp.sc a V) =
          (((geomPtAt (x0 A)).stalkF Λ).map p).hom m) ∧
      ∀ {C : EtSh Λ (Spec (CommRingCat.of A))} (c : (push (gen A) Λ).obj Q ⟶ C), (push (gen A) Λ).map p ≫ c = 0 →
        ∀ y : Spec (CommRingCat.of A), LocPow d y.asIdeal π → y ∈ Supp.Good A (a ≫ c) := by
  have hι : Function.Injective (((geomPtAt (x0 A)).stalkF Λ).map ι).hom :=
    (ModuleCat.mono_iff_injective _).1 ((mono_iff_stalk Λ ι).1 inferInstance (x0 A))
  have hinjΩ : Function.Injective (algebraMap A (SeparableClosure (κ0 A))) := by
    rw [IsScalarTower.algebraMap_eq A (κ0 A) (SeparableClosure (κ0 A))]
    exact (algebraMap (κ0 A) (SeparableClosure (κ0 A))).injective.comp (IsFractionRing.injective A (κ0 A))
  -- the root `ϖ`
  have : NeZero ((d : ℕ) : SeparableClosure (κ0 A)) := ⟨by
    rw [← map_natCast (algebraMap A (SeparableClosure (κ0 A)))]
    exact (hdA.map _).ne_zero⟩
  obtain ⟨ϖ, hϖ⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap A (SeparableClosure (κ0 A)) π) d
  have hπ0 : algebraMap A (SeparableClosure (κ0 A)) π ≠ 0 := fun h => hπ (hinjΩ (h.trans (map_zero _).symm))
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne d)] at hϖ
    exact hπ0 hϖ.symm
  have hϖG : ∀ σ : Gal (x0 A), σ (ϖ ^ d) = ϖ ^ d := by
    intro σ
    rw [hϖ, IsScalarTower.algebraMap_apply A (κ0 A) (SeparableClosure (κ0 A)), AlgEquiv.commutes]
  -- the character and its twist lift
  let χ : Gal (x0 A) → stalk Λ Ns (x0 A) := fun σ => (dlog hζ (σ ϖ / ϖ)).val • r
  have hχ : ∀ σ τ, χ (σ * τ) = χ σ + χ τ := by
    intro σ τ
    show (dlog hζ ((σ * τ) ϖ / ϖ)).val • r = (dlog hζ (σ ϖ / ϖ)).val • r + (dlog hζ (τ ϖ / ϖ)).val • r
    rw [dlog_mul hζ hζG hϖ0 hϖG]
    exact val_add_nsmul (hd r) _ _
  have hχc : ∃ H : Subgroup (Gal (x0 A)), IsOpen (H : Set (Gal (x0 A))) ∧ ∀ σ ∈ H, χ σ = 0 := by
    refine ⟨MulAction.stabilizer (Gal (x0 A)) ϖ, stabilizer_isOpen_of_isIntegral ϖ, fun σ hσ => ?_⟩
    have hσ' : σ ϖ = ϖ := hσ
    show (dlog hζ (σ ϖ / ϖ)).val • r = 0
    rw [hσ', div_self hϖ0]
    have h0 := dlog_epow hζ (0 : ZMod d)
    rw [epow, ZMod.val_zero, pow_zero] at h0
    rw [h0, ZMod.val_zero, zero_smul]
  obtain ⟨m, hm⟩ := Twist.exists_twist_lift (x0 A) hN ι χ hχ hχc
  -- the fixed germ and the global section
  have hpι : ∀ v, (((geomPtAt (x0 A)).stalkF Λ).map p).hom ((((geomPtAt (x0 A)).stalkF Λ).map ι).hom v) = 0 := by
    intro v
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, hιp, Functor.map_zero,
      ModuleCat.hom_zero, LinearMap.zero_apply]
  have hy : ∀ σ, galRep Λ Q (x0 A) σ ((((geomPtAt (x0 A)).stalkF Λ).map p).hom m) =
      (((geomPtAt (x0 A)).stalkF Λ).map p).hom m := by
    intro σ
    have h1 := LinearMap.congr_fun (galRep_natural Λ p (x0 A) σ) m
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, ← sub_eq_zero, ← map_sub, hm σ, hpι]
  refine ⟨ϖ, m, aMap A _ hy, hϖ, hm, fun V b => germ_aMap A _ hy V b, ?_⟩
  intro C c hc y hy'
  obtain ⟨s, w, t, n, hs, hw, hrel⟩ := hy'
  -- local triviality over `A[1/(s w)]`
  let B := Localization.Away (s * w)
  have hsw : IsUnit (algebraMap A B (s * w)) := IsLocalization.Away.algebraMap_isUnit (s * w)
  have hsB : IsUnit (algebraMap A B s) := isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact hsw)
  have hwB : IsUnit (algebraMap A B w) := isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact hsw)
  let u : Fin 1 → Bˣ := fun _ => hwB.unit * (hsB.unit ^ n)⁻¹
  have hs0 : s ≠ 0 := fun h => hs (h ▸ y.asIdeal.zero_mem)
  have hS : algebraMap A (SeparableClosure (κ0 A)) s ≠ 0 := fun h => hs0 (hinjΩ (h.trans (map_zero _).symm))
  have hrelΩ : algebraMap A (SeparableClosure (κ0 A)) π * algebraMap A (SeparableClosure (κ0 A)) s ^ n =
      algebraMap A (SeparableClosure (κ0 A)) w * algebraMap A (SeparableClosure (κ0 A)) t ^ d := by
    rw [← map_pow, ← map_mul, ← map_pow, ← map_mul, hrel]
  have hT : algebraMap A (SeparableClosure (κ0 A)) t ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne d), mul_zero] at hrelΩ
    exact mul_ne_zero hπ0 (pow_ne_zero _ hS) hrelΩ
  have hσT : ∀ σ : Gal (x0 A), σ (algebraMap A (SeparableClosure (κ0 A)) t) =
      algebraMap A (SeparableClosure (κ0 A)) t := fun σ => by
    rw [IsScalarTower.algebraMap_apply A (κ0 A) (SeparableClosure (κ0 A)), AlgEquiv.commutes]
  have hq : ∀ σ : Gal (x0 A), σ (ϖ / algebraMap A (SeparableClosure (κ0 A)) t) /
      (ϖ / algebraMap A (SeparableClosure (κ0 A)) t) = σ ϖ / ϖ := fun σ => by
    rw [map_div₀, hσT σ, div_div_div_cancel_right₀ hT]
  have hkc : KC A ι p hζ B (Supp.sc (alpha A _ hy) ((etPull (gen A)).obj (specEt A B))) u (fun _ => r) := by
    intro a'
    refine ⟨m, ?_, fun _ => ϖ / algebraMap A (SeparableClosure (κ0 A)) t, fun _ => ?_, fun σ _ => ?_⟩
    · exact ((Supp.stalk_sc (alpha A _ hy) (x0 A) _ a').symm.trans (alpha_stalk A _ hy)).symm
    · show (ϖ / algebraMap A (SeparableClosure (κ0 A)) t) ^ d =
        phiB A a' ((hwB.unit * (hsB.unit ^ n)⁻¹ : Bˣ) : B)
      rw [Units.val_mul, map_mul, map_units_inv, Units.val_pow_eq_pow_val, map_pow, IsUnit.unit_spec,
        IsUnit.unit_spec, AlgHom.commutes, AlgHom.commutes, div_pow, hϖ, div_eq_iff (pow_ne_zero _ hT),
        mul_comm (algebraMap A (SeparableClosure (κ0 A)) w), mul_assoc, ← hrelΩ]
      field_simp
    · rw [Fin.sum_univ_one, hq σ]
      exact Obs.obs_eq_of hι (hm σ).symm
  obtain ⟨V', F, hF, f, hf⟩ := LT.exists_lift hex hdA hζ hζG 1 B _ u (fun _ => r) hkc
  have hr := PrimeSpectrum.localization_away_comap_range B (s * w)
  obtain ⟨c₀, hc₀⟩ : y ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) := by
    rw [hr]
    exact fun h => (y.isPrime.mem_or_mem h).elim hs hw
  obtain ⟨v', hv'⟩ := hF c₀
  refine ⟨V', v', (congrArg (fun φ => φ v') (MorphismProperty.Over.w F)).symm.trans
    ((congrArg (fun z => (specEt A B).hom z) hv').trans hc₀), ?_⟩
  have h1 : Supp.sc (aMap A _ hy) V' = (((push (gen A) Λ).map p).hom.app (op V')).hom f := by
    rw [← Supp.sc_map (aMap A _ hy) F, sc_aMap]
    exact hf.symm
  have h2 := congrArg (fun ψ => (ψ.hom.app (op V')).hom f) hc
  rw [Supp.sc_comp, h1]
  refine h2.trans ?_
  simp
  rfl

end RamanujanPetersson.EtArtinVan.Ded

end

end


