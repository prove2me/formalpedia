-- Prove2me | Definitions.hex_62.hex_42.Def_RPLib_FX_EtPBCC3_022
-- name    : RPLib_FX_EtPBCC3_022
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T13:48:51.099209+00:00
-- url     : https://prove2.me/theorems/6242f835-b2e4-5bd6-a93b-0f23684965f9
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 022
-- statement:
--   File 022 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1H0`: S4-EtCompact, part 30: `H^0_c(A^1, Λ) = 0` and `H^1_c(A^1, Λ) ≃ H^1(P^1, Λ)` (O8a, file 4)
--   * `S4.Def_RP_EtLeray_Key`: S4-EtLeray, part 12: the key isomorphism `R^q π_* (prod.ext F) ≅ d.ext (R^q f_! F)`
--   * `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
--   * `S4.Def_RP_EtLeray_RelSh`: S4-EtLeray, part 18: relative one-row Leray for `R(g ∘ f)_! = R g_! ∘ R f_!` (D2 geometry)
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_d1.hex_38.Def_RPLib_FX_EtPBCC3_019
import Definitions.hex_74.hex_52.Def_RPLib_FX_EtPBCC3_020

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 022

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1H0`: S4-EtCompact, part 30: `H^0_c(A^1, Λ) = 0` and `H^1_c(A^1, Λ) ≃ H^1(P^1, Λ)` (O8a, file 4)
* `S4.Def_RP_EtLeray_Key`: S4-EtLeray, part 12: the key isomorphism `R^q π_* (prod.ext F) ≅ d.ext (R^q f_! F)`
* `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
* `S4.Def_RP_EtLeray_RelSh`: S4-EtLeray, part 18: relative one-row Leray for `R(g ∘ f)_! = R g_! ∘ R f_!` (D2 geometry)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_P1H0 =====
section

/-!
# S4-EtCompact, part 30: `H^0_c(A^1, Λ) = 0` and `H^1_c(A^1, Λ) ≃ H^1(P^1, Λ)` (O8a, file 4)

* `smulEnd r F : F ⟶ F` (multiplication by `r : Λ`); its stalk maps are `r • 𝟙` (`stalk_smulEnd`).
* `exists_lift_unitSh`: if `ρ : A ⟶ B` is epi, `A ≅ Λ_X` and `B` has zero stalks off one point `x0`, every
  `ψ : Λ_X ⟶ B` lifts through `ρ` (stalk at `x0` is cyclic on `1`).
* `resC_zero_surjective`: `H^0_c(S) → H^0_c(S \ O)` is onto when `cut S F ≅ Λ_X` and `S \ O` is at most a point;
  hence `extO` is injective in degree `1` (`extO_one_injective_of`).
* `P1.hcA1_zero_eq_zero`, **`A1.hc_zero_eq_zero`**: `H^0_c(A^1, Λ) = 0` (any field).
* **`A1.hcEquivP1One`**: `H^1_c(A^1, Λ) ≃+ H^1(P^1, Λ)` (`K` algebraically closed).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section Smul

end Smul

section Lift

end Lift

section Res

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

theorem resC_apply' (F : EtSh Λ X) {S : Set X} (hS : IsLocallyClosed S) (O : X.Opens) (n : ℕ)
    (x : HcSet Λ S F n) :
    resC F hS O n x = (hcSetEquiv F (wvSet_Z hS O) n).symm
      (Hmap Λ (excComplex (cutOpen S) (le_sup_left : cutCompl S ≤ cutCompl S ⊔ O) F).g n
        (hcSetEquiv F (wvSet_cut hS) n x)) :=
  rfl

/-- `H^0_c(S) → H^0_c(S \ O)` is onto when `cut S F ≅ Λ_X` and `S \ O ⊆ {x0}`. -/
theorem resC_zero_surjective (F : EtSh Λ X) {S : Set X} (hS : IsLocallyClosed S) (O : X.Opens)
    (e : unitSh Λ X ≅ cut Λ S F) (x0 : X) (hSO : S \ (O : Set X) ⊆ {x0}) :
    Function.Surjective (resC F hS O 0) := by
  intro y
  obtain ⟨g, hg⟩ := (Ext.mk₀_bijective _ _).2 (hcSetEquiv F (wvSet_Z hS O) 0 y)
  have hB : ∀ x : X, x ≠ x0 →
      IsZero (((geomPtAt x).stalkF Λ).obj (cutWV Λ (cutOpen S) (cutCompl S ⊔ O) F)) :=
    fun x hx => (isZero_stalk_cut (S \ (O : Set X)) F (geomPtAt x)
      (by rw [center_geomPtAt]; exact fun h => hx (hSO h))).of_iso
        (((geomPtAt x).stalkF Λ).mapIso (cutIsoCutWV F (wvSet_Z hS O))).symm
  have := epi_excComplex_g (cutOpen S) (le_sup_left : cutCompl S ≤ cutCompl S ⊔ O) F
  obtain ⟨f, hf⟩ : ∃ f : unitSh Λ X ⟶ cutWV Λ (cutOpen S) (cutCompl S) F,
      f ≫ (excComplex (cutOpen S) (le_sup_left : cutCompl S ≤ cutCompl S ⊔ O) F).g = g :=
    exists_lift_unitSh Λ (excComplex (cutOpen S) (le_sup_left : cutCompl S ≤ cutCompl S ⊔ O) F).g
      (e ≪≫ cutIsoCutWV F (wvSet_cut hS)) x0 hB g
  have key : Hmap Λ (excComplex (cutOpen S) (le_sup_left : cutCompl S ≤ cutCompl S ⊔ O) F).g 0
      (hcSetEquiv F (wvSet_cut hS) 0 ((hcSetEquiv F (wvSet_cut hS) 0).symm (Ext.mk₀ f))) = Ext.mk₀ g :=
    (congrArg (Hmap Λ (excComplex (cutOpen S) (le_sup_left : cutCompl S ≤ cutCompl S ⊔ O) F).g 0)
      (AddEquiv.apply_symm_apply _ _)).trans ((Ext.mk₀_comp_mk₀ f _).trans (congrArg Ext.mk₀ hf))
  refine ⟨(hcSetEquiv F (wvSet_cut hS) 0).symm (Ext.mk₀ f),
    (resC_apply' F hS O 0 _).trans ((congrArg (hcSetEquiv F (wvSet_Z hS O) 0).symm key).trans ?_)⟩
  rw [hg, AddEquiv.symm_apply_apply]

end Res

section P1

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtLeray_Key =====
section

/-!
# S4-EtLeray, part 12: the key isomorphism `R^q π_* (prod.ext F) ≅ d.ext (R^q f_! F)`

`c0 : Cpt f0`, `d : Cpt g`, `X := X0 ×_S Y`, `π := P0 ×_S Pd ⟶ Pd`, `π' := P0 ×_S Zd ⟶ Zd` (`prZ`),
`N' := iP_* prodJ_! F` (`midSh`), `M_q := R^q π'_* N'` (`midR`), `bc := c0.baseChange g`.
* `rderIso`: `R^n F ≅ R^n G` for `F ≅ G`; `pullIdIso`: `(𝟙 X)^* ≅ 𝟭`;
* **`closedKeyIso`** (closed part): `R^q π_* (prod.ext F) ≅ d.i_* M_q`;
* **`openKeyIso`** (base change): `d.j^* M_q ≅ R^q f_! F`;
* **`isIso_counit_midR`** (boundary): `d.j_! d.j^* M_q ≅ M_q` when `Zd` is of finite type over a field and
  proper base change holds for `π'` at the closed points of `Zd` off `Y`;
* **`keyIso`**: `R^q π_* (prod.ext F) ≅ d.ext (R^q f_! F)`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtLeray

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

variable {Λ : Type u} [CommRing Λ]

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- **The key isomorphism** `R^q π_* (prod.ext F) ≅ d.ext (R^q f_! F)`. -/
def keyIso {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (q : ℕ) (F : EtSh Λ (pullback f0 g)) :
    ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).obj (((c0.prod d).ext Λ).obj F) ≅
      (d.ext Λ).obj (((c0.baseChange g).Rshriek Λ q).obj F) :=
  haveI := isIso_counit_midR c0 d gZ hP q F
  closedKeyIso c0 d q F ≪≫ (push d.i Λ).mapIso
    ((asIso ((lshAdj d.j Λ).counit.app (midR c0 d q F))).symm ≪≫
      (lsh d.j Λ).mapIso (((pullIsoRes d.j Λ).app _).symm ≪≫ openKeyIso c0 d q F))

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtPBC_C3_LinA =====
section

/-!
# S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear

* `kappa_smul`: `κ(r • c) = r • κ(c)` (naturality `kappa_comp` along `r • 𝟙`);
* **`h1EquivL A K hG : H¹(Spec A, G) ≃ₗ[Λ] H¹_cont(π₁, G_η̄)`** (the `Λ`-linear `h1Equiv`).
`Gm.nonempty_h1EquivL` is in `Def_RP_EtPBC_C3_LinG`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin
  RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

section Kappa

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

variable {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)

/-- **`H¹(Spec A, G) ≃ₗ[Λ] H¹_cont(π₁, G_η̄)`** for lisse `G` (`h1Equiv`, `Λ`-linear). -/
def h1EquivL : H Λ G 1 ≃ₗ[Λ] CurveCoh.H1 (EssSurj.fibRep A K G hG) ⊤ :=
  (h1Equiv A K hG).toLinearEquiv fun r x => (h1Equiv A K hG).symm.injective (by
    rw [AddEquiv.symm_apply_apply]
    show _ = h1ToH A K hG (r • (h1Equiv A K hG) x)
    rw [h1ToH_smul]
    show _ = r • (h1Equiv A K hG).symm ((h1Equiv A K hG) x)
    rw [AddEquiv.symm_apply_apply])

end Kappa

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtLeray_RelSh =====
section

/-!
# S4-EtLeray, part 18: relative one-row Leray for `R(g ∘ f)_! = R g_! ∘ R f_!` (D2 geometry)

For `X := X0 ×_S Y`, `f : X ⟶ Y` the base change of `f0 : X0 ⟶ S` (computed by `c0.baseChange g`) and
`g ∘ f : X ⟶ S` (computed by `c0.prod d`), with `R^q f_! F = 0` for `q ≠ i`:
* **`relLerayIso`**: `R^(m+i)(g ∘ f)_! F ≅ R^m g_!(R^i f_! F)` (a named sheaf isomorphism);
* **`isZero_rshriek_prod_lt`**: `R^n(g ∘ f)_! F = 0` for `n < i`;
* **`hc_eq_zero_of_lt`**: `H^n_c(X, F) = 0` for `n < i`;
* the `A^(n+1) ⟶ A^n ⟶ Spec K` instances `anRelIso`, `isZero_rshriek_an_lt`, `hc_an_eq_zero_of_lt`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtLeray

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

section D2

variable {Λ : Type u} [CommRing Λ]
variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
variable {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
  (F : EtSh Λ (pullback f0 g)) (i : ℕ)
  (hF : ∀ q : ℕ, q ≠ i → IsZero (((c0.baseChange g).Rshriek Λ q).obj F))

include gZ hP hF in
/-- The one-row hypothesis for `π_*` on `c0.prod d`. -/
theorem isZero_rderPr (q : ℕ) (hq : q ≠ i) :
    IsZero (((push (prodPr c0 d) Λ).rightDerived q).obj (((c0.prod d).ext Λ).obj F)) :=
  IsZero.of_iso (Functor.map_isZero _ (hF q hq)) (keyIso c0 d gZ hP q F)

end D2

section An

end An

end RamanujanPetersson.EtLeray

end

end


