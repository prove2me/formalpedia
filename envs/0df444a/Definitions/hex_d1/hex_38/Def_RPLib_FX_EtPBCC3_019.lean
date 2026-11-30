-- Prove2me | Definitions.hex_d1.hex_38.Def_RPLib_FX_EtPBCC3_019
-- name    : RPLib_FX_EtPBCC3_019
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T13:22:19.476047+00:00
-- url     : https://prove2.me/theorems/d1384cf6-65e6-545a-aa74-c66c2bf992cc
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 019
-- statement:
--   File 019 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLeray_Low`: S4-EtLeray, part 3: `R¹ N` as a cokernel, and the low-degree consequences
--   * `S4.Def_RP_EtLeray_Key`: S4-EtLeray, part 12: the key isomorphism `R^q π_* (prod.ext F) ≅ d.ext (R^q f_! F)`
--   * `S4.Def_RP_EtLeray_RelA`: S4-EtLeray, part 15: relative one-row Grothendieck, acyclic case and row `1`
--   * `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
--   * `S4.Def_RP_EtLeray_RelB`: S4-EtLeray, part 16: relative one-row Grothendieck in every row, and vanishing below the row
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_73.hex_c6.Def_RPLib_FX_EtPBCC3_015
import Definitions.hex_91.hex_00.Def_RPLib_FX_EtPBCC3_016

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 019

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLeray_Low`: S4-EtLeray, part 3: `R¹ N` as a cokernel, and the low-degree consequences
* `S4.Def_RP_EtLeray_Key`: S4-EtLeray, part 12: the key isomorphism `R^q π_* (prod.ext F) ≅ d.ext (R^q f_! F)`
* `S4.Def_RP_EtLeray_RelA`: S4-EtLeray, part 15: relative one-row Grothendieck, acyclic case and row `1`
* `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
* `S4.Def_RP_EtLeray_RelB`: S4-EtLeray, part 16: relative one-row Grothendieck in every row, and vanishing below the row
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLeray_Low =====
section

/-!
# S4-EtLeray, part 3: `R¹ N` as a cokernel, and the low-degree consequences

`P` an injective resolution of `N`, `R` additive and left exact. With `Rπ := R(P⁰ → Qc P)`:
* **`r1Iso P R`**: `R¹ N ≅ coker(Rπ)` (via left homology data of `R P⁰ → R P¹ → R P²` with cycles `R(Qc P)`);
* `baseSC`: `0 → im(Rπ) → R(Qc P) → coker(Rπ) → 0` short exact;
* `imSC`: `0 → R N → R P⁰ → im(Rπ) → 0` short exact;
* **`presQ_map_shortExact`**: `R¹ N = 0` ⇒ `R(N → P⁰ → Qc P)` short exact;
* `injective_im`, **`injective_RQc`**: `R N` injective ⇒ `im(Rπ)` injective, and with `R¹ N = 0`, `R(Qc P)` injective.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasInjectiveResolutions C] {N : C} (P : InjectiveResolution N) (R : C ⥤ D) [R.Additive]
  [PreservesFiniteLimits R]

/-- **`R¹ N ≅ coker(R P⁰ → R(Qc P))`**. -/
def r1Iso : (R.rightDerived 1).obj N ≅ cokernel (Rπ P R) :=
  P.isoRightDerivedObj R 1 ≪≫
    ((R.mapHomologicalComplex _).obj P.cocomplex).homologyIsoSc' 0 1 2 (CochainComplex.prev_nat_succ 0)
      (CochainComplex.next ℕ 1) ≪≫ (h1Data P R).homologyIso

/-- `0 → im(Rπ) → R(Qc P) → coker(Rπ) → 0`. -/
abbrev baseSC : ShortComplex D :=
  ShortComplex.mk (Abelian.image.ι (Rπ P R)) (cokernel.π (Rπ P R)) (by
    rw [← cancel_epi (Abelian.factorThruImage (Rπ P R)), ← Category.assoc, Abelian.image.fac,
      cokernel.condition, comp_zero])

theorem baseSC_shortExact : (baseSC P R).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)

/-- `0 → R N → R P⁰ → im(Rπ) → 0`. -/
abbrev imSC : ShortComplex D :=
  ShortComplex.mk (R.map (P.ι.f 0)) (Abelian.factorThruImage (Rπ P R)) (by
    rw [← cancel_mono (Abelian.image.ι (Rπ P R)), Category.assoc, Abelian.image.fac, zero_comp,
      ← Functor.map_comp, cokernel.condition, Functor.map_zero])

theorem imSC_shortExact : (imSC P R).ShortExact where
  exact := by
    let φ : imSC P R ⟶ (presQ P).map R :=
      { τ₁ := 𝟙 _
        τ₂ := 𝟙 _
        τ₃ := Abelian.image.ι (Rπ P R)
        comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
        comm₂₃ := by
          change 𝟙 _ ≫ Rπ P R = Abelian.factorThruImage (Rπ P R) ≫ Abelian.image.ι (Rπ P R)
          rw [Abelian.image.fac, Category.id_comp] }
    have : Epi φ.τ₁ := (inferInstance : Epi (𝟙 (R.obj N)))
    have : IsIso φ.τ₂ := (inferInstance : IsIso (𝟙 (R.obj (P.cocomplex.X 0))))
    have : Mono φ.τ₃ := (inferInstance : Mono (Abelian.image.ι (Rπ P R)))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (presQ_map_exact P R)
  mono_f := by
    change Mono (R.map (P.ι.f 0))
    infer_instance

/-- **`R¹ N = 0` ⇒ `R(N → P⁰ → Qc P)` is short exact.** -/
theorem presQ_map_shortExact (h1 : IsZero ((R.rightDerived 1).obj N)) : ((presQ P).map R).ShortExact where
  exact := presQ_map_exact P R
  mono_f := by
    change Mono (R.map (P.ι.f 0))
    infer_instance
  epi_g := by
    change Epi (Rπ P R)
    exact Preadditive.epi_of_isZero_cokernel _ (h1.of_iso (r1Iso P R).symm)

/-- `(imSC P R).X₁ = R N` is injective when `R N` is. -/
theorem injective_imSC_X₁ [Injective (R.obj N)] : Injective (imSC P R).X₁ := by
  change Injective (R.obj N); infer_instance

variable [R.PreservesInjectiveObjects]

/-- `R N` injective ⇒ `im(Rπ)` injective. -/
theorem injective_im [Injective (R.obj N)] : Injective (Abelian.image (Rπ P R)) :=
  have := injective_imSC_X₁ P R
  Retract.injective { i := _, r := _, retract := ((imSC_shortExact P R).splittingOfInjective).s_g }

/-- `R N` injective and `R¹ N = 0` ⇒ `R(Qc P)` injective. -/
theorem injective_RQc [Injective (R.obj N)] (h1 : IsZero ((R.rightDerived 1).obj N)) :
    Injective (R.obj (Qc P)) := by
  have := injective_presQR_X₁ P R
  have : Injective ((presQ P).map R).X₂ :=
    Functor.PreservesInjectiveObjects.injective_obj (inferInstance : Injective (P.cocomplex.X 0))
  exact Retract.injective
    { i := _, r := _, retract := ((presQ_map_shortExact P R h1).splittingOfInjective).s_g }

end RamanujanPetersson.EtLeray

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

/-- **Closed part**: `R^q π_* (prod.ext F) ≅ d.i_* M_q`. -/
def closedKeyIso (q : ℕ) (F : EtSh Λ (pullback f0 g)) :
    ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).obj (((c0.prod d).ext Λ).obj F) ≅
      (push d.i Λ).obj (midR c0 d q F) :=
  ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived q).mapIso
      ((pushCongr (Λ := Λ) (iP_comp c0 d)).symm.app ((lsh (prodJ c0 d) Λ).obj F) ≪≫
        (pushCompIso Λ (iP c0 d) (iD c0 d)).symm.app ((lsh (prodJ c0 d) Λ).obj F)) ≪≫
    rightDerivedPushIso (iD c0 d) _ _ (iD_snd c0 d) q _ ≪≫
    (rderIso (pushCompIso Λ (prZ c0 d) d.i).symm q).app _ ≪≫
    rderCompExactIso (push d.i Λ) (push (prZ c0 d) Λ) q _

/-- **Boundary part**: `d.j_! d.j^* M_q ⟶ M_q` is an isomorphism. -/
theorem isIso_counit_midR {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (q : ℕ) (F : EtSh Λ (pullback f0 g)) : IsIso ((lshAdj d.j Λ).counit.app (midR c0 d q F)) := by
  refine isIso_counit_of_closed gZ d.j _ fun x hx hxU => ?_
  refine isZero_stalk_rder (prZ c0 d) (geomPtAt x) (hP x hx hxU) _ ?_ q
  refine isZero_pull_push_lsh (iP c0 d) (prodJ c0 d) _ F fun a b hab => hxU ⟨pullback.snd f0 g a, ?_⟩
  have h1 : prodJ c0 d ≫ iP c0 d ≫ pullback.snd c0.fbar (d.i ≫ d.fbar) = pullback.snd f0 g ≫ d.j := by
    rw [iP_snd, prodJ_snd]
  have e1 := congrArg (fun φ : pullback f0 g ⟶ d.Z => φ a) h1
  have e2 := congrArg (fun φ : pullback (prZ c0 d) (geomPtAt x).pt ⟶ d.Z => φ b)
    (pullback.condition (f := prZ c0 d) (g := (geomPtAt x).pt))
  simp only [Scheme.Hom.comp_apply] at e1 e2
  rw [← e1, hab]
  exact e2.trans ((congrArg (geomPtAt x).pt (Subsingleton.elim _ _)).trans (center_geomPtAt x))

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtLeray_RelA =====
section

/-!
# S4-EtLeray, part 15: relative one-row Grothendieck, acyclic case and row `1`

`F₁ : C ⥤ D` additive, left exact, preserving injectives; `F₂ : D ⥤ E` additive, left exact.
* `rightDerived_additive`: `R^n F` is additive;
* `mapRes P hN`: for `F₁`-acyclic `N`, `F₁ P` is an injective resolution of `F₁ N`;
* **`acycIso`**: `F₁`-acyclic `N` ⇒ `R^m(F₁ ⋙ F₂) N ≅ R^m F₂ (F₁ N)`;
* `isIso_rder_g`: `R^(m+1) F₂` inverts the epi of a short exact sequence with injective kernel;
* **`row1Iso`**: `F₁ N` injective, `R^q F₁ N = 0` for `q ≥ 2` ⇒ `R^(m+1)(F₁ ⋙ F₂) N ≅ R^m F₂ (R¹ F₁ N)`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe v u v' u' v'' u''

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]

section MapRes

end MapRes

variable [HasInjectiveResolutions C] [HasInjectiveResolutions D]
variable (F1 : C ⥤ D) [F1.Additive] [PreservesFiniteLimits F1] [F1.PreservesInjectiveObjects]
variable (F2 : D ⥤ E) [F2.Additive] [PreservesFiniteLimits F2]

variable {N : C} (P : InjectiveResolution N)

/-- `F₂(coker Rπ) ≅ coker(F₂ Rπ)` when `F₁ N` is injective. -/
def cokerMapIso [Injective (F1.obj N)] : cokernel (F2.map (Rπ P F1)) ≅ F2.obj (cokernel (Rπ P F1)) :=
  haveI := injective_imSC_X₁ P F1
  haveI := injective_im P F1
  haveI : IsSplitEpi (imSC P F1).g := IsSplitEpi.mk' ⟨_, ((imSC_shortExact P F1).splittingOfInjective).s_g⟩
  haveI : Epi (F2.map (Abelian.factorThruImage (Rπ P F1))) := inferInstanceAs (Epi (F2.map (imSC P F1).g))
  cokernelIsoOfEq (by rw [← F2.map_comp, Abelian.image.fac]) ≪≫
    cokernelEpiComp (F2.map (Abelian.factorThruImage (Rπ P F1))) (F2.map (Abelian.image.ι (Rπ P F1))) ≪≫
    (cokernelIsCokernel _).coconePointUniqueUpToIso
      (((baseSC_shortExact P F1).splittingOfInjective.map F2).gIsCokernel)

/-- **Row `1`**: `F₁ N` injective, `R^q F₁ N = 0` for `q ≥ 2` ⇒ `R^(m+1)(F₁ ⋙ F₂) N ≅ R^m F₂ (R¹ F₁ N)`. -/
def row1Iso [Injective (F1.obj N)] (hN : ∀ q : ℕ, IsZero ((F1.rightDerived (q + 2)).obj N)) :
    (m : ℕ) → ((F1 ⋙ F2).rightDerived (m + 1)).obj N ≅ (F2.rightDerived m).obj ((F1.rightDerived 1).obj N)
  | 0 =>
    r1Iso P (F1 ⋙ F2) ≪≫ cokerMapIso F1 F2 P ≪≫ F2.mapIso (r1Iso P F1).symm ≪≫
      (F2.rightDerivedZeroIsoSelf.app _).symm
  | m + 1 =>
    haveI := injective_im P F1
    haveI : IsIso ((F2.rightDerived (m + 1)).map (baseSC P F1).g) :=
      isIso_rder_g F2 _ (baseSC_shortExact P F1) m
    (dsIso P (F1 ⋙ F2) m).symm ≪≫ acycIso F1 F2 (Qc P) (qc_acyc F1 P hN) (m + 1) ≪≫
      asIso ((F2.rightDerived (m + 1)).map (baseSC P F1).g) ≪≫
      (F2.rightDerived (m + 1)).mapIso (r1Iso P F1).symm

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

theorem h1ToH_smul (r : Λ) (q : CurveCoh.H1 (EssSurj.fibRep A K G hG) ⊤) :
    h1ToH A K hG (r • q) = r • h1ToH A K hG q := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
  show h1ToH A K hG (CurveCoh.H1.mk (EssSurj.fibRep A K G hG) ⊤ (r • z)) =
    r • h1ToH A K hG (CurveCoh.H1.mk (EssSurj.fibRep A K G hG) ⊤ z)
  rw [h1ToH_mk, h1ToH_mk, kappaZ_apply, kappaZ_apply]
  exact kappa_smul A K hG _ _ _ _ r fun _ => rfl

end Kappa

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtLeray_RelB =====
section

/-!
# S4-EtLeray, part 16: relative one-row Grothendieck in every row, and vanishing below the row

`F₁ : C ⥤ D` additive, left exact, preserving injectives; `F₂ : D ⥤ E` additive, left exact.
* `rowIso j`: `F₁ N` injective, `R^(q+1) F₁ N = 0` for `q ≠ j` ⇒ `R^(m+j+1)(F₁ ⋙ F₂) N ≅ R^m F₂ (R^(j+1) F₁ N)`;
* **`relRowIso`** (one-row Grothendieck): `R^q F₁ N = 0` for `q ≠ i` ⇒
  `R^(m+i)(F₁ ⋙ F₂) N ≅ R^m F₂ (R^i F₁ N)`;
* **`isZero_relRow_lt`**: under the same hypothesis `R^n(F₁ ⋙ F₂) N = 0` for `n < i`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe v u v' u' v'' u''

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable [HasInjectiveResolutions C] [HasInjectiveResolutions D]
variable (F1 : C ⥤ D) [F1.Additive] [PreservesFiniteLimits F1] [F1.PreservesInjectiveObjects]
variable (F2 : D ⥤ E) [F2.Additive] [PreservesFiniteLimits F2]

/-- Rows `j + 1 ≥ 1`: `F₁ N` injective, `R^(q+1) F₁ N = 0` for `q ≠ j` ⇒
`R^(m+j+1)(F₁ ⋙ F₂) N ≅ R^m F₂ (R^(j+1) F₁ N)`. -/
def rowIso : (j : ℕ) → (N : C) → Injective (F1.obj N) →
    (∀ q : ℕ, q ≠ j → IsZero ((F1.rightDerived (q + 1)).obj N)) → (m : ℕ) →
    ((F1 ⋙ F2).rightDerived (m + j + 1)).obj N ≅ (F2.rightDerived m).obj ((F1.rightDerived (j + 1)).obj N)
  | 0, N, hI, hN, m =>
    haveI : Injective (F1.obj N) := hI
    row1Iso F1 F2 (injectiveResolution N) (fun q => hN (q + 1) (by omega)) m
  | j + 1, N, hI, hN, m =>
    haveI : Injective (F1.obj N) := hI
    (dsIso (injectiveResolution N) (F1 ⋙ F2) (m + j)).symm ≪≫
      rowIso j (Qc (injectiveResolution N))
        (injective_RQc (injectiveResolution N) F1 (hN 0 (by omega)))
        (fun q hq => (hN (q + 1) (by omega)).of_iso (dsIso (injectiveResolution N) F1 q)) m ≪≫
      (F2.rightDerived m).mapIso (dsIso (injectiveResolution N) F1 j)

/-- **One-row Grothendieck**: if `R^q F₁ N = 0` for all `q ≠ i`, then
`R^(m+i)(F₁ ⋙ F₂) N ≅ R^m F₂ (R^i F₁ N)`. -/
def relRowIso : (i : ℕ) → (N : C) → (∀ q : ℕ, q ≠ i → IsZero ((F1.rightDerived q).obj N)) → (m : ℕ) →
    ((F1 ⋙ F2).rightDerived (m + i)).obj N ≅ (F2.rightDerived m).obj ((F1.rightDerived i).obj N)
  | 0, N, hN, m =>
    acycIso F1 F2 N (fun q => hN (q + 1) (by omega)) m ≪≫
      (F2.rightDerived m).mapIso (F1.rightDerivedZeroIsoSelf.app N).symm
  | j + 1, N, hN, m =>
    rowIso F1 F2 j N ((hN 0 (by omega)).of_iso (F1.rightDerivedZeroIsoSelf.app N).symm).injective
      (fun q hq => hN (q + 1) (by omega)) m

/-- Rows `j + 1`: `R^(n+1)(F₁ ⋙ F₂) N = 0` for `n < j`. -/
theorem isZero_row_lt : (j : ℕ) → (N : C) → Injective (F1.obj N) →
    (∀ q : ℕ, q ≠ j → IsZero ((F1.rightDerived (q + 1)).obj N)) → (n : ℕ) → n < j →
    IsZero (((F1 ⋙ F2).rightDerived (n + 1)).obj N)
  | 0, _, _, _, n, hn => absurd hn (Nat.not_lt_zero n)
  | j + 1, N, hI, hN, 0, _ => by
    haveI : Injective (F1.obj N) := hI
    haveI := injective_presQR_X₁ (injectiveResolution N) F1
    have hs := ((presQ_map_shortExact (injectiveResolution N) F1 (hN 0 (by omega))).splittingOfInjective)
    haveI : IsSplitEpi (Rπ (injectiveResolution N) F1) := IsSplitEpi.mk' ⟨_, hs.s_g⟩
    exact (isZero_cokernel_of_epi (F2.map (Rπ (injectiveResolution N) F1))).of_iso
      (r1Iso (injectiveResolution N) (F1 ⋙ F2))
  | j + 1, N, hI, hN, n + 1, hn => by
    haveI : Injective (F1.obj N) := hI
    exact (isZero_row_lt j (Qc (injectiveResolution N))
      (injective_RQc (injectiveResolution N) F1 (hN 0 (by omega)))
      (fun q hq => (hN (q + 1) (by omega)).of_iso (dsIso (injectiveResolution N) F1 q)) n (by omega)).of_iso
      (dsIso (injectiveResolution N) (F1 ⋙ F2) n).symm

/-- **Vanishing below the row**: if `R^q F₁ N = 0` for all `q ≠ i`, then `R^n(F₁ ⋙ F₂) N = 0` for `n < i`. -/
theorem isZero_relRow_lt (i : ℕ) (N : C) (hN : ∀ q : ℕ, q ≠ i → IsZero ((F1.rightDerived q).obj N))
    (n : ℕ) (hn : n < i) : IsZero (((F1 ⋙ F2).rightDerived n).obj N) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  cases n with
  | zero =>
    exact (F2.map_isZero ((hN 0 (by omega)).of_iso (F1.rightDerivedZeroIsoSelf.app N).symm)).of_iso
      ((F1 ⋙ F2).rightDerivedZeroIsoSelf.app N)
  | succ n =>
    exact isZero_row_lt F1 F2 j N
      ((hN 0 (by omega)).of_iso (F1.rightDerivedZeroIsoSelf.app N).symm).injective
      (fun q hq => hN (q + 1) (by omega)) n (by omega)

end RamanujanPetersson.EtLeray

end

end


