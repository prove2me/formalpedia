-- Prove2me | Definitions.hex_92.hex_e6.Def_RPLib_FX_EC1b_004
-- name    : RPLib_FX_EC1b_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:23:59.897042+00:00
-- url     : https://prove2.me/theorems/92e60328-3e0c-50cb-bbbe-32a42b9d4467
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 004
-- statement:
--   File 004 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_RelE`: S4-EtArith-C1, R1a (RelE): the relative class of ANY extension `0 → X₁ → X₂ → Λ_{P¹} → 0`
--   * `S4.Def_RP_EtArith_C1_ChainG`: S4-EtArith-C1, R2 (ChainG): generic `Ext`-class chains and the wrapper `clsH`
--   * `S4.Def_RP_EtArith_C1_ChainA`: S4-EtArith-C1, R2b (ChainA): `hcLshEquiv` on extension classes over `c = P1.cptOf j`
--   * `S4.Def_RP_EtArith_C1_PsiK`: S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'
--   * `S4.Def_RP_EtArith_C1_RelEMap`: S4-EtArith-C1, R1b (RelEMap): the relative class is invariant under morphisms of extensions
--   * `S4.Def_RP_EtArith_C1_RelEPhi`: S4-EtArith-C1, R1c (RelEPhi): `Φ [E] = relE E` for ANY extension `0 → X₁ → E → Λ_{P¹} → 0`
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_11.hex_98.Def_RPLib_FX_Lisse2D_036
import Definitions.hex_95.hex_e5.Def_RPLib_FX_Lisse2D_037

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 004

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_RelE`: S4-EtArith-C1, R1a (RelE): the relative class of ANY extension `0 → X₁ → X₂ → Λ_{P¹} → 0`
* `S4.Def_RP_EtArith_C1_ChainG`: S4-EtArith-C1, R2 (ChainG): generic `Ext`-class chains and the wrapper `clsH`
* `S4.Def_RP_EtArith_C1_ChainA`: S4-EtArith-C1, R2b (ChainA): `hcLshEquiv` on extension classes over `c = P1.cptOf j`
* `S4.Def_RP_EtArith_C1_PsiK`: S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'
* `S4.Def_RP_EtArith_C1_RelEMap`: S4-EtArith-C1, R1b (RelEMap): the relative class is invariant under morphisms of extensions
* `S4.Def_RP_EtArith_C1_RelEPhi`: S4-EtArith-C1, R1c (RelEPhi): `Φ [E] = relE E` for ANY extension `0 → X₁ → E → Λ_{P¹} → 0`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_RelE =====
section

/-!
# S4-EtArith-C1, R1a (RelE): the relative class of ANY extension `0 → X₁ → X₂ → Λ_{P¹} → 0`

S4-EtCompact's `relD j s K hG` is the relative class of the pulled-back injective presentation `pbSES s`.
Here the same construction is done for an arbitrary short exact sequence on `P¹` ending in `Λ_{P¹}` whose
first term restricts to `G` on `U` (bundled as `RExt j G`), with the boundary lifts `ε_b` as a parameter:
* `RExt`, `RExt.SU`, `RExt.hSU`, `RExt.lift`, `RExt.eps`, `RExt.wbOf`, **`RExt.relEOf`**, **`RExt.relE`**;
* `RExt.relEOf_eq` (any lift `w` at `η̄` computes it), `RExt.eps_unique` (the lift `ε_b` is unique when
  the stalk of `X₁` at `b` vanishes), `RExt.relEOf_eq_relE`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.RelDat

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (G : EtSh Λ (Spec (CommRingCat.of A)))

/-- **An extension of `Λ_{P¹}` by a sheaf restricting to `G`**: `0 → X₁ → X₂ → Λ_{P¹} → 0` short exact
with `a : j^* X₁ ≅ G`. -/
structure RExt where
  /-- the sub-object -/
  X₁ : EtSh Λ (P1 k)
  /-- the middle term -/
  X₂ : EtSh Λ (P1 k)
  /-- the inclusion -/
  f : X₁ ⟶ X₂
  /-- the projection to `Λ_{P¹}` -/
  g : X₂ ⟶ unitSh Λ (P1 k)
  zero : f ≫ g = 0
  hS : (ShortComplex.mk f g zero).ShortExact
  /-- the identification on `U` -/
  a : (res j Λ).obj X₁ ≅ G

variable {j G} (E : RExt j G)

/-- `0 → G → j^* X₂ → Λ_U → 0`. -/
abbrev RExt.SU : ShortComplex (EtSh Λ (Spec (CommRingCat.of A))) :=
  ShortComplex.mk (E.a.inv ≫ (res j Λ).map E.f) ((res j Λ).map E.g ≫ (resUnitIsoOf (Λ := Λ) j).hom)
    (by rw [Category.assoc, ← Functor.map_comp_assoc, E.zero, Functor.map_zero, zero_comp, comp_zero])

omit [IsAlgClosed k] [IsDomain A] in
theorem RExt.hSU : E.SU.ShortExact :=
  ParNec.shortExact_endMod (E.hS.map_of_exact (res j Λ)) E.a (resUnitIsoOf (Λ := Λ) j)

omit [IsAlgClosed k] in
theorem RExt.exists_lift : ∃ w : stalk Λ ((res j Λ).obj E.X₂) (genPt A),
    gs A ((res j Λ).map E.g ≫ (resUnitIsoOf (Λ := Λ) j).hom) w = oneStalk Λ (genPt A) :=
  (ModuleCat.epi_iff_surjective _).1 ((epi_iff_stalk Λ _).1 E.hSU.epi_g (genPt A)) (oneStalk Λ (genPt A))

/-- A lift `w` of `1` in `(j^* X₂)_η̄`. -/
def RExt.lift : stalk Λ ((res j Λ).obj E.X₂) (genPt A) := Classical.choose E.exists_lift

omit [IsAlgClosed k] in
theorem RExt.lift_spec : gs A ((res j Λ).map E.g ≫ (resUnitIsoOf (Λ := Λ) j).hom) E.lift =
    oneStalk Λ (genPt A) :=
  Classical.choose_spec E.exists_lift

omit [IsAlgClosed k] [IsDomain A] in
theorem RExt.exists_eps (b : P1 k) : ∃ ε : stalk Λ E.X₂ b,
    (((geomPtAt b).stalkF Λ).map E.g).hom ε = oneStalk Λ b :=
  (ModuleCat.epi_iff_surjective _).1 ((epi_iff_stalk Λ _).1 E.hS.epi_g b) (oneStalk Λ b)

/-- A lift `ε_b` of `1` in `(X₂)_b̄`. -/
def RExt.eps (b : P1 k) : stalk Λ E.X₂ b := Classical.choose (E.exists_eps b)

omit [IsAlgClosed k] [IsDomain A] in
theorem RExt.eps_spec (b : P1 k) : (((geomPtAt b).stalkF Λ).map E.g).hom (E.eps b) = oneStalk Λ b :=
  Classical.choose_spec (E.exists_eps b)

omit [IsAlgClosed k] [IsDomain A] in
/-- **The lift `ε_b` is unique** when `(X₁)_b̄ = 0`. -/
theorem RExt.eps_unique (b : P1 k) (hb : IsZero (stalk Λ E.X₁ b)) (ε ε' : stalk Λ E.X₂ b)
    (hε : (((geomPtAt b).stalkF Λ).map E.g).hom ε = oneStalk Λ b)
    (hε' : (((geomPtAt b).stalkF Λ).map E.g).hom ε' = oneStalk Λ b) : ε = ε' := by
  have hex := (exact_iff_stalk Λ (ShortComplex.mk E.f E.g E.zero)).1 E.hS.exact b
  have hm : (((geomPtAt b).stalkF Λ).map E.g).hom (ε - ε') = 0 := by rw [map_sub, hε, hε', sub_self]
  obtain ⟨x, hx⟩ := LinearMap.mem_range.1
    ((ShortComplex.moduleCat_exact_iff_ker_sub_range _).1 hex (LinearMap.mem_ker.2 hm))
  have hx0 : x = 0 := @Subsingleton.elim _ (ModuleCat.isZero_iff_subsingleton.1 hb) x 0
  rw [hx0, map_zero] at hx
  exact sub_eq_zero.1 hx.symm

/-- The boundary lift `w'_b := v • sp_b (unit_b ε_b)` for a family `ε` of lifts. -/
def RExt.wbOf (ε : ∀ b : Bd j, stalk Λ E.X₂ b.1) (b : Bd j) : stalk Λ ((res j Λ).obj E.X₂) (genPt A) :=
  vS Λ j • (spHom' j b.1 (bd_closed j b) ((res j Λ).obj E.X₂)).hom
    ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app E.X₂)).hom (ε b))

theorem RExt.gs_wbOf (ε : ∀ b : Bd j, stalk Λ E.X₂ b.1)
    (hε : ∀ b : Bd j, (((geomPtAt b.1).stalkF Λ).map E.g).hom (ε b) = oneStalk Λ b.1) (b : Bd j) :
    gs A ((res j Λ).map E.g ≫ (resUnitIsoOf (Λ := Λ) j).hom) (E.wbOf ε b) = oneStalk Λ (genPt A) := by
  have himg := FixLift.img_spHom' j b.1 (bd_closed j b) E.g (ε b) (hε b)
  rw [gs, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, RExt.wbOf, LinearMap.map_smul, himg,
    ← vS_spec]
  exact psi_inv_one j

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

omit [IsAlgClosed k] [IsDomain A] [IsIntegrallyClosed A] in
include hG in
theorem RExt.hP : IsLisse Λ ((res j Λ).obj E.X₂) := isLisse_of_ext hG E.hSU

omit [IsAlgClosed k] in
theorem RExt.hR : IsRepExt (EssSurj.fibRep A K G hG) (EssSurj.fibRep A K _ (E.hP hG))
    (gs A E.SU.f) (unitCoord Λ (genPt A) ∘ₗ gs A E.SU.g) :=
  isRepExt_fibRep A K hG (E.hP hG) E.hSU

theorem RExt.hcl (w : stalk Λ ((res j Λ).obj E.X₂) (genPt A)) :
    IsLocallyConstant (extCocycle (E.hR K hG) w) := by
  refine isLocallyConstant_of_rep A K _ (EssSurj.isOpen_ker_fibRep A K _ (E.hP hG)) _ fun τ τ' h => ?_
  apply (E.hR K hG).inj
  rw [i_extCocycle, i_extCocycle, h]

omit [IsIntegrallyClosed A] in
theorem RExt.wb_p (ε : ∀ b : Bd j, stalk Λ E.X₂ b.1)
    (hε : ∀ b : Bd j, (((geomPtAt b.1).stalkF Λ).map E.g).hom (ε b) = oneStalk Λ b.1)
    (w : stalk Λ ((res j Λ).obj E.X₂) (genPt A))
    (hw : gs A ((res j Λ).map E.g ≫ (resUnitIsoOf (Λ := Λ) j).hom) w = oneStalk Λ (genPt A)) (b : Bd j) :
    (unitCoord Λ (genPt A) ∘ₗ gs A E.SU.g) (E.wbOf ε b) = (unitCoord Λ (genPt A) ∘ₗ gs A E.SU.g) w := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  exact congrArg (unitCoord Λ (genPt A)) ((E.gs_wbOf ε hε b).trans hw.symm)

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_ChainG =====
section

/-!
# S4-EtArith-C1, R2 (ChainG): generic `Ext`-class chains and the wrapper `clsH`

Generic lemmas (abstract abelian categories, every `HasExt` instance an implicit binder, so a concrete
instantiation carries exactly the instance terms of its concrete statement; kb `kernel_tax_raw_hasext`):
* `pull3_extClass`: `extPullEquiv`, then two `extIsoRight`s, on `[S]` is `[L S]` with modified ends;
* `cls2_gen`: an equivalence acting as `∘ a`, then `extIsoRight`, on `[S]` is `[S ∘ β]`;
* `cls3_gen`: `extIsoRight e`, then `ofBijective P`, on `[S]` is `P [S ∘ e]`;
* `comp_id_eq_iso`.
`clsH hS : H¹(X, X₁)` is the class of a short exact `0 → X₁ → X₂ → Λ_X → 0`; statements written with `clsH`
carry no `HasExt` instance term (the instance change is checked once, here).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C2

universe w u

section Gen

variable {C C' : Type*} [Category C] [Category C'] [Abelian C] [Abelian C']

/-- Generic: `e₀` (acting as `∘ a`) then `extIsoRight e₁` on the class of `0 → M → X₂ → A → 0`. -/
theorem cls2_gen {h0 h0' hK hI₁ hE hE' : HasExt.{w} C} {A M M' M₁ X₂ : C}
    (e₀ : @Ext.{w} C _ _ h0 A M 1 ≃+ @Ext.{w} C _ _ h0' A M' 1) (a : M ⟶ M')
    (ha : ∀ x, e₀ x = @Ext.comp C _ _ hK _ _ _ _ _ x (@Ext.mk₀ C _ _ hK _ _ a) _ (add_zero 1))
    (e₁ : M' ≅ M₁) (β : M ≅ M₁) (hβ : a ≫ e₁.hom = β.hom)
    {f : M ⟶ X₂} {g : X₂ ⟶ A} {zero : f ≫ g = 0} (hS : (ShortComplex.mk f g zero).ShortExact) :
    (e₀.trans (@extIsoRight C _ _ hI₁ A _ _ e₁ 1)) (@ShortComplex.ShortExact.extClass C _ _ hE _ hS) =
      @ShortComplex.ShortExact.extClass C _ _ hE' _ (ParNec.shortExact_endMod hS β (Iso.refl A)) := by
  rw [AddEquiv.trans_apply, ha, extIsoRight_apply, ← ParNec.extClass_endMod hS β (Iso.refl A), Iso.refl_inv,
    Ext.mk₀_id_comp, ← hβ, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

omit [Abelian C] in
/-- `f ≫ 𝟙 = (a ≫ b) ≫ b⁻¹ ≫ a⁻¹ ≫ f`. -/
theorem comp_id_eq_iso {X Y Z W : C} (a : X ≅ Y) (b : Y ≅ Z) (f : X ⟶ W) :
    f ≫ 𝟙 W = (a.hom ≫ b.hom) ≫ b.inv ≫ a.inv ≫ f := by simp

end Gen

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_ChainA =====
section

/-!
# S4-EtArith-C1, R2b (ChainA): `hcLshEquiv` on extension classes over `c = P1.cptOf j`

* `cBiso : c.ext (cut univ G) ≅ j_! G` (`pushId`, `cutUnivIso`), `cAiso := cBiso ≪≫ lshIso`
  (`≅ j_! j^* j_* G`);
* `cE`: the `RExt` of a short exact `0 → c.ext (cut univ G) → X₂ → Λ → 0` over `c.P`;
* **`hcLsh_cls`**: `hcLshEquiv [S] = [S ∘ cBiso]` (classes as `clsH`; proof: the generic `cls2_gen`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtPBC.EtMV

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

/-- `c.ext (cut univ G) ≅ j_! G` for `c = P1.cptOf j` (`pushId`, `cutUnivIso`). -/
def cBiso : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ G) ≅ (lsh j Λ).obj G :=
  (pushId Λ (P1 k)).app ((lsh j Λ).obj (cut Λ Set.univ G)) ≪≫ (lsh j Λ).mapIso (cutUnivIso G)

/-- `c.ext (cut univ G) ≅ j_! j^* j_* G` (`cBiso`, then `lshIso`). -/
def cAiso : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ G) ≅ (bdSC j G).X₁ :=
  cBiso j ≪≫ lshIso j G

/-- The `RExt` of a short exact `0 → c.ext (cut univ G) → X₂ → Λ → 0` over `c.P` (`c = P1.cptOf j`). -/
abbrev cE {X₂ : EtSh Λ (CurveHn.P1.cptOf j).P} (f : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ G) ⟶ X₂)
    (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P) (zero : f ≫ g = 0) (hS : (ShortComplex.mk f g zero).ShortExact) :
    RExt j G :=
  ⟨_, X₂, f, g, zero, hS, (res j Λ).mapIso (cAiso j) ≪≫ aIso j G⟩

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_PsiK =====
section

/-!
# S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'

* `trI_sig`: `trI` of `P1.cptOfSig` is `e^*(pushId) ≫ pushId⁻¹` (`bcCell_id`);
* `trW_cBiso`: `trW ≫ cBiso = e^*(cBiso) ≫ trJ_G ≫ j_!(φ)`;
* `aP := pullIsoRes ≪≫ res(cAiso) ≪≫ aIso : j^* X₁ ≅ G`, `aP_hom`, `aP_inv` (through `cBiso` and the unit);
* `keyP` (KEY'): `σ^*(aP⁻¹) ≫ sqQ ≫ j^*(trW) ≫ aP = φ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelDat
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtArithA
  RamanujanPetersson.EtLeray

section Gen

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] (τ : k ≃+* k) {A : Type} [CommRing A] [IsDomain A] (τA : A ≃+* A) {Λ : Type} [CommRing Λ] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

/-- `aP : j^* X₁ ≅ G` (`X₁ = c.ext (cut univ G)`): `pullIsoRes`, `res(cAiso)`, `aIso`. -/
def aP (G : EtSh Λ (Spec (CommRingCat.of A))) :
    (pull j Λ).obj (((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ G)) ≅ G :=
  (pullIsoRes j Λ).app _ ≪≫ (res j Λ).mapIso (cAiso j) ≪≫ aIso j G

/-- The inverse of the unit `η_G` of `j_! ⊣ j^*`. -/
def etaI (G : EtSh Λ (Spec (CommRingCat.of A))) : (pull j Λ).obj ((lsh j Λ).obj G) ⟶ G :=
  (pullIsoRes j Λ).hom.app ((lsh j Λ).obj G) ≫ ((asIso (lshAdj j Λ).unit).app G).inv

theorem unit_etaI (G : EtSh Λ (Spec (CommRingCat.of A))) : (lshPullAdj j Λ).unit.app G ≫ etaI j G = 𝟙 G := by
  have e : (lshPullAdj j Λ).unit.app G =
      ((asIso (lshAdj j Λ).unit).app G).hom ≫ (pullIsoRes j Λ).inv.app ((lsh j Λ).obj G) := rfl
  rw [e, etaI, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id]
  rfl

theorem etaI_unit (G : EtSh Λ (Spec (CommRingCat.of A))) : etaI j G ≫ (lshPullAdj j Λ).unit.app G = 𝟙 _ := by
  have e : (lshPullAdj j Λ).unit.app G =
      ((asIso (lshAdj j Λ).unit).app G).hom ≫ (pullIsoRes j Λ).inv.app ((lsh j Λ).obj G) := rfl
  rw [e, etaI, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_app]

section Key

end Key

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_RelEMap =====
section

/-!
# S4-EtArith-C1, R1b (RelEMap): the relative class is invariant under morphisms of extensions

* `relPair_map`, `relClass_map` (algebra): an equivariant map `ψ : E → E'` with `ψ ∘ i = i'` carries the
  relative pair of `(w, w')` to that of `(ψ w, ψ ∘ w')`;
* `RHom E E'`: a morphism of `RExt`s (`θ₁, θ₂` commuting with `f, g` and the identifications on `U`);
* **`RExt.relEOf_map`**: `E'.relEOf (θ₂ ∘ ε) = E.relEOf ε`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.RelDat

section Alg

end Alg

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  {j : Spec (CommRingCat.of A) ⟶ P1 k} [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

/-- **A morphism of extensions** `E ⟶ E'` (both of `Λ_{P¹}` by sheaves restricting to `G`). -/
structure RHom (E E' : RExt j G) where
  /-- on the sub-objects -/
  θ₁ : E.X₁ ⟶ E'.X₁
  /-- on the middle terms -/
  θ₂ : E.X₂ ⟶ E'.X₂
  w₁ : E.f ≫ θ₂ = θ₁ ≫ E'.f
  w₂ : θ₂ ≫ E'.g = E.g
  wa : (res j Λ).map θ₁ ≫ E'.a.hom = E.a.hom

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_RelEPhi =====
section

/-!
# S4-EtArith-C1, R1c (RelEPhi): `Φ [E] = relE E` for ANY extension `0 → X₁ → E → Λ_{P¹} → 0`

* (any abelian category with enough injectives) `toInj`, `sOf`, `toPbHom`: a short exact `S` maps to the
  pull-back `pbSES (sOf hS)` of the injective presentation of `S.X₁` by a map that is the identity on the
  ends; **`extClass_eq_pb`**: `[S] = [pbSES (sOf hS)]`;
* `epsS_unique`, `isZero_bdX₁`; **`relD_eq_relE_of`**: `relD s = relE E` for any `RExt` `E` with a map
  `θ : E.X₂ ⟶ (pbSES s).X₂` over `Λ_{P¹}` compatible with the subobjects on `U`;
* `mkE`: an `RExt` with sub-object `X₁ = j_! j^* j_* G` (`aIso`); **`PhiHom_eq_relE`**:
  `PhiHom j K hG [S] = (mkE S).relE K hG`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.RelDat

universe w v u

section Gen

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

/-- The `RExt` of a short exact `0 → j_! j^* j_* G → X₂ → Λ_{P¹} → 0` (identification `aIso`). -/
abbrev mkE {X₂ : EtSh Λ (P1 k)} (f : (bdSC j G).X₁ ⟶ X₂) (g : X₂ ⟶ unitSh Λ (P1 k)) (zero : f ≫ g = 0)
    (hS : (ShortComplex.mk f g zero).ShortExact) : RExt j G :=
  ⟨_, X₂, f, g, zero, hS, aIso j G⟩

end RamanujanPetersson.EtArithC1

end

end


