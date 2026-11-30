-- Prove2me | Definitions.hex_7a.hex_ce.Def_RPLib_FX_EtPBCC3_013
-- name    : RPLib_FX_EtPBCC3_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T07:52:48.863197+00:00
-- url     : https://prove2.me/theorems/7ace2a50-5836-518d-b69e-f67c98b404dc
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 013
-- statement:
--   File 013 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
--   * `S4.Def_RP_EtCompact_P1H0`: S4-EtCompact, part 30: `H^0_c(A^1, Λ) = 0` and `H^1_c(A^1, Λ) ≃ H^1(P^1, Λ)` (O8a, file 4)
--   * `S4.Def_RP_EtCompact_An`: S4-EtCompact, part 16: affine spaces `A^n ⊆ (P^1)^n` (O6, explicit compactifications)
--   * `S4.Def_RP_EtPBC_C2_Tow`: S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)
--   * `S4.Def_RP_EtPBC_B_RshA`: S4-EtPBC-B, D2: `P4` for the relative affine line and the coordinate projections of `A^n`
--   * `S4.Def_RP_EtLeray_An`: S4-EtLeray, part 14: compact-support Leray for `A^(n+1) ⟶ A^n` (O4)
--   * `S4.Def_RP_EtPBC_C3_An1`: S4-EtPBC-C3, part 10: `A^1` as `An K 1`
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_09.hex_ec.Def_RPLib_FX_EtPBCC3_009

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 013

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
* `S4.Def_RP_EtCompact_P1H0`: S4-EtCompact, part 30: `H^0_c(A^1, Λ) = 0` and `H^1_c(A^1, Λ) ≃ H^1(P^1, Λ)` (O8a, file 4)
* `S4.Def_RP_EtCompact_An`: S4-EtCompact, part 16: affine spaces `A^n ⊆ (P^1)^n` (O6, explicit compactifications)
* `S4.Def_RP_EtPBC_C2_Tow`: S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)
* `S4.Def_RP_EtPBC_B_RshA`: S4-EtPBC-B, D2: `P4` for the relative affine line and the coordinate projections of `A^n`
* `S4.Def_RP_EtLeray_An`: S4-EtLeray, part 14: compact-support Leray for `A^(n+1) ⟶ A^n` (O4)
* `S4.Def_RP_EtPBC_C3_An1`: S4-EtPBC-C3, part 10: `A^1` as `An K 1`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Pres =====
section

/-!
# S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`

`cutWV W V F` only depends on the locally closed set `W ∩ Vᶜ` (up to a canonical chain of stalkwise
isomorphisms). So `HcSet S F n := H^n(X, cut S F)` (`cut` from `Def_RP_EtSheaves_CutSet`, which is
`cutWV (cutOpen S) (cutCompl S)`) is computed by any presentation `S = W ∩ Vᶜ`, and the excision
long exact sequence holds for every locally closed `S` and open `O`:
`… → H^n_c(S ∩ O) → H^n_c(S) → H^n_c(S \ O) → H^(n+1)_c(S ∩ O) → …` (E0Probe P2 in subset form).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

section Pres

end Pres

section HcSet

end HcSet

section SetExc

variable (F : EtSh Λ X) {S : Set X} (hS : IsLocallyClosed S) (O : X.Opens)

/-- Extension by zero `H^n_c(S ∩ O) → H^n_c(S)`. -/
def extO (n : ℕ) : HcSet Λ (S ∩ (O : Set X)) F n →+ HcSet Λ S F n :=
  ((hcSetEquiv F (wvSet_cut hS) n).symm.toAddMonoidHom.comp (Hmap Λ (excComplex (cutOpen S) (le_sup_left : cutCompl S ≤ cutCompl S ⊔ O) F).f n)).comp
    (hcSetEquiv F (wvSet_U hS O) n).toAddMonoidHom

end SetExc

end RamanujanPetersson.EtCompact

end

end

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

end Res

section P1

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ]

/-- `H^0(P^1, cut (univ ∩ A^1) Λ) = 0`: a global section vanishes at `∞`, hence everywhere (`P^1` connected). -/
theorem P1.hcA1_zero_eq_zero
    (e : HcSet Λ (Set.univ ∩ ((chartA1 K).opensRange : Set (P1 K))) (unitSh Λ (P1 K)) 0) : e = 0 := by
  apply (Abelian.Ext.addEquiv₀ (X := unitSh Λ (P1 K))
    (Y := cut Λ (Set.univ ∩ ((chartA1 K).opensRange : Set (P1 K))) (unitSh Λ (P1 K)))).injective
  rw [map_zero]
  have hs : IsZero (((geomPtAt (P1.infPt K)).stalkF Λ).obj
      (cut Λ (Set.univ ∩ ((chartA1 K).opensRange : Set (P1 K))) (unitSh Λ (P1 K)))) :=
    isZero_stalk_cut _ _ _ (by rw [center_geomPtAt]; exact fun h => P1.infPt_not_mem_range K h.2)
  have hm : Mono (openCutι Λ (chartA1 K).opensRange (unitSh Λ (P1 K))) := mono_openCutι _ _
  refine (Iso.cancel_iso_hom_right _ _ (cutOpenIso (chartA1 K).opensRange (unitSh Λ (P1 K)))).1
    ((cancel_mono (openCutι Λ (chartA1 K).opensRange (unitSh Λ (P1 K)))).1
      (stalk_faithful (isLisse_unitSh (Λ := Λ) (X := P1 K)) (isLisse_unitSh (Λ := Λ) (X := P1 K)).isLocConst
        (geomPtAt (P1.infPt K)) ?_))
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  exact congrArg (fun t => t ≫ _) (hs.eq_of_tgt _ _)

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_An =====
section

/-!
# S4-EtCompact, part 16: affine spaces `A^n ⊆ (P^1)^n` (O6, explicit compactifications)

`Cpt.ofProper f`: the trivial compactification of a proper map. `AnData K n` builds, by induction,
`A^(n+1) := A^1 ×_K A^n` with its structure map to `Spec K` and the product compactification
`A^(n+1) ⊆ P^1 ×_K (P^1)^n` (`Cpt.prod`). `An K n`, `An.toSpecK K n`, `An.cpt K n`; the coordinate projection
`An.proj K n : A^(n+1) ⟶ A^n` (forgetting the new coordinate) is compactified by the `P^1`-bundle
`An.projCpt K n : Cpt (An.proj K n)` (`A1.cptOver`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

universe u

namespace Cpt

end Cpt

variable (K : Type u) [Field K]

/-- `A^n` over `K`, its structure map and its compactification `A^n ⊆ (P^1)^n`. -/
def AnData : ℕ → Σ X : Scheme.{u}, Σ f : X ⟶ Spec (CommRingCat.of K), Cpt f
  | 0 => ⟨Spec (CommRingCat.of K), 𝟙 _, Cpt.ofProper _⟩
  | n + 1 => ⟨pullback (A1.toSpecK K) (AnData n).2.1, pullback.snd _ _ ≫ (AnData n).2.1,
      (A1.cpt K).prod (AnData n).2.2⟩

/-- The affine space `A^n_K` (`A^0 = Spec K`, `A^(n+1) = A^1 ×_K A^n`). -/
abbrev An (n : ℕ) : Scheme.{u} := (AnData K n).1

/-- The structure map `A^n_K ⟶ Spec K`. -/
abbrev An.toSpecK (n : ℕ) : An K n ⟶ Spec (CommRingCat.of K) := (AnData K n).2.1

/-- **The compactification `A^n_K ⊆ (P^1_K)^n → Spec K`.** -/
abbrev An.cpt (n : ℕ) : Cpt (An.toSpecK K n) := (AnData K n).2.2

/-- The coordinate projection `A^(n+1) ⟶ A^n`. -/
abbrev An.proj (n : ℕ) : An K (n + 1) ⟶ An K n := pullback.snd (A1.toSpecK K) (An.toSpecK K n)

theorem An.proj_toSpecK (n : ℕ) : An.proj K n ≫ An.toSpecK K n = An.toSpecK K (n + 1) := rfl

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPBC_C2_Tow =====
section

/-! # S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)

`IsTower K gS h` for `h : Y ⟶ S`: generated by `qV K gS : P^1_S ⟶ S`, `qV K (h ≫ gS) ≫ h` and precomposition
with isomorphisms. Tower maps are proper, have Noetherian source over a Noetherian `S`, are `PBCGood` at every
`K`-rational geometric point (`IsTower.good`), are stable under base change (`IsTower.baseChange`) and under
composition of towers (`IsTower.comp`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.Z3

section Def

end Def

section Good

end Good

section BC

end BC

section Shapes
variable (K : Type) [Field K]

/-- `An.cpt K (n+1)` (`A^(n+1) ⊆ (P^1)^(n+1)`) is a tower Cpt. -/
theorem isTower_An : (n : ℕ) → IsTower K (𝟙 (Spec (CommRingCat.of K))) (An.cpt K (n + 1)).fbar
  | 0 => by
    change IsTower K (𝟙 _) (pullback.snd (P1.toSpecK K) (𝟙 _) ≫ 𝟙 _)
    rw [Category.comp_id]; exact IsTower.base
  | n + 1 => (isTower_An n).step_of_eq _ (Category.comp_id _).symm

end Shapes

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtPBC_B_RshA =====
section

/-!
# S4-EtPBC-B, D2: `P4` for the relative affine line and the coordinate projections of `A^n`

* `rshriek_stalk_A1`: `(R^q f_! F)_s ≃+ H^q_c(X_s, F|X_s)` for `f : A^1_S ⟶ S` with its compactification
  `A1.cptOver K gS` (`P^1_S`), at `K`-rational `s` (`good_qV`);
* instances `IsNoetherian (An K n)`, `LocallyOfFiniteType (An.toSpecK K n)`;
* **`rshriek_stalk_An`**: the same for the coordinate projection `A^(n+1) ⟶ A^n` (`An.projCpt`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.Z3

section A1

end A1

section An

variable (K : Type) [Field K]

theorem an_noeth_loft : ∀ n : ℕ, IsNoetherian (An K n) ∧ LocallyOfFiniteType (An.toSpecK K n)
  | 0 => ⟨(inferInstance : IsNoetherian (Spec (CommRingCat.of K))),
      (inferInstance : LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of K))))⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := an_noeth_loft n
    refine ⟨(?_ : IsNoetherian (pullback (A1.toSpecK K) (An.toSpecK K n))),
      (inferInstance : LocallyOfFiniteType (pullback.snd (A1.toSpecK K) (An.toSpecK K n) ≫ An.toSpecK K n))⟩
    exact { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }

instance isNoetherian_An (n : ℕ) : IsNoetherian (An K n) := (an_noeth_loft K n).1

instance locallyOfFiniteType_An (n : ℕ) : LocallyOfFiniteType (An.toSpecK K n) := (an_noeth_loft K n).2

end An

section AnProj

end AnProj

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtLeray_An =====
section

/-!
# S4-EtLeray, part 14: compact-support Leray for `A^(n+1) ⟶ A^n` (O4)

`An.cpt K (n + 1) = (A1.cpt K).prod (An.cpt K n)` and `An.projCpt K n = (A1.cpt K).baseChange (An.toSpecK K n)`,
so `hcLerayEquiv` applies; proper base change at the closed points comes from `EtPBC.good_cptOver`.
* `anZ_noeth_loft`: the closures `Z_n` are Noetherian and of finite type over `K`;
* `good_an`: `PBCGood` for `P^1 ×_K Z_n ⟶ Z_n` at every closed point;
* **`anLerayEquiv`**: `H^k_c(A^n, R^i pr_! F) ≃+ H^(k+i)_c(A^(n+1), F)` when `R^q pr_! F = 0` for `q ≠ i`;
* **`isZero_rshriek_an`**: `R^q pr_! F = 0` once the compact-support cohomology of the fibres over the closed
  points vanishes in degree `q`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtLeray

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

variable (K : Type) [Field K]

/-- The closures `Z_n` of the compactifications of `A^n` are Noetherian and of finite type over `K`. -/
theorem anZ_noeth_loft :
    ∀ n : ℕ, IsNoetherian (An.cpt K n).Z ∧ LocallyOfFiniteType ((An.cpt K n).i ≫ (An.cpt K n).fbar)
  | 0 => ⟨(inferInstance : IsNoetherian (Spec (CommRingCat.of K))),
      (inferInstance : LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of K)) ≫ 𝟙 (Spec (CommRingCat.of K))))⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := anZ_noeth_loft n
    refine ⟨(?_ : IsNoetherian (pullback ((A1.cpt K).i ≫ (A1.cpt K).fbar)
        ((An.cpt K n).i ≫ (An.cpt K n).fbar))),
      (inferInstance : LocallyOfFiniteType (prodI (A1.cpt K) (An.cpt K n) ≫
        pullback.snd (A1.cpt K).fbar (An.cpt K n).fbar ≫ (An.cpt K n).fbar))⟩
    exact { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtPBC_C3_An1 =====
section

/-!
# S4-EtPBC-C3, part 10: `A^1` as `An K 1`

`An.cpt K 1 = (A1.cpt K).prod (Cpt.ofProper (𝟙 _))` and `An.projCpt K 0 = (A1.cpt K).baseChange (𝟙 _)` are two
compactifications of `A^1_K ⟶ Spec K`:

* `prodIdIso c : CptIso (c.prod (Cpt.ofProper (𝟙 B))) (c.baseChange (𝟙 B))` (identities, `pullback.map` on the closures);
* **`an1Iso K : CptIso (An.cpt K 1) (An.projCpt K 0)`**;
* **`an1RIso`**: `R^q (An.cpt K 1)_! F ≅ R^q (An.projCpt K 0)_! F` (`cptTr`, `pullIdIso`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtLeray

universe u

section Gen

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- `c.prod (Cpt.ofProper (𝟙 B))` and `c.baseChange (𝟙 B)` are isomorphic compactification data. -/
def prodIdIso : CptIso (c.prod (Cpt.ofProper (𝟙 B))) (c.baseChange (𝟙 B)) where
  eX := Iso.refl _
  eB := Iso.refl _
  eZ := pullback.congrHom rfl (Category.id_comp _)
  eP := Iso.refl _
  hj := by
    apply pullback.hom_ext <;>
      simp only [Cpt.prod, Cpt.baseChange, Cpt.ofProper, pullback.congrHom, asIso_hom, pullback.map, Category.assoc,
        pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Iso.refl_hom,
        Category.id_comp, Category.comp_id]
  hi := by
    apply pullback.hom_ext <;>
      simp only [Cpt.prod, Cpt.baseChange, Cpt.ofProper, pullback.congrHom, asIso_hom, pullback.map, Category.assoc,
        pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Iso.refl_hom,
        Category.id_comp, Category.comp_id]
  hf := by simp [Cpt.prod, Cpt.baseChange, Cpt.ofProper]

end Gen

end RamanujanPetersson.EtPBC.C3

end

end


