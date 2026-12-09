-- Prove2me | Definitions.hex_52.hex_c1.Def_RPLib_FX_EtH2W_004
-- name    : RPLib_FX_EtH2W_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:03:37.813675+00:00
-- url     : https://prove2.me/theorems/52c12d74-fc37-559c-8336-e81edeff55d8
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 004
-- statement:
--   File 004 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Lsh`: S4-EtSheaves, part 12: extension by zero `j_!`
--   * `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
--   * `S4.Def_RP_EtSheaves_LshFF`: S4-EtSheaves, part 13: `j_!` is fully faithful for a monomorphism `j`
--   * `S4.Def_RP_EtSheaves_Closed`: S4-EtSheaves, part 14: `i_*` vanishes off `Z`
--   * `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
--   * `S4.Def_RP_EtSheaves_LiftRing`: S4-EtSheaves, part 17: lifting standard etale algebras along a surjection
--   * `S4.Def_RP_EtSheaves_LiftFull`: S4-EtSheaves, part 16: base change along a closed immersion is locally full
--   * `S4.Def_RP_EtSheaves_LiftSch`: S4-EtSheaves, part 18: base change along a closed immersion is cover dense
--   * `S4.Def_RP_EtCompact_P1`: S4-EtCompact, part 11: the projective line `P^1_K = Proj K[X₀, X₁]` (O6, explicit compactifications)
--   * `S4.Def_RP_EtCompact_A1`: S4-EtCompact, part 12: the affine line inside `P^1` (O6, explicit compactifications)
--   * `S4.Def_RP_EtCompact_P1Pts`: S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtCompact_Spread`: S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse
--   * `S4.Def_RP_EtCompact_A1Hc`: S4-EtCompact, part 29: `H^*_c(A^1, Λ)` inside `P^1` (O8a, file 3)
--   * `S4.Def_RP_EtCompact_P1Cover`: S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)
--   * `S4.Def_RP_EtCompact_ExtInj`: S4-EtCompact, E1a (O7b): extending sections of point-supported sheaves along injective étale arrows
--   * `S4.Def_RP_EtCompact_P1Cl`: S4-EtCompact, E0 (O7b): closed points of `P¹`
--   * `S4.Def_RP_EtCompact_StkTr`: S4-EtCompact, E2 (O7b): stalks along an open immersion
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_ResPt`: S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`
--   * `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
--   * `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_DecSep`: S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group
--   * `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
--   * `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
--   * `S4.Def_RP_AbsWild_Res`: S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`
--   * `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
--   * `S4.Def_RP_AbsWild_Def`: S4-AbsWild, part 7 (Def): the pro-`p` wild inertia `Pw0 ⊆ Gal(Ω/K)`
--   * `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
--   * `S4.Def_RP_EtFinite_LGerm`: S4-EtFinite, part LGerm: germs of restricted sections at closed points (D1 step T1b (ii))
--   * `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
--   * `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
--   * `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
--   * `S4.Def_RP_EtH2W_IFix`: S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood
--   * `S4.Def_RP_EtH2W_IFld`: S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)
--   * `S4.Def_RP_EtH2W_Thm`: S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts
--   * `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
--   * `S4.Def_RP_EtH2W_IStk`: S4-EtH2-W (b) INERT-ET, part 5: the generic stalk of an étale chart, Galois-equivariantly
--   * `S4.Def_RP_EtH2W_IStab`: S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_f7.hex_86.Def_RPLib_FX_EtH2W_001
import Definitions.hex_1d.hex_61.Def_RPLib_FX_EtH2W_002
import Definitions.hex_26.hex_aa.Def_RPLib_FX_EtH2W_003

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 004

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Lsh`: S4-EtSheaves, part 12: extension by zero `j_!`
* `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
* `S4.Def_RP_EtSheaves_LshFF`: S4-EtSheaves, part 13: `j_!` is fully faithful for a monomorphism `j`
* `S4.Def_RP_EtSheaves_Closed`: S4-EtSheaves, part 14: `i_*` vanishes off `Z`
* `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
* `S4.Def_RP_EtSheaves_LiftRing`: S4-EtSheaves, part 17: lifting standard etale algebras along a surjection
* `S4.Def_RP_EtSheaves_LiftFull`: S4-EtSheaves, part 16: base change along a closed immersion is locally full
* `S4.Def_RP_EtSheaves_LiftSch`: S4-EtSheaves, part 18: base change along a closed immersion is cover dense
* `S4.Def_RP_EtCompact_P1`: S4-EtCompact, part 11: the projective line `P^1_K = Proj K[X₀, X₁]` (O6, explicit compactifications)
* `S4.Def_RP_EtCompact_A1`: S4-EtCompact, part 12: the affine line inside `P^1` (O6, explicit compactifications)
* `S4.Def_RP_EtCompact_P1Pts`: S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)
* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtCompact_Spread`: S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse
* `S4.Def_RP_EtCompact_A1Hc`: S4-EtCompact, part 29: `H^*_c(A^1, Λ)` inside `P^1` (O8a, file 3)
* `S4.Def_RP_EtCompact_P1Cover`: S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)
* `S4.Def_RP_EtCompact_ExtInj`: S4-EtCompact, E1a (O7b): extending sections of point-supported sheaves along injective étale arrows
* `S4.Def_RP_EtCompact_P1Cl`: S4-EtCompact, E0 (O7b): closed points of `P¹`
* `S4.Def_RP_EtCompact_StkTr`: S4-EtCompact, E2 (O7b): stalks along an open immersion
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_ResPt`: S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`
* `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
* `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_DecSep`: S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group
* `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
* `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
* `S4.Def_RP_AbsWild_Res`: S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`
* `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
* `S4.Def_RP_AbsWild_Def`: S4-AbsWild, part 7 (Def): the pro-`p` wild inertia `Pw0 ⊆ Gal(Ω/K)`
* `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
* `S4.Def_RP_EtFinite_LGerm`: S4-EtFinite, part LGerm: germs of restricted sections at closed points (D1 step T1b (ii))
* `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
* `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
* `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
* `S4.Def_RP_EtH2W_IFix`: S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood
* `S4.Def_RP_EtH2W_IFld`: S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)
* `S4.Def_RP_EtH2W_Thm`: S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts
* `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
* `S4.Def_RP_EtH2W_IStk`: S4-EtH2-W (b) INERT-ET, part 5: the generic stalk of an étale chart, Galois-equivariantly
* `S4.Def_RP_EtH2W_IStab`: S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs
* `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_Lsh =====
section

/-!
# S4-EtSheaves, part 12: extension by zero `j_!`

For an etale `j : U ⟶ X`, `lsh j Λ = j_!` is the left adjoint of restriction `res j ≅ j^*`
(`Functor.sheafPullback` along `etComp j`, with the universe trick used for `push`).
Stalks: `(j_! G)_(t ≫ j) ≅ G_t` when `j` is a monomorphism (an open immersion), and
`(j_! G)_s = 0` when the centre of `s` is not in the image of `j`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

section Lsh

variable (Λ : Type u) [CommRing Λ]

instance : (affComp j).IsContinuous (Scheme.AffineEtale.topology U) X.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ _ U.smallEtaleTopology _

instance (V : (X.Etale)ᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (affComp j).op V) (ModuleCat.{u} Λ) :=
  hasColimitsOfShape_of_essentiallySmall.{u} _ _

instance (F : (U.AffineEtale)ᵒᵖ ⥤ ModuleCat.{u} Λ) : (affComp j).op.HasLeftKanExtension F := by
  have : (affComp j).op.HasPointwiseLeftKanExtension F := fun _ => inferInstance
  infer_instance

instance : (res j Λ).IsRightAdjoint := by
  have h1 : ((affComp j).sheafPushforwardContinuous (ModuleCat.{u} Λ)
      (Scheme.AffineEtale.topology U) X.smallEtaleTopology).IsRightAdjoint := inferInstance
  have h2 : (res j Λ ⋙ (Scheme.AffineEtale.Spec U).sheafPushforwardContinuous (ModuleCat.{u} Λ)
      (Scheme.AffineEtale.topology U) U.smallEtaleTopology).IsRightAdjoint := h1
  exact (Functor.isRightAdjoint_comp_iff_left _ _).1 h2

end Lsh

section Stalks

/-- The categories of elements of the two fibre functors agree. -/
def lshElemEquiv [Mono j] (t : GeomPt U) :
    t.point.fiber.Elements ≌ (etComp j ⋙ (t.map j).point.fiber).Elements :=
  (CategoryOfElements.structuredArrowEquivalence _).trans
    ((StructuredArrow.mapNatIso (lshFiberIso j t)).trans
      (CategoryOfElements.structuredArrowEquivalence _).symm)

end Stalks

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Hom =====
section

/-!
# S4-EtSheaves, part 7: the internal Hom of etale sheaves

For etale sheaves `F`, `G` of `Λ`-modules on `X`, `homSh F G` is the sheaf `V ↦ Hom(F|_V, G|_V)`
(Mathlib's `presheafHom`: morphisms of the restrictions to `Over V`), shrunk to `Type u`. These hom
sets are small because `Over V ≌ V.left.Etale` (`overOf`) and etale sheaves on `V.left` form a
Grothendieck abelian category. `dualSh F = Hom(F, Λ_X)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}}

instance (V : X.Etale) : (overOf V).Faithful where
  map_injective {_ _} _ _ h := MorphismProperty.Over.Hom.ext (congrArg (fun f => f.left.left) h)

instance (V : X.Etale) : (overOf V).Full where
  map_surjective {_ _} ψ := ⟨MorphismProperty.Over.homMk ψ.left.left
    (congrArg (fun f => f.left) (Over.w ψ)) trivial,
    Over.OverMorphism.ext (MorphismProperty.Over.Hom.ext rfl)⟩

instance (V : X.Etale) : (overOf V).EssSurj where
  mem_essImage T := by
    have h : T.hom.left ≫ (etId V.left).hom ≫ V.hom = T.left.hom := by
      change T.hom.left ≫ 𝟙 V.left ≫ V.hom = T.left.hom
      rw [Category.id_comp]
      exact MorphismProperty.Over.w T.hom
    refine ⟨etLift V.hom (W := etId V.left) T.left T.hom.left h, ⟨Over.isoMk
      (MorphismProperty.Over.isoMk (Iso.refl _) ?_) ?_⟩⟩
    · exact (Category.id_comp _).trans h.symm
    · exact MorphismProperty.Over.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_LshFF =====
section

/-!
# S4-EtSheaves, part 13: `j_!` is fully faithful for a monomorphism `j`

For an etale monomorphism `j : U ⟶ X` (an open immersion), `etComp j` is fully faithful, so the
counit of `res j ⊣ j_*` is an isomorphism; by the adjoint triple `j_! ⊣ j^* ⊣ j_*` the unit
`G ⟶ j^* j_! G` is an isomorphism. Hence `j^*` of the counit `j_! j^* F ⟶ F` is an isomorphism,
and so is its stalk at every geometric point over `U`; the counit is a monomorphism when `j` is
an open immersion (its stalks off `U` vanish).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

section Mono

variable [Mono j]

variable (Λ : Type u) [CommRing Λ]

instance isIso_resAdj_counit : IsIso (resAdj j Λ).counit := by
  have := Functor.isContinuous_comp (etComp j) (etPull j) U.smallEtaleTopology
    X.smallEtaleTopology U.smallEtaleTopology
  exact (resAdj j Λ).isIso_counit_of_iso
    (Functor.sheafPushforwardContinuousId' (asIso (etCompAdj j).unit).symm (ModuleCat.{u} Λ)
      U.smallEtaleTopology)

end Mono

section OpenImm

end OpenImm

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Closed =====
section

/-!
# S4-EtSheaves, part 14: `i_*` vanishes off `Z`

For `i : Z ⟶ X` and an etale `j : U ⟶ X` whose image misses the image of `i`, the restriction
`j^* i_* G` is the zero sheaf: its values are those of `G` on the empty schemes `W ×_X Z`.
Hence the stalks of `i_* G` vanish at geometric points outside the (closed) image of `i`, every
map `j_! G' ⟶ i_* G` is zero, and `j_! j^* F ⟶ F ⟶ i_* i^* F` is a complex.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

variable {Z U X : Scheme.{u}} (i : Z ⟶ X) (j : U ⟶ X) [Etale j]

/-- **`j^* i_* G = 0`** when the images of `j` and `i` are disjoint. -/
theorem isZero_res_push (h : Disjoint (Set.range j) (Set.range i)) (G : EtSh Λ Z) :
    IsZero ((res j Λ).obj ((push i Λ).obj G)) :=
  isZero_of_isZero_obj Λ _ (fun W => isZero_obj_of_isEmpty Λ G _ (isEmpty_etPull_etComp i j h W))

/-- **Stalks of `i_*` vanish over `U`** (`j` an etale mono whose image misses that of `i`). -/
theorem push_stalk_isZero [Mono j] (h : Disjoint (Set.range j) (Set.range i)) (t : GeomPt U)
    (G : EtSh Λ Z) : IsZero (((t.map j).stalkF Λ).obj ((push i Λ).obj G)) :=
  (Functor.map_isZero (t.stalkF Λ) (isZero_res_push Λ i j h G)).of_iso
    ((resStalkIso j Λ t).app ((push i Λ).obj G)).symm

theorem disjoint_complOpens [IsClosedImmersion i] :
    Disjoint (Set.range (complOpens i).ι) (Set.range i) := by
  rw [range_complOpens_ι]
  exact disjoint_compl_left

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_HomConst =====
section

/-!
# S4-EtSheaves, part 8: the internal Hom out of a constant sheaf

`Hom(M_X, G) ≅ Hom_Λ(M, G(-))` (`homConstIso`): over `V`, a map `M_V → G|_V` is the same as a map
from the constant presheaf (the sheafification unit restricts to a `J.W`-map on `V`, because
`etComp` is cocontinuous), and a map out of a constant presheaf on `Over V` is its value at the
terminal object `V`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

/-- Restriction along an etale `g` keeps `J.W` (whiskering by the cocontinuous `etComp g`
preserves locally bijective maps). -/
theorem etW_whisker {U : Scheme.{u}} (g : U ⟶ X) [Etale g] {P Q : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ}
    (f : P ⟶ Q) (hf : X.smallEtaleTopology.W f) :
    U.smallEtaleTopology.W (Functor.whiskerLeft (etComp g).op f) := by
  rw [GrothendieckTopology.W_iff_isLocallyBijective] at hf ⊢
  obtain ⟨h1, h2⟩ := hf
  have := h1
  have := h2
  exact ⟨Presheaf.isLocallyInjective_whisker U.smallEtaleTopology X.smallEtaleTopology (etComp g) f,
    Presheaf.isLocallySurjective_whisker U.smallEtaleTopology X.smallEtaleTopology (etComp g) f⟩

variable (M : ModuleCat.{u} Λ) (G : EtSh Λ X)

theorem homEquiv_constUnitOver (V : X.Etale) (α : HomOver (constSh Λ X M) G V) :
    (constantPresheafAdj (ModuleCat.{u} Λ) (Over.mkIdTerminal (X := V))).homEquiv
      M ((Over.forget V).op ⋙ G.obj) (constUnitOver M V ≫ α) =
        constUnit M V ≫ α.app (op (Over.mk (𝟙 V))) := by
  rw [Adjunction.homEquiv_unit]
  exact Category.id_comp _

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_LiftRing =====
section

/-!
# S4-EtSheaves, part 17: lifting standard etale algebras along a surjection

If `A → R` is surjective and `S` is a standard etale `R`-algebra, there is a standard etale
`A`-algebra `P.Ring` with `S ≃ₐ[R] R ⊗[A] P.Ring`: lift `f` to a monic `F`, lift `g` to any `G`
and use the pair `(F, G * F')`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial TensorProduct

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
  (hφ : Function.Surjective (algebraMap A R)) (Q : StandardEtalePair R)

include hφ

/-- The lifted standard etale pair `(F, G * F')`. -/
def liftPair : StandardEtalePair A where
  f := (exists_monic_lift hφ Q).choose
  monic_f := (exists_monic_lift hφ Q).choose_spec.2
  g := (map_surjective _ hφ Q.g).choose * derivative (exists_monic_lift hφ Q).choose
  cond := ⟨(map_surjective _ hφ Q.g).choose, 0, 1, by ring⟩

theorem liftPair_map_f : ((liftPair hφ Q).map (algebraMap A R)).f = Q.f :=
  (exists_monic_lift hφ Q).choose_spec.1

theorem liftPair_map_g : ((liftPair hφ Q).map (algebraMap A R)).g = Q.g * derivative Q.f := by
  simp only [StandardEtalePair.map_g, liftPair, Polynomial.map_mul,
    (map_surjective _ hφ Q.g).choose_spec]
  rw [← derivative_map, (exists_monic_lift hφ Q).choose_spec.1]

/-- `(P.map φ).Ring ≃ₐ[R] Q.Ring`. -/
def liftEquiv : ((liftPair hφ Q).map (algebraMap A R)).Ring ≃ₐ[R] Q.Ring := by
  set P := (liftPair hφ Q).map (algebraMap A R)
  have h1 : Q.HasMap P.X := by
    have h := P.hasMap_X
    refine ⟨?_, ?_⟩
    · rw [← liftPair_map_f hφ Q]; exact h.1
    · have h2 := h.2
      rw [liftPair_map_g hφ Q, map_mul] at h2
      exact isUnit_of_mul_isUnit_left h2
  have h2 : P.HasMap Q.X := by
    have h := Q.hasMap_X
    refine ⟨?_, ?_⟩
    · rw [liftPair_map_f hφ Q]; exact h.1
    · rw [liftPair_map_g hφ Q, map_mul]
      exact h.2.mul h.isUnit_derivative_f
  exact AlgEquiv.ofAlgHom (P.lift Q.X h2) (Q.lift P.X h1)
    (Q.hom_ext (by simp)) (P.hom_ext (by simp))

/-- **Lifting standard etale algebras along a surjection.** -/
theorem exists_lift_standardEtale (S : Type u) [CommRing S] [Algebra R S]
    [Algebra.IsStandardEtale R S] :
    ∃ P : StandardEtalePair A, Nonempty (S ≃ₐ[R] R ⊗[A] P.Ring) := by
  let Q' : StandardEtalePresentation R S :=
    Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  let P := liftPair hφ Q'.P
  let Pp : StandardEtalePresentation A P.Ring :=
    ⟨P, P.X, P.hasMap_X, by simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩
  exact ⟨P, ⟨Q'.equivRing.trans ((liftEquiv hφ Q'.P).symm.trans
    (Pp.baseChange (T := R)).equivRing.symm)⟩⟩

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_LiftFull =====
section

/-!
# S4-EtSheaves, part 16: base change along a closed immersion is locally full

Let `i : Z ⟶ X` be a closed immersion and `f : U_Z ⟶ V_Z` a morphism of etale `Z`-schemes between
base changes of etale `X`-schemes. The graph of `f` is a section of the etale map
`(U ×_X V)_Z ⟶ U_Z`, hence an open immersion. Its image is open in the closed subscheme
`(U ×_X V)_Z` of `U ×_X V`, so it is cut out by an open `O ⊆ U ×_X V`. Over `O` the two
projections to `U` and `V` restrict on `O_Z` to `τ` and `τ ≫ f`, and `τ` is surjective. Hence
`etPull i` is locally full for the small etale topology of `Z`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

/-- A section of an etale morphism is an open immersion. -/
theorem isOpenImmersion_of_section {A B : Scheme.{u}} (σ : A ⟶ B) (p : B ⟶ A) [Etale p]
    (h : σ ≫ p = 𝟙 A) : IsOpenImmersion σ := by
  have : IsOpenImmersion (σ ≫ p) := by rw [h]; infer_instance
  exact MorphismProperty.of_postcomp (W := @IsOpenImmersion)
    (W' := @LocallyOfFiniteType ⊓ @FormallyUnramified) σ p ⟨inferInstance, inferInstance⟩ this

variable {Z X : Scheme.{u}} (i : Z ⟶ X) {U V : X.Etale}
  (f : (etPull i).obj U ⟶ (etPull i).obj V)

/-- The graph of `f`, a section of `(U ×_X V)_Z ⟶ U_Z`. -/
def graphSec : pullback U.hom i ⟶ pullback (prodHom U V) i :=
  pullback.lift (pullback.lift (pullback.fst U.hom i) (f.left ≫ pullback.fst V.hom i)
      (pullback.condition.trans (by
        rw [← etPull_hom_w i f, Category.assoc, Category.assoc, ← pullback.condition])))
    (pullback.snd U.hom i) (by
      show _ ≫ pullback.fst U.hom V.hom ≫ U.hom = _
      rw [← Category.assoc, pullback.lift_fst]
      exact pullback.condition)

/-- The projection `(U ×_X V)_Z ⟶ U_Z`. -/
def prU (U V : X.Etale) : pullback (prodHom U V) i ⟶ pullback U.hom i :=
  pullback.lift (pullback.fst _ i ≫ pullback.fst U.hom V.hom) (pullback.snd _ i) (by
    rw [Category.assoc]; exact pullback.condition)

/-- The projection `(U ×_X V)_Z ⟶ V_Z`. -/
def prV (U V : X.Etale) : pullback (prodHom U V) i ⟶ pullback V.hom i :=
  pullback.lift (pullback.fst _ i ≫ pullback.snd U.hom V.hom) (pullback.snd _ i) (by
    rw [Category.assoc, ← pullback.condition (f := U.hom) (g := V.hom)]; exact pullback.condition)

theorem graphSec_prU : graphSec i f ≫ prU i U V = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, prU, pullback.lift_fst, ← Category.assoc, graphSec, pullback.lift_fst,
      pullback.lift_fst, Category.id_comp]
  · rw [Category.assoc, prU, pullback.lift_snd, graphSec, pullback.lift_snd, Category.id_comp]

theorem graphSec_prV : graphSec i f ≫ prV i U V = f.left := by
  apply pullback.hom_ext
  · rw [Category.assoc, prV, pullback.lift_fst, ← Category.assoc, graphSec, pullback.lift_fst,
      pullback.lift_snd]
  · rw [Category.assoc, prV, pullback.lift_snd, graphSec, pullback.lift_snd, etPull_hom_w i f]

instance (U V : X.Etale) : Etale (prU i U V) := by
  have : Etale (prU i U V ≫ pullback.snd U.hom i) := by
    rw [prU, pullback.lift_snd]; infer_instance
  exact Etale.of_comp (f := prU i U V) (g := pullback.snd U.hom i)

instance : IsOpenImmersion (graphSec i f) :=
  isOpenImmersion_of_section _ (prU i U V) (graphSec_prU i f)

variable [IsClosedImmersion i]

theorem exists_opens_graph : ∃ O : (pullback U.hom V.hom).Opens,
    pullback.fst (prodHom U V) i ⁻¹' SetLike.coe O = Set.range (graphSec i f) := by
  obtain ⟨t, ht, he⟩ := (pullback.fst (prodHom U V) i).isClosedEmbedding.isInducing.isOpen_iff.1
    (graphSec i f).isOpenEmbedding.isOpen_range
  exact ⟨⟨t, ht⟩, he⟩

/-- The open `O ⊆ U ×_X V` cutting out the graph of `f`. -/
def graphOpens : (pullback U.hom V.hom).Opens := (exists_opens_graph i f).choose

theorem graphOpens_spec :
    pullback.fst (prodHom U V) i ⁻¹' SetLike.coe (graphOpens i f) =
      Set.range (graphSec i f) :=
  (exists_opens_graph i f).choose_spec

/-- `O` as an etale `X`-scheme. -/
abbrev graphEt : X.Etale :=
  MorphismProperty.Over.mk ⊤ ((graphOpens i f).ι ≫ prodHom U V) inferInstance

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_LiftSch =====
section

/-!
# S4-EtSheaves, part 18: base change along a closed immersion is cover dense

Let `i : Z ⟶ X` be a closed immersion. Every etale `Z`-scheme `W` is covered by images of
base changes `V ×_X Z` of etale `X`-schemes `V`. Around a point `w` of `W`: choose an affine
chart `Spec A ⟶ X`, so `Z ∩ Spec A = Spec (A ⧸ I)`; an affine chart `Spec B` of `W` over it; a
standard etale localisation `B_g` at `w` (`Algebra.IsEtaleAt.exists_isStandardEtale`); lift it to
a standard etale `A`-algebra `P` with `B_g ≃ (A ⧸ I) ⊗[A] P` (`exists_lift_standardEtale`) and
take `V = Spec P`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

section Local

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  {A : Type u} [CommRing A] (e : Spec (.of A) ⟶ X) [IsOpenImmersion e]
  (I : Ideal A) (eR : pullback e i ≅ Spec (.of (A ⧸ I)))
  (hfst : pullback.fst e i =
    eR.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))))
  (P : StandardEtalePair A)

instance : Etale (hP e P) := by
  dsimp only [hP]; infer_instance

/-- `Spec P` as an etale `X`-scheme. -/
abbrev liftEt : X.Etale := MorphismProperty.Over.mk ⊤ (hP e P) inferInstance

/-- `V_Z ⟶ Spec (A ⧸ I) ×_{Spec A} Spec P`. -/
def toPB : pullback (hP e P) i ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))))
    (Spec.map (CommRingCat.ofHom (algebraMap A P.Ring))) :=
  pullback.lift (toZ0 i e P ≫ eR.hom) (pullback.fst _ i) (by
    rw [Category.assoc, ← hfst, toZ0, pullback.lift_fst])

omit [IsClosedImmersion i] [IsOpenImmersion e] in
@[reassoc]
theorem toPB_fst : toPB i e I eR hfst P ≫ pullback.fst _ _ = toZ0 i e P ≫ eR.hom :=
  pullback.lift_fst _ _ _

omit [IsClosedImmersion i] [IsOpenImmersion e] in
theorem toPB_snd : toPB i e I eR hfst P ≫ pullback.snd _ _ = pullback.fst _ i :=
  pullback.lift_snd _ _ _

theorem toPB_surjective : Function.Surjective (toPB i e I eR hfst P) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  intro y
  have h1 := apply_eq_of_eq (eR_inv_snd_i i e I eR hfst) (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))))
    (Spec.map (CommRingCat.ofHom (algebraMap A P.Ring))) y)
  have h2 := apply_eq_of_eq (pullback.condition (f := Spec.map (CommRingCat.ofHom
    (algebraMap A (A ⧸ I)))) (g := Spec.map (CommRingCat.ofHom (algebraMap A P.Ring)))) y
  simp only [Scheme.Hom.comp_apply] at h1 h2
  have hy : (hP e P) (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))) (Spec.map (CommRingCat.ofHom (algebraMap A P.Ring))) y) =
      i (pullback.snd e i (eR.inv (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))) (Spec.map (CommRingCat.ofHom (algebraMap A P.Ring))) y))) := by
    rw [h1, h2, Scheme.Hom.comp_apply]
  obtain ⟨v, hv, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := hP e P) (g := i) _ _ hy
  refine ⟨v, (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))))
    (Spec.map (CommRingCat.ofHom (algebraMap A P.Ring)))).isClosedEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, toPB_snd]
  exact hv

variable {B : Type u} [CommRing B] [Algebra (A ⧸ I) B] (W : Z.Etale)
  (b0 : Spec (.of B) ⟶ W.left)
  (hb : b0 ≫ W.hom = Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) B)) ≫ eR.inv ≫
    pullback.snd e i)
  (g : B) (E : Localization.Away g ≃ₐ[A ⧸ I] (A ⧸ I) ⊗[A] P.Ring)

/-- The map `V_Z ⟶ W`. -/
def liftMap : pullback (hP e P) i ⟶ W.left :=
  toPB i e I eR hfst P ≫ (pullbackSpecIso A (A ⧸ I) P.Ring).hom ≫
    Spec.map (CommRingCat.ofHom E.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away g))) ≫ b0

@[reassoc]
theorem spec_comp :
    Spec.map (CommRingCat.ofHom E.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away g))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) B)) =
      Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) ((A ⧸ I) ⊗[A] P.Ring))) := by
  rw [← ring_comp I P g E, Spec.map_comp, Spec.map_comp, Category.assoc]

end Local

section Global

end Global

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_P1 =====
section

/-!
# S4-EtCompact, part 11: the projective line `P^1_K = Proj K[X₀, X₁]` (O6, explicit compactifications)

`P1 K := Proj (homogeneousSubmodule (Fin 2) K)` with the standard grading of `MvPolynomial (Fin 2) K`.
The degree-0 part is `K` (`bij0`), the structure map `P1 K ⟶ Spec K` is proper (`P1.toSpecK`), and the
standard chart `D₊(X₀) = Spec (K[X₀, X₁]_(X₀)) ⟶ P1 K` is an open immersion (`P1.chart0`).
-/

set_option autoImplicit false

open AlgebraicGeometry MvPolynomial CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

universe u

variable (K : Type u) [Field K]

instance P1.finiteType0 :
    Algebra.FiniteType (homogeneousSubmodule (Fin 2) K 0) (MvPolynomial (Fin 2) K) :=
  Algebra.FiniteType.of_restrictScalars_finiteType K _ _

instance P1.isProper_toSpecZero : IsProper (Proj.toSpecZero (homogeneousSubmodule (Fin 2) K)) :=
  inferInstance

/-- `K ≃+* (K[X₀, X₁])₀`. -/
def P1.equiv0 : K ≃+* homogeneousSubmodule (Fin 2) K 0 :=
  RingEquiv.ofBijective (algebraMap K (homogeneousSubmodule (Fin 2) K 0)) (P1.bij0 K)

instance P1.isIso_ofHom0 :
    IsIso (CommRingCat.ofHom (algebraMap K (homogeneousSubmodule (Fin 2) K 0))) :=
  (RingEquiv.toCommRingCatIso (P1.equiv0 K)).isIso_hom

/-- The structure map `P^1_K ⟶ Spec K`. -/
def P1.toSpecK : P1 K ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero (homogeneousSubmodule (Fin 2) K) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (homogeneousSubmodule (Fin 2) K 0)))

/-- The standard affine chart `D₊(X₀) ⟶ P^1_K`, an open immersion. -/
def P1.chart0 :
    Spec (CommRingCat.of (HomogeneousLocalization.Away (homogeneousSubmodule (Fin 2) K)
      (X 0 : MvPolynomial (Fin 2) K))) ⟶ P1 K :=
  Proj.awayι (homogeneousSubmodule (Fin 2) K) (X 0) (P1.X_mem K 0) one_pos

instance P1.isOpenImmersion_chart0 : IsOpenImmersion (P1.chart0 K) := by
  unfold P1.chart0
  infer_instance

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_A1 =====
section

/-!
# S4-EtCompact, part 12: the affine line inside `P^1` (O6, explicit compactifications)

Mathlib has no dehomogenization, so we build `K[X₀, X₁]_(X₀) ≃+* K[t]` by hand: `dehom` (`X₀ ↦ 1`,
`X₁ ↦ t`) is injective on each homogeneous component (`eq_zero_of_dehom`), so the induced map
`awayDehom : Away 𝒜 X₀ →+* K[t]` is bijective (`awayEquivPoly`). Hence `chartA1 : A^1_K ⟶ P^1_K` is an open
immersion over `K` (`chartA1_toSpecK`), and `A1.cpt K : Cpt (A1.toSpecK K)` is the compactification
`A^1 ⊆ P^1 → Spec K` (closure `Z = P^1`).
-/

set_option autoImplicit false

open AlgebraicGeometry MvPolynomial CategoryTheory HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

universe u

variable {K : Type u} [Field K]

theorem awayDehom_mk (n : ℕ) (a : MvPolynomial (Fin 2) K)
    (ha : a ∈ homogeneousSubmodule (Fin 2) K (n • 1)) :
    awayDehom (Away.mk (homogeneousSubmodule (Fin 2) K) (P1.X_mem K 0) n a ha) = dehom a := by
  rw [awayDehom, RingHom.comp_apply]
  change Localization.awayLift _ _ _
    (Away.mk (homogeneousSubmodule (Fin 2) K) (P1.X_mem K 0) n a ha).val = _
  rw [Away.val_mk, Localization.awayLift_mk _ (X 0) a 1 (by rw [AlgHom.coe_toRingHom, dehom_X0, one_mul]) n]
  simp

variable (K) in
/-- **The chart `A^1_K ⟶ P^1_K`** (`t ↦ [1 : t]`). -/
def chartA1 : A1 K ⟶ P1 K :=
  Spec.map (CommRingCat.ofHom (awayDehom (K := K))) ≫ P1.chart0 K

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1Pts =====
section

/-!
# S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)

* `P1.genPt K`: the generic point `(0)`; `closure {genPt} = univ`, so `P^1_K` is irreducible (hence connected).
* `P1.infPt K`: the point `∞ = (X₀)`; every point whose ideal contains `X₀` is `∞` (`P1.eq_infPt_of_X0_mem`).
* The image of the chart `chartA1 : A^1_K ⟶ P^1_K` is `D₊(X₀)`, its complement is `{∞}`, so `{∞}` is closed and
  `Spec κ(∞) ⟶ P^1_K` is a closed immersion; for algebraically closed `K`, `κ(∞) ≅ K` is algebraically closed.
-/

set_option autoImplicit false

open AlgebraicGeometry MvPolynomial CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

universe u

variable (K : Type u) [Field K]

theorem P1.X_mem_irrelevant (i : Fin 2) :
    (X i : MvPolynomial (Fin 2) K) ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin 2) K) :=
  HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (P1.X_mem K i)

/-! ### The generic point -/

/-- The generic point `(0)` of `P^1_K`. -/
def P1.genPt : P1 K :=
  (⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot, fun h => by
      have h0 := h (P1.X_mem_irrelevant K 0)
      rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h0
      exact P1.X_ne_zero K 0 h0⟩ : ProjectiveSpectrum (homogeneousSubmodule (Fin 2) K))

theorem P1.genPt_ideal : (P1.genPt K).asHomogeneousIdeal = ⊥ := rfl

theorem P1.closure_genPt : closure ({P1.genPt K} : Set (P1 K)) = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  have h := (ProjectiveSpectrum.le_iff_mem_closure (𝒜 := homogeneousSubmodule (Fin 2) K)
    (P1.genPt K) y).mp ((ProjectiveSpectrum.as_ideal_le_as_ideal _ _ _).mp bot_le)
  exact h

theorem P1.isGenericPoint_genPt : IsGenericPoint (P1.genPt K) (Set.univ : Set (P1 K)) :=
  P1.closure_genPt K

/-- **`P^1_K` is irreducible** (so also connected). -/
instance P1.irreducibleSpace : IrreducibleSpace (P1 K) := by
  rw [irreducibleSpace_def, Set.top_eq_univ, ← P1.closure_genPt K]
  exact isIrreducible_singleton.closure

/-! ### The point at infinity -/

/-- The homogeneous prime `(X₀)`. -/
def P1.infIdeal : HomogeneousIdeal (homogeneousSubmodule (Fin 2) K) :=
  ⟨Ideal.span {X 0}, Ideal.homogeneous_span _ _ (by
    rintro _ rfl
    exact ⟨1, P1.X_mem K 0⟩)⟩

theorem P1.infIdeal_toIdeal : (P1.infIdeal K).toIdeal = Ideal.span {X 0} := rfl

/-- The point `∞ = (X₀)` of `P^1_K`. -/
def P1.infPt : P1 K :=
  (⟨P1.infIdeal K, by
      rw [P1.infIdeal_toIdeal, Ideal.span_singleton_prime (P1.X_ne_zero K 0)]
      exact MvPolynomial.X_prime, fun h => by
      have h1 := h (P1.X_mem_irrelevant K 1)
      rw [← HomogeneousIdeal.mem_iff, P1.infIdeal_toIdeal, Ideal.mem_span_singleton,
        MvPolynomial.X_dvd_X] at h1
      exact absurd h1 (by decide)⟩ : ProjectiveSpectrum (homogeneousSubmodule (Fin 2) K))

theorem P1.infPt_ideal : (P1.infPt K).asHomogeneousIdeal = P1.infIdeal K := rfl

theorem P1.X0_mem_infPt : (X 0 : MvPolynomial (Fin 2) K) ∈ (P1.infPt K).asHomogeneousIdeal := by
  rw [← HomogeneousIdeal.mem_iff, P1.infPt_ideal, P1.infIdeal_toIdeal]
  exact Ideal.subset_span rfl

theorem P1.X1_not_mem (x : P1 K) (h0 : (X 0 : MvPolynomial (Fin 2) K) ∈ x.asHomogeneousIdeal) :
    (X 1 : MvPolynomial (Fin 2) K) ∉ x.asHomogeneousIdeal := by
  intro h1
  apply x.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi a ha
  have ha' : a.IsHomogeneous i := (mem_homogeneousSubmodule i a).mp ha
  have hsp : Ideal.span (X '' (Set.univ : Set (Fin 2)) : Set (MvPolynomial (Fin 2) K)) ≤
      x.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨j, -, rfl⟩
    fin_cases j
    · exact h0
    · exact h1
  exact hsp (P1.mem_span_X_of_pos K hi ha')

theorem P1.le_span_X0 (x : P1 K) (h0 : (X 0 : MvPolynomial (Fin 2) K) ∈ x.asHomogeneousIdeal) :
    x.asHomogeneousIdeal.toIdeal ≤ Ideal.span {X 0} := by
  have hX1 := P1.X1_not_mem K x h0
  have hspan : Ideal.span ({X 0} : Set (MvPolynomial (Fin 2) K)) ≤ x.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact h0
  have hH : (Ideal.span ({X 0} : Set (MvPolynomial (Fin 2) K))).IsHomogeneous
      (homogeneousSubmodule (Fin 2) K) := (P1.infIdeal K).isHomogeneous
  intro r hr
  rw [Ideal.IsHomogeneous.mem_iff (homogeneousSubmodule (Fin 2) K) hH]
  intro i
  set c : MvPolynomial (Fin 2) K := (DirectSum.decompose (homogeneousSubmodule (Fin 2) K) r i :
    MvPolynomial (Fin 2) K) with hc
  have hci : c ∈ x.asHomogeneousIdeal.toIdeal := x.asHomogeneousIdeal.isHomogeneous i hr
  have hch : c.IsHomogeneous i :=
    (mem_homogeneousSubmodule i c).mp (DirectSum.decompose (homogeneousSubmodule (Fin 2) K) r i).2
  have hsub := P1.sub_monomial_mem_span_X0 K hch
  have hmon : monomial (Finsupp.single 1 i) (coeff (Finsupp.single 1 i) c) ∈
      x.asHomogeneousIdeal.toIdeal := by
    have := Ideal.sub_mem _ hci (hspan hsub)
    rwa [sub_sub_cancel] at this
  have hcoef : coeff (Finsupp.single 1 i) c = 0 := by
    by_contra hne
    rw [← C_mul_X_pow_eq_monomial] at hmon
    have hu : IsUnit (C (coeff (Finsupp.single 1 i) c) : MvPolynomial (Fin 2) K) :=
      (isUnit_iff_ne_zero.mpr hne).map C
    rw [Ideal.unit_mul_mem_iff_mem _ hu] at hmon
    exact hX1 (x.isPrime.mem_of_pow_mem i hmon)
  rw [hcoef, monomial_zero, sub_zero] at hsub
  exact hsub

/-! ### The chart `A^1_K ⊆ P^1_K` and its complement `{∞}` -/

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1Exc =====
section

/-!
# S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)

General facts:
* `Hmap_zero_injective`: `H^0(X, -)` sends monomorphisms to injections; so `extO` is injective in degree 0.
* `cutUnivIso : cut univ F ≅ F`; `cutRangeIso i F : cut (range i) F ≅ i_* i^* F` for a closed immersion `i`
  (from the EtSheaves cut sequence), hence `hcRangeEquiv : H^n_c(range i, F) ≃+ H^n(Z, i^* F)`.
* The point scheme `Spec κ(y)` of a point `y`: `Spec κ(y) ⟶ Spec κ(y)`'s residue map is an isomorphism and
  `κ(pt) ≅ κ(y)`; for `κ(y)` algebraically closed, `H^(n+1)(Spec κ(y), -) = 0` (`H_ptOf_eq_zero`), so
  `H^(n+1)_c({y}, F) = 0` for every closed point `y` with algebraically closed residue field (`hc_closedPt_eq_zero`).

On `P^1_K` (`K` algebraically closed), with `S = univ` and `O = A^1 = D₊(X₀)` (`S \ O = {∞}`), the excision sequence
gives: `extO : H^m_c(A^1 ⊆ P^1, F) → H^m(P^1, cut univ F)` is bijective for `m ≥ 2`, surjective for `m = 1` and
injective for `m = 0` (`P1.extO_bijective`, `P1.extO_one_surjective`, `extO_zero_injective`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section General

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

theorem mem_cutOpen_of_isClosed {S : Set X} (hS : IsClosed S) (x : X) : x ∈ cutOpen S := by
  show x ∈ interior (coborder S)
  rw [coborder_eq_univ_iff.mpr hS, interior_univ]
  exact Set.mem_univ x

section Closed

end Closed

end General

section Point

end Point

section P1

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Spread =====
section

/-!
# S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse

* `constantSheaf_additive'`, `IsLisse.biprod'`: lisse ⊞ lisse is lisse;
* `exists_local_lift`: near every point, `1 ∈ Λ_X` lifts along an epimorphism `g : P ⟶ Λ_X`;
* `exists_section`: such a local lift gives a section `Λ_V → P|_V` of `g|_V`;
* **`isLisse_of_ext`**: in a short exact `0 → G → P → Λ_X → 0` with `G` lisse, `P` is lisse
  (locally `P|_V ≅ G|_V ⊞ Λ_V ≅ (M ⊞ Λ)_V`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

/-- Constant sheaves are additive. -/
instance constantSheaf_additive' : (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).Additive :=
  Functor.additive_of_preservesBinaryBiproducts _

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_A1Hc =====
section

/-!
# S4-EtCompact, part 29: `H^*_c(A^1, Λ)` inside `P^1` (O8a, file 3)

* `lshResIso j G : j_! j^* G ≅ openCut (range j) G` for any open immersion `j` (stalkwise, via `Abelian.monoLift`).
* `cutOpenIso O F : cut (univ ∩ O) F ≅ openCut O F`.
* `A1.hcEquiv : H^n_c(A^1, Λ) ≃+ H^n_c(univ ∩ A^1 ⊆ P^1, Λ_{P^1})` (the compactification `A1.cpt`).
* The comparison `A1.toP1 n : H^n_c(A^1, Λ) →+ H^n(P^1, Λ)` (extension by zero) is injective for `n = 0`, surjective
  for `n = 1` and bijective for `n ≥ 2` (`K` algebraically closed); `A1.hcEquivP1 : H^(n+2)_c(A^1, Λ) ≃+ H^(n+2)(P^1, Λ)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section OpenIm

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

theorem center_mem_opensRange {x : X} (hx : x ∈ Set.range j) : (geomPtAt x).center ∈ j.opensRange := by
  rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange]
  exact mem_center_geomPtAt hx

theorem center_not_mem_opensRange {x : X} (hx : x ∉ Set.range j) : (geomPtAt x).center ∉ j.opensRange := by
  rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange]
  exact not_mem_center_geomPtAt hx

end OpenIm

section OpenCut

end OpenCut

section A1

end A1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1Cover =====
section

/-!
# S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)

* `dehom' = dehom ∘ swap` (`X₁ ↦ 1`, `X₀ ↦ t`), `awayDehom' : K[X₀, X₁]_(X₁) ≃ K[t]`, the chart
  `chartA1' : A^1_K ⟶ P^1_K` (`t ↦ [t : 1]`) with range `D₊(X₁)`.
* `P1.cover`: the two charts cover `P^1`; their overlap is nonempty and connected (`P^1` irreducible).
* **`P1.subsingleton_h1`**: `H^1(A^1, Λ) = 0 ⇒ H^1(P^1, Λ) = 0` (`subsingleton_h1_of_cover`).
-/

set_option autoImplicit false

open AlgebraicGeometry MvPolynomial CategoryTheory HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section Chart1

variable {K : Type u} [Field K]

/-- Dehomogenization `X₁ ↦ 1`, `X₀ ↦ t`. -/
abbrev dehom' : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := dehom.comp swapP

theorem dehom'_X0 : dehom' (X 0 : MvPolynomial (Fin 2) K) = Polynomial.X := by
  simp [dehom']

theorem dehom'_X1 : dehom' (X 1 : MvPolynomial (Fin 2) K) = 1 := by
  simp [dehom']

theorem isUnit_dehom'_X1 :
    IsUnit (((dehom' : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K) : MvPolynomial (Fin 2) K →+* Polynomial K)
      (X 1)) := by
  rw [AlgHom.coe_toRingHom, dehom'_X1]
  exact isUnit_one

end Chart1

section Cover

end Cover

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_ExtInj =====
section

/-!
# S4-EtCompact, E1a (O7b): extending sections of point-supported sheaves along injective étale arrows

Hypotheses as in `Cech.exists_delta`: `Y` locally noetherian, the stalks of `F` vanish at non-closed points (`hF`),
`Gal y` is trivial at closed points (`hG`).

* **`ext_of_inj`**: for `h : W ⟶ T` with `h.left` injective and `W` affine, every section of `F` over `W` is the
  restriction of a section over `T`;
* `opnLE`, `opnLE_comp`: inclusions of open étale sub-objects; **`exists_factor`**: arrows into `opn T U` and `opn T V`
  agreeing over `T` factor through `opn T (U ⊓ V)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

/-- **Extension along an injective étale arrow** for sheaves supported on closed points. -/
theorem ext_of_inj [IsLocallyNoetherian Y] (hF : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → IsZero (Mx F y))
    (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y))
    {W T : Y.Etale} (h : W ⟶ T) (hinj : Function.Injective h.left) [IsAffine W.left]
    (z : F.obj.obj (op W)) : ∃ t : F.obj.obj (op T), (F.obj.map h.op).hom t = z := by
  have hfin := finite_supp F hF z
  have : Fintype (supp F z) := hfin.fintype
  choose p hp1 hp2 using fun w : supp F z =>
    (show ∃ q : Σ y : Y, (geomPtAt y).point.fiber.obj W, fpt q.1 q.2 = w.1 ∧
        ((geomPtAt q.1).point.toPresheafFiber W q.2 F.obj).hom z ≠ 0 from
      by obtain ⟨y, a, ha, hne⟩ := w.2; exact ⟨⟨y, a⟩, ha, hne⟩)
  have hcl : ∀ w : supp F z, IsClosed ({(p w).1} : Set Y) := fun w => by
    have := isClosed_of_mem_supp F hF z w.2
    rwa [← hp1 w, fib_over] at this
  choose s hs1 hs2 using fun w : supp F z =>
    exists_delta F hF hG (p w).1 (hcl w) ((geomPtAt (p w).1).point.fiber.map h (p w).2)
      (((geomPtAt (p w).1).point.toPresheafFiber W (p w).2 F.obj).hom z)
  refine ⟨∑ w, s w, eq_of_germs F _ _ fun x c => ?_⟩
  rw [germ_map, map_sum]
  by_cases hc : fpt x c ∈ supp F z
  · let w0 : supp F z := ⟨fpt x c, hc⟩
    rw [Finset.sum_eq_single w0]
    · exact germ_restrict_eq F h hF hG z x c hc (p w0).1 (p w0).2 (s w0) (hs1 w0) (hp1 w0)
    · intro w _ hw
      refine hs2 w x _ fun he => hw (Subtype.ext ?_)
      rw [fib_left_map, fib_left_map] at he
      exact ((hp1 w).symm.trans (hinj he).symm)
    · exact fun h' => absurd (Finset.mem_univ w0) h'
  · rw [germ_eq_zero_of_not_mem_supp F z x c hc]
    refine Finset.sum_eq_zero fun w _ => hs2 w x _ fun he => hc ?_
    rw [fib_left_map, fib_left_map] at he
    rw [hinj he, hp1 w]
    exact w.2

section Opn

variable {X : Scheme.{u}}

theorem opnLE_injective (T : X.Etale) {U' U : T.left.Opens} (hle : U' ≤ U) :
    Function.Injective (opnLE T hle).left :=
  (T.left.homOfLE hle).isOpenEmbedding.injective

/-- **Factorisation through the intersection.** -/
theorem exists_factor (T : X.Etale) (U V : T.left.Opens) {Z : X.Etale} (u : Z ⟶ opn T U) (v : Z ⟶ opn T V)
    (huv : u ≫ opnι T U = v ≫ opnι T V) :
    ∃ w : Z ⟶ opn T (U ⊓ V), w ≫ opnLE T inf_le_left = u ∧ w ≫ opnLE T inf_le_right = v := by
  have hl : u.left ≫ U.ι = v.left ≫ V.ι := congrArg (fun f => f.left) huv
  have hr : Set.range (u.left ≫ U.ι) ⊆ Set.range (U ⊓ V).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine ⟨?_, ?_⟩
    · have hm : U.ι (u.left z) ∈ Set.range U.ι := ⟨_, rfl⟩
      rw [Scheme.Opens.range_ι] at hm
      exact hm
    · rw [hl]
      have hm : V.ι (v.left z) ∈ Set.range V.ι := ⟨_, rfl⟩
      rw [Scheme.Opens.range_ι] at hm
      exact hm
  let l : Z.left ⟶ (U ⊓ V).toScheme := IsOpenImmersion.lift (U ⊓ V).ι (u.left ≫ U.ι) hr
  have hlf : l ≫ (U ⊓ V).ι = u.left ≫ U.ι := IsOpenImmersion.lift_fac _ _ _
  let w : Z ⟶ opn T (U ⊓ V) := MorphismProperty.Over.homMk l (by
    change l ≫ (U ⊓ V).ι ≫ T.hom = Z.hom
    rw [← Category.assoc, hlf]
    exact (Category.assoc u.left U.ι T.hom).trans (MorphismProperty.Over.w u))
  refine ⟨w, MorphismProperty.Over.Hom.ext ((cancel_mono U.ι).1 ?_),
    MorphismProperty.Over.Hom.ext ((cancel_mono V.ι).1 ?_)⟩
  · change (l ≫ T.left.homOfLE (inf_le_left : U ⊓ V ≤ U)) ≫ U.ι = u.left ≫ U.ι
    rw [Category.assoc, Scheme.homOfLE_ι, hlf]
  · change (l ≫ T.left.homOfLE (inf_le_right : U ⊓ V ≤ V)) ≫ V.ι = v.left ≫ V.ι
    rw [Category.assoc, Scheme.homOfLE_ι, hlf, hl]

end Opn

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_P1Cl =====
section

/-!
# S4-EtCompact, E0 (O7b): closed points of `P¹`

* `isGenericPoint_bot`, **`map_genPt`**: an open immersion `Spec A ⟶ P¹` (`A` a domain) sends the generic point of
  `Spec A` to the generic point of `P¹`;
* **`P1.isClosed_of_ne_genPt`**: every point of `P¹` other than the generic point is closed;
* **`P1.gal_closed`**: closed points of `P¹` (over `k = k̄`) have trivial Galois groups.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k]

/-- An open immersion `Spec A ⟶ P¹` sends the generic point to the generic point. -/
theorem map_genPt (A : Type) [CommRing A] [IsDomain A] (f : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion f] :
    f (GenBr.genPt A) = P1.genPt k := by
  have h := (isGenericPoint_bot A).image f.continuous
  rw [Set.image_univ, ((f.isOpenEmbedding.isOpen_range).dense ⟨_, GenBr.genPt A, rfl⟩).closure_eq] at h
  exact h.eq (P1.isGenericPoint_genPt k)

/-- A non-generic point in the range of a chart has an open complement inside the chart. -/
theorem exists_open_of_chart (A : Type) [CommRing A] [IsDomain A] [Ring.KrullDimLE 1 A]
    (f : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion f] (y : P1 k) (hy : y ≠ P1.genPt k) (z : P1 k)
    (hz : z ∈ Set.range f) (hzy : z ≠ y) : ∃ O : Set (P1 k), IsOpen O ∧ z ∈ O ∧ y ∉ O := by
  by_cases hyf : y ∈ Set.range f
  · obtain ⟨t, rfl⟩ := hyf
    have ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))) := by
      by_contra h
      exact hy ((congrArg f (R1Gen.eq_genPt t h)).trans (map_genPt k A f))
    obtain ⟨s, rfl⟩ := hz
    refine ⟨f '' ({t}ᶜ), f.isOpenEmbedding.isOpenMap _ ht.isOpen_compl, ⟨s, fun h => hzy (by rw [h]), rfl⟩, ?_⟩
    rintro ⟨s', hs', he⟩
    exact hs' (f.isOpenEmbedding.injective he)
  · exact ⟨Set.range f, f.isOpenEmbedding.isOpen_range, hz, hyf⟩

/-- A closed point of `P¹` in the range of a chart from `A¹` has an algebraically closed residue field. -/
theorem isAlgClosed_of_chart [IsAlgClosed k] (f : A1 k ⟶ P1 k) [IsOpenImmersion f] (t : A1 k)
    (ht : f t ≠ P1.genPt k) : IsAlgClosed ((P1 k).residueField (f t)) := by
  have htc : IsClosed ({t} : Set (A1 k)) := by
    by_contra h
    exact ht ((congrArg f (R1Gen.eq_genPt t h)).trans (map_genPt k k[X] f))
  have := isAlgClosed_residue k k[X] t htc
  exact IsAlgClosed.of_ringEquiv _ _ (asIso (f.residueFieldMap t)).symm.commRingCatIsoToRingEquiv

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_StkTr =====
section

/-!
# S4-EtCompact, E2 (O7b): stalks along an open immersion

For an open immersion `j : U ⟶ X` and a point `t : U`:
* `mapPtIso j t`: the geometric points `geomPtAt t ≫ j` and `geomPtAt (j t)` are isomorphic;
* **`resStkIso`**: `(j^* F)_t ≅ F_(j t)`; **`lshStkIso`**: `(j_! G)_(j t) ≅ G_t` (naturally);
* `isZero_res`, `isZero_lsh_kernel`, `isZero_lsh_cokernel`: vanishing transfers along these isomorphisms;
* `isZero_cokernel_counit`: the cokernel of `j_! j^* F ⟶ F` vanishes at `j t`;
* **`pushStkIso`**: `((g ≫ j)_* M)_(j t) ≅ (g_* M)_t`, naturally in `M`; `epi_map_of_iso`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.StkTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- The geometric points `geomPtAt t ≫ j` and `geomPtAt (j t)` are isomorphic. -/
def mapPtIso (t : U) : ((geomPtAt t).map j).point ≅ (geomPtAt (j t)).point :=
  GPtIso.ptIso (GPtIso.overIsoGeomPtAt (j t) ((geomPtAt t).map j) _ (pt_map j t) (sep_map j t))

end RamanujanPetersson.EtCompact.StkTr

end

end

-- ===== S4.Def_RP_EtCompact_GalTr =====
section

/-!
# S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points

* `resFib_stalkAut`: the germ isomorphism `resFib g t : (res g F)_t ≅ F_(t ≫ g)` intertwines the action of an
  automorphism `τ` of `Spec Ω` over `U` on both sides;
* `autHom_ptIso`: across an isomorphism `e` of geometric points, `τ` on the target corresponds to
  `e.hom.left ≫ τ ≫ e.inv.left` on the source (`ptIso e`), and `stalkAut_ptIso` on stalks;
* for an open immersion `g` and `y : U`: `sepO g y : Ω_(g y) ≃ Ω_y` (behind `StkTr.mapPtIso`), the Galois transport
  `galTr g y : Gal (g y) → Gal y` (`galTrHom`, `galTr_left`), `resTrIso g y Λ F : (g^* F)_y ≅ F_(g y)` and
  **`stalkAut_resTr`**: `resTrIso` carries `galRep (g^* F) y (galTr σ)` to `galRep F (g y) σ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GalTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Res

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g] (t : GeomPt U)

theorem liftX_autHom {τ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of t.Ω)} (hτ : τ ≫ t.pt = t.pt)
    {W : U.Etale} (b : t.point.fiber.obj W) :
    liftX g t ((t.autHom τ hτ).hom.app W b) =
      ((t.map g).autHom τ (map_aut g t hτ)).hom.app ((etComp g).obj W) (liftX g t b) :=
  Over.OverMorphism.ext rfl

variable (Λ : Type u) [CommRing Λ]

/-- **`resFib` is equivariant** for automorphisms `τ` of `Spec Ω` over `U`. -/
theorem resFib_stalkAut {τ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of t.Ω)} (hτ : τ ≫ t.pt = t.pt)
    (F : EtSh Λ X) :
    (t.stalkAut Λ τ hτ).app ((res g Λ).obj F) ≫ resFib g t Λ F =
      resFib g t Λ F ≫ ((t.map g).stalkAut Λ τ (map_aut g t hτ)).app F := by
  refine GrothendieckTopology.Point.presheafFiber_hom_ext _ (fun W b => ?_)
  erw [← Category.assoc, germ_stalkAut, germ_resFib, germ_resFib_assoc, germ_stalkAut, liftX_autHom]

end Res

section Pt

end Pt

section Open

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

/-- The isomorphism of geometric points behind `StkTr.mapPtIso g y`. -/
abbrev eO : CategoryTheory.Over.mk ((geomPtAt y).map g).pt ≅ CategoryTheory.Over.mk (geomPtAt (g y)).pt :=
  GPtIso.overIsoGeomPtAt (g y) ((geomPtAt y).map g) _ (StkTr.pt_map g y) (StkTr.sep_map g y)

end Open

end RamanujanPetersson.EtCompact.GalTr

end

end

-- ===== S4.Def_RP_EtCompact_ResPt =====
section

/-!
# S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`

`X = Spec R`, `t : X`, `Ω_t = κ(t)^sep` (the field of `geomPtAt t`).
* `chi t : R ⟶ Ω_t`, the ring map of `geomPtAt t`; `chi_eq`: it is `R → κ(t) → Ω_t`.
* For `A` of finite type over `k = k̄` and `t` closed: `base_bijective` (`k → κ(t)` is bijective),
  `isAlgClosed_residue`, **`isAlgClosed_Om`** (`Ω_t` is algebraically closed) and **`chi_surjective`**.
* Fibre points of `geomPtAt t` over an etale `V` with `e : V ⟶ Spec B`: `psi t e a : B ⟶ Ω_t`,
  `psi_comp` (on the structure map it is `chi t`), `psiAlg` (an `R`-algebra map for the structure `chi t`),
  `fiber_ext_psi` (`e` mono: fibre points are determined by `psi`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.ResPt

open RamanujanPetersson.EtSheaves

section Gen

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

/-- `chi t = R → κ(t) → Ω_t`. -/
theorem chi_eq : chi t = rho t ≫ CommRingCat.ofHom (algebraMap
    ((Spec (CommRingCat.of R)).residueField t) (Om t)) := by
  have h1 : Spec.map (rho t) = (Spec (CommRingCat.of R)).fromSpecResidueField t := Spec.map_preimage _
  apply Spec.map_injective
  refine (Spec.map_preimage _).trans ?_
  refine Eq.trans ?_ (Spec.map_comp _ _).symm
  first
    | exact (pt_eq t).trans (congrArg (fun f => Spec.map (CommRingCat.ofHom (algebraMap
        ((Spec (CommRingCat.of R)).residueField t) (Om t))) ≫ f) h1.symm)
    | (rw [h1]; exact pt_eq t)

variable {V : (Spec (CommRingCat.of R)).Etale} {B : CommRingCat.{u}} (e : V.left ⟶ Spec B)

/-- On the structure map of `B`, `psi` is `chi t`. -/
theorem psi_comp (φB : CommRingCat.of R ⟶ B) (he : e ≫ Spec.map φB = V.hom)
    (a : (geomPtAt t).point.fiber.obj V) : φB ≫ psi t e a = chi t := by
  apply Spec.map_injective
  refine (Spec.map_comp _ _).trans ?_
  refine (congrArg (· ≫ Spec.map φB) (Spec.map_preimage _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (((geomPtAt t).liftOf a).left ≫ ·) he).trans ?_
  exact (Over.w ((geomPtAt t).liftOf a)).trans (Spec.map_preimage _).symm

end Gen

section Closed

end Closed

end RamanujanPetersson.EtCompact.ResPt

end

end

-- ===== S4.Def_RP_EtCompact_SpecLift =====
section

/-!
# S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure

`B = integralClosure A Ω` for a separably closed field `Ω` and a prime `𝔓` of `B`.
* `root_eq_of_sub_mem`: roots of `f` congruent modulo a prime of a domain, with `f'(a) ∉ 𝔓`, coincide.
* `exists_root_lift`: a root `c` of a monic `f` modulo `𝔓` with `f'(c) ∉ 𝔓` lifts to a root of `f` in `B`.
* `existsUnique_hasMap`: for a standard etale pair `P` over `A` and `w : P.Ring →ₐ[A] B ⧸ 𝔓` there is
  exactly one `x : B` with `P.HasMap (x : Ω)` and `x ≡ w X` modulo `𝔓`.
* `specLift P w : P.Ring →ₐ[A] Ω`, `specLift_unique`, and `specLift_fixed`: an automorphism of `Ω`
  acting trivially on `B ⧸ 𝔓` (inertia at `𝔓`) fixes `specLift P w`.
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]

theorem galB_coe (σ : Ω ≃ₐ[A] Ω) (b : integralClosure A Ω) : ((galB σ b : integralClosure A Ω) : Ω) = σ b :=
  rfl

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_ResFld =====
section

/-!
# S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure

`B = integralClosure A Ω` for a field `Ω`, `𝔓` a prime of `B`, and `κ` an algebraically closed field with
`A → κ` onto and kernel `𝔓 ∩ A` (the geometric point of a closed point with algebraically closed residue field).
* `algebraMap_quot_surjective`: `A → B ⧸ 𝔓` is onto; `quotEquiv : κ ≃ₐ[A] B ⧸ 𝔓`.
* `galB_sub_mem`: an automorphism preserving `𝔓` acts trivially modulo `𝔓` (decomposition = inertia).
* `genLift P hκ hker w̄ : P.Ring →ₐ[A] Ω`: the lift of a `κ`-point of a standard etale algebra (C1 + C2a), with
  `genLift_fixed` (fixed by the decomposition group of `𝔓`) and `genLift_unique`.
* `exists_prime_over`: lying over for `A ⊆ Ω`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]

variable {κ : Type u} [Field κ] [Algebra A κ]

/-- HEADLINE (C2a): if `A` maps onto an algebraically closed field with kernel inside `𝔓`, then `A → B ⧸ 𝔓`
is onto. -/
theorem algebraMap_quot_surjective [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) ≤ 𝔓.comap (algebraMap A (integralClosure A Ω))) :
    Function.Surjective (algebraMap A (integralClosure A Ω ⧸ 𝔓)) := by
  haveI := RingHom.ker_isMaximal_of_surjective (algebraMap A κ) hκ
  letI : Field (A ⧸ RingHom.ker (algebraMap A κ)) := Ideal.Quotient.field _
  haveI : IsAlgClosed (A ⧸ RingHom.ker (algebraMap A κ)) :=
    IsAlgClosed.of_ringEquiv κ _ (RingHom.quotientKerEquivOfSurjective hκ).symm
  letI : Algebra (A ⧸ RingHom.ker (algebraMap A κ)) (integralClosure A Ω ⧸ 𝔓) :=
    Ideal.Quotient.algebraQuotientOfLEComap hker
  haveI : IsScalarTower A (A ⧸ RingHom.ker (algebraMap A κ)) (integralClosure A Ω ⧸ 𝔓) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral (A ⧸ RingHom.ker (algebraMap A κ)) (integralClosure A Ω ⧸ 𝔓) :=
    ⟨fun x => (quot_isIntegral 𝔓 x).tower_top⟩
  have h := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := A ⧸ RingHom.ker (algebraMap A κ)) (K := integralClosure A Ω ⧸ 𝔓)).2
  intro x
  obtain ⟨y, rfl⟩ := h x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨a, rfl⟩

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenSp =====
section

/-!
# (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points

`R` a ring, `t` a point of `Spec R` with `Om t` algebraically closed and `chi t : R → Om t` surjective (a closed
point over `k = k̄`), `Ω` a separably closed `R`-field, `𝔓` a prime of the integral closure of `R` in `Ω` over
`ker (chi t)`.

* `ResPt.psi_map`: `psi` is natural in the etale neighbourhood;
* `chartHom k`: the `R`-algebra map of a morphism `k : specE P₄ ⟶ specE P` of standard charts (`map_chartHom`);
* `gl t 𝔓 hκ hker P a'`: the generic lift `P.Ring →ₐ[R] Ω` of a fibre point `a'` of `specE R P.Ring`;
* `gl_map`: `gl` is natural along maps of standard charts; `gl_indep`: the induced `Spec Ω ⟶ W` does not depend
  on the standard chart;
* `genL W a : Spec Ω ⟶ W.left` (any chart computes it: `genL_eq`), natural in `W` (`genL_map`);
* for a geometric point `s` with `s.pt = Spec (algebraMap R s.Ω)` (`genL_w`): `spNat` the natural transformation
  `(geomPtAt t).point.fiber ⟶ s.point.fiber` and `spHom : s.point ⟶ (geomPtAt t).point`, the morphism of points
  whose `sheafFiber` is the specialization map `F_t̄ → F_s` (`spNat_left`: the lift of `a` is `genL W a`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.ResPt

open RamanujanPetersson.EtSheaves

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

/-- (C2d-iii-a) `psi` is natural in the etale neighbourhood. -/
theorem psi_map {V V' : (Spec (CommRingCat.of R)).Etale} {B B' : CommRingCat.{u}}
    (e : V.left ⟶ Spec B) (e' : V'.left ⟶ Spec B') (h : V ⟶ V') (φ : B' ⟶ B)
    (hc : e ≫ Spec.map φ = h.left ≫ e') (a : (geomPtAt t).point.fiber.obj V) :
    φ ≫ psi t e a = psi t e' ((geomPtAt t).point.fiber.map h a) := by
  apply Spec.map_injective
  refine (Spec.map_comp _ _).trans ?_
  refine (congrArg (· ≫ Spec.map φ) (Spec.map_preimage _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) hc).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (Spec.map_preimage
    (((geomPtAt t).liftOf ((geomPtAt t).point.fiber.map h a)).left ≫ e')).symm

end RamanujanPetersson.EtCompact.ResPt

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

section Chart

/-- The `R`-algebra map `P.Ring → P₄.Ring` of a morphism `k : specE P₄ ⟶ specE P` of standard charts. -/
def chartHom {P P₄ : StandardEtalePair R} (k : specE R P₄.Ring ⟶ specE R P.Ring) : P.Ring →ₐ[R] P₄.Ring :=
  { toRingHom := (Spec.preimage (k.left : Spec (CommRingCat.of P₄.Ring) ⟶ Spec (CommRingCat.of P.Ring))).hom
    commutes' := fun r => congrArg (fun f => f.hom r) (chart_comm k) }

theorem map_chartHom {P P₄ : StandardEtalePair R} (k : specE R P₄.Ring ⟶ specE R P.Ring) :
    Spec.map (CommRingCat.ofHom (chartHom k).toRingHom) = k.left :=
  Spec.map_preimage (k.left : Spec (CommRingCat.of P₄.Ring) ⟶ Spec (CommRingCat.of P.Ring))

end Chart

section Lift

end Lift

section Sp

end Sp

end RamanujanPetersson.EtCompact.GenPt

end

end

-- ===== S4.Def_RP_EtCompact_SpGerm =====
section

/-!
# S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance

Generic part (any `R`, any point `t` with `Om t` algebraically closed, `s` a geometric point over `Spec R` with
`s.pt = Spec (algebraMap R s.Ω)`, `𝔓` a prime of `integralClosure R s.Ω` over `t`):

* `gl_fixed`, `genL_fixed`: an `R`-automorphism `σ` of `Ω` with `σ 𝔓 ⊆ 𝔓` fixes the generic lifts;
* `tau_w`: `Spec σ` is an automorphism of `s` over `Spec R`;
* `autHom_spHom`: `autHom (Spec σ) ≫ spHom = spHom` for such `σ`;
* `sheafFiber_spHom_fixed`: so the specialization map of stalks `F_t̄ → F_s` lands in the `σ`-invariants.

Instance (`A` a domain of finite type over `k = k̄`, `t` closed): `genS A = x̄0 ≫ gen A`, a prime `PP A t` over `t`,
`spT : genS ⟶ t̄` and `spEta : η̄ ⟶ t̄` (through `GPtIso.ptIso`), whose `sheafFiber` is `F_t̄ → F_η̄`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

section Fix

end Fix

section SpFix

end SpFix

section Inst

open RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

theorem genS_pt : (genS A).pt = Spec.map (CommRingCat.ofHom (algebraMap A (genS A).Ω)) :=
  (Spec.map_preimage ((geomPtAt (x0 A)).pt ≫ gen A)).symm.trans (congrArg Spec.map (preimage_pt A))

theorem genS_inj : Function.Injective (algebraMap A (genS A).Ω) :=
  (algebraMap (κ0 A) (SeparableClosure (κ0 A))).injective.comp (IsFractionRing.injective A (κ0 A))

end Inst

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SpInv =====
section

/-!
# S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`

* `sepE A : Ω_η ≃+* Ω_genS`: the `IsSepClosure.equiv` underlying `etaS` (`eS_inv_left`).
* `conj A σ : Ω_genS ≃ₐ[A] Ω_genS` for `σ ∈ Gal(Ω_η/κ(η))`, `conjHom` (a group homomorphism).
* `stabPP A t`: the stabilizer of the prime `PP A t` over `t`; `II A t := (stabPP A t).comap (conjHom A)`.
* `autHom_etaS`: conjugation across `etaS`; `autHom_spEta`; **`sheafFiber_spEta_fixed`**, `galRep_spEta`:
  the image of the specialization map `F_t̄ → F_η̄` is fixed by `galRep σ` for every `σ ∈ II A t`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

section Conj

variable (A : Type) [CommRing A] [IsDomain A]

theorem etaS_eq : etaS A = (ptIso (eS A)).inv := rfl

/-- The identification `Ω_η ≃ Ω_genS` underlying `etaS` (the `IsSepClosure.equiv` of `overIsoGeomPtAt`). -/
def sepE : SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) ≃+*
    SeparableClosure (κ0 A) :=
  letI : Algebra ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) (SeparableClosure (κ0 A)) :=
    ((ptResidueIso (GenBr.genPt A)).hom ≫
      CommRingCat.ofHom (algebraMap (κ0 A) (SeparableClosure (κ0 A)))).hom.toAlgebra
  haveI : IsSepClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) (SeparableClosure (κ0 A)) :=
    ⟨inferInstance, sep_gen A⟩
  (IsSepClosure.equiv ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))
    (SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))
      (SeparableClosure (κ0 A))).toRingEquiv

end Conj

section Stab

end Stab

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_DecSep =====
section

/-!
# S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group

`G` profinite acting continuously on a discrete `A`-algebra `B`, `P` a maximal ideal of `B`, `H ≤ G` open and
containing the stabilizer of `P`. Then some `x ∈ P` is fixed by `H` with `g • x ∉ P` for every `g ∉ H`
(prime avoidance in `B^H` against the finitely many primes `(g⁻¹ • P) ∩ B^H`, `g ∉ H`; they differ from
`P ∩ B^H` by transitivity of `H` on the primes over `P ∩ B^H`).
-/

set_option autoImplicit false

open Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.DecSep

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {G : Type*} [Group G] [MulSemiringAction G B]
  [SMulCommClass G A B] [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
  [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]

include A in
/-- **The separating element.** -/
theorem exists_sep (P : Ideal B) [P.IsMaximal] (H : Subgroup G) (hH : IsOpen (H : Set G))
    (hD : ∀ g : G, g • P = P → g ∈ H) :
    ∃ x : B, x ∈ P ∧ (∀ h : H, (h : G) • x = x) ∧ ∀ g : G, g ∉ H → g • x ∉ P := by
  classical
  have : SMulCommClass H A B := ⟨fun h a b => smul_comm (h : G) a b⟩
  have : CompactSpace H := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen hH).isCompact
  have : ContinuousSMul H B := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun x => ?_
    have e : (MulAction.stabilizer H x : Set H) = Subtype.val ⁻¹' (MulAction.stabilizer G x : Set G) := rfl
    rw [e]
    exact (stabilizer_isOpen G x).preimage continuous_subtype_val
  let C := FixedPoints.subalgebra A B H
  have : Algebra.IsInvariant C B H := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have : Algebra.IsIntegral C B := Algebra.IsInvariant.isIntegral_of_profinite (G := H)
  have hPC : (P.under C).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH
  let Q : G ⧸ H → Ideal C := fun q => (q.out⁻¹ • P).under C
  have hQ : ∀ g : G, Q (g : G ⧸ H) = (g⁻¹ • P).under C := by
    intro g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    change ((g : G ⧸ H).out⁻¹ • P).under C = _
    rw [hh]
    exact under_smul_mul P H g h
  let s : Set (Ideal C) := Q '' {q | q ≠ ((1 : G) : G ⧸ H)}
  have hs : s.Finite := Set.toFinite _
  have hprime : ∀ I ∈ s, I ≠ ⊤ → I ≠ ⊤ → I.IsPrime := by
    rintro _ ⟨q, -, rfl⟩ - -
    exact Ideal.comap_isPrime _ _
  have hnot : ¬ ((P.under C : Set C) ⊆ ⋃ I ∈ s, I) := by
    rw [Ideal.subset_union_prime_finite hs ⊤ ⊤ hprime]
    rintro ⟨_, ⟨q, hq, rfl⟩, hle⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hQ g] at hle
    have heq : P.under C = (g⁻¹ • P).under C :=
      hPC.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)) hle
    obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := C) (G := H) P
      (g⁻¹ • P) heq
    have hh' : g⁻¹ • P = (h : G) • P := hh
    have h1 : ((h : G)⁻¹ * g⁻¹) • P = P := by
      rw [mul_smul, hh', ← mul_smul, inv_mul_cancel, one_smul]
    have h3 := H.mul_mem h.2 (hD _ h1)
    rw [← mul_assoc, mul_inv_cancel, one_mul] at h3
    apply hq
    refine QuotientGroup.eq.2 ?_
    rw [mul_one]
    exact h3
  obtain ⟨x, hxP, hxs⟩ := Set.not_subset.1 hnot
  refine ⟨(x : B), hxP, fun h => fix_mem H x h, fun g hg hgx => hxs ?_⟩
  refine Set.mem_iUnion₂.2 ⟨Q (g : G ⧸ H), ⟨(g : G ⧸ H), ?_, rfl⟩, ?_⟩
  · intro h1
    have h2 := QuotientGroup.eq.1 h1
    rw [mul_one, inv_mem_iff] at h2
    exact hg h2
  · rw [hQ g]
    change (x : B) ∈ g⁻¹ • P
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    exact hgx

end RamanujanPetersson.EtCompact.DecSep

end


end

-- ===== S4.Def_RP_EtCompact_PushBC =====
section

/-!
# S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart

For an etale `c : V ⟶ X` and any `j : U ⟶ X`, put `U' = V ×_X U` with `j' = fst : U' ⟶ V`, `i = snd : U' ⟶ U`.
* `etBC`: `etComp c ⋙ etPull j ≅ etPull j' ⋙ etComp i` (`(W → V → X) ×_X U ≅ W ×_V U'` over `U`);
* **`pushResBC`**: `j_* ⋙ c^* ≅ i^* ⋙ j'_*` on etale sheaves (base change for an etale map);
* `stkBC` (`c` an open immersion): `(j_* G)_(c t) ≅ (j'_* (i^* G))_t`;
* **`stalkEquivBC`** (b2 on a chart): for `c : Spec A ⟶ X`, `j` open, `G` lisse, `t` closed,
  `(j_* G)_(c t) ≃ (j'_* (i^* G))_η̄^{II}`;
* on `P¹`: `p1Chart k s` (`chartA1` or `chartA1'`) and `p1Pt k s` with `p1Chart k s (p1Pt k s) = s` (closed if `s` is),
  `nonempty_pb` (`U ×_{P¹} A¹ ≠ ∅` for `U` nonempty), **`stalkEquivP1`**: `(j_* G)_s̄ ≃ (j'_* (i^* G))_η̄^{II}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PushBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Gen

theorem isLisse_res {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (g : U ⟶ X) [Etale g] {F : EtSh Λ X}
    (hF : IsLisse Λ F) : IsLisse Λ ((res g Λ).obj F) :=
  (hF.pull g).of_iso ((pullIsoRes g Λ).app F)

end Gen

section Chart

open RamanujanPetersson.EtCompact.RelFull

end Chart

section P1

open RamanujanPetersson.EtCompact.RelFull

end P1

end RamanujanPetersson.EtCompact.PushBC

end

end

-- ===== S4.Def_RP_EtCompact_GenTr =====
section

/-!
# S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point

* `galTrEquiv g y : Gal (g y) ≃* Gal y`: the Galois transport `GalTr.galTr` along an open immersion is bijective;
* `chainIso j' i Λ G η : (j'_* i^* G)_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and `η : U'`,
  with **`chainIso_stalkAut`** (Galois equivariance);
* `exists_gen`: for open immersions of a nonempty `U'` into spectra of domains there is `η` mapping to both generic
  points; `genIso`, `genGal` and **`genIso_galRep`**: the generic stalks are equivariantly isomorphic;
* `invH ρ H` (invariants under a subgroup), `invEquiv` (transport along an equivariant isomorphism) and
  **`stalkEquivGen j G hG s hs`**: for `j : Spec A ⟶ P¹` an open immersion and `s` a closed point,
  `(j_* G)_s̄ ≃ (G_η̄)^{θ(II)}` with `II` the inertia subgroup of `Gal(η̄_{A¹})` at the point `p1Pt k s` of the chart.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

end Equiv

section Chain

end Chain

section Gen

variable (B : Type) [CommRing B] [IsDomain B]

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

theorem mem_open_of_gen (η : U') (hη : j' η = GenBr.genPt A0) (O : Set (Spec (CommRingCat.of A))) (hO : IsOpen O)
    (hne : O.Nonempty) : i η ∈ O := by
  obtain ⟨_, hz, ⟨z, rfl⟩⟩ := nonempty_preirreducible_inter hO i.isOpenEmbedding.isOpen_range hne ⟨i η, η, rfl⟩
  have hV : IsOpen (j' '' (i ⁻¹' O)) := j'.isOpenEmbedding.isOpenMap _ (hO.preimage i.continuous)
  obtain ⟨w, hw, hwe⟩ := genPt_mem A0 _ hV ⟨j' z, z, hz, rfl⟩
  have e : w = η := j'.isOpenEmbedding.injective (hwe.trans hη.symm)
  exact e ▸ hw

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_InGal =====
section

/-!
# S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart

Abstract setting of `GenBr.toPi1`: `Ω` separably closed over `κ`, `K → κ` onto, `emb : K_U → Ω`. For a base ring
`R0 → K` let `B = integralClosure R0 Ω` and `C = proChart A K R0 = integralClosure R0 K_U` (so `emb : C → B`).
For a prime `𝔓` of `B` with `P' = 𝔓 ∩ C`:

* `toPi1_mem_inertia`: if `σ ∈ Gal(Ω/κ)` stabilizes `𝔓` and `B/𝔓` is the image of `R0`, then `toPi1 σ ∈ I(P')`;
* **`exists_lift_stab`**: every `g ∈ π₁` fixing `P'` lifts to `σ ∈ Gal(Ω/κ)` stabilizing `𝔓` (transitivity of the
  profinite group `Gal(Ω/E_κ)` on the primes of `B` over `P'`, `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`).
-/

set_option autoImplicit false

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.InGal

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.CurveCoh

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable (Ω : Type) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
variable (κ : Type) [Field κ] [Algebra K κ] [Algebra κ Ω] [IsScalarTower K κ Ω]
variable (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [Algebra R0 κ] [Algebra R0 Ω] [IsScalarTower R0 K Ω] [IsScalarTower R0 κ Ω]

instance smulComm_gal : SMulCommClass (Ω ≃ₐ[κ] Ω) R0 Ω where
  smul_comm σ r x := by
    rw [Algebra.smul_def, Algebra.smul_def, AlgEquiv.smul_def, AlgEquiv.smul_def, map_mul, fix_R0 Ω κ R0 σ r]

section Lift

end Lift

end RamanujanPetersson.EtCompact.InGal

end

end

-- ===== S4.Def_RP_AbsWild_Fin =====
section

/-!
# S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure

Generic setting: `A` a Dedekind domain with fraction field `K`, `Ω ⊇ K` a field with `A → K → Ω`
(later `K = κ0 A`, `Ω = SeparableClosure K = (GenPt.genS A).Ω`). For a finite Galois intermediate field
`L : FiniteGaloisIntermediateField K Ω`:

* `S_L := integralClosure A L` is a Dedekind domain, finite over `A`, with fraction field `L`, and
  `Gal(L/K)` is a Galois group of `S_L / A` (`IsGaloisGroup`);
* `iota L : S_L →ₐ[A] integralClosure A Ω` is the inclusion, `QL Q L := Q.comap (iota L)` for a prime `Q` of
  `integralClosure A Ω`: prime, over the same prime of `A`, maximal when `Q ∩ A ≠ ⊥` (`QLh`: as a
  `HeightOneSpectrum`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Fin

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

instance isGaloisGroup_SL (L : FiniteGaloisIntermediateField K Ω) :
    IsGaloisGroup (L ≃ₐ[K] L) A (integralClosure A L) :=
  IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) A (integralClosure A L) K L

theorem algebraMap_SL_injective (L : FiniteGaloisIntermediateField K Ω) :
    Function.Injective (algebraMap A (integralClosure A L)) :=
  fun _ _ h => algebraMap_L_injective L (congrArg Subtype.val h)

instance isTorsionFree_SL (L : FiniteGaloisIntermediateField K Ω) :
    Module.IsTorsionFree A (integralClosure A L) :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_SL_injective L)

instance faithfulSMul_SL (L : FiniteGaloisIntermediateField K Ω) :
    FaithfulSMul A (integralClosure A L) :=
  (faithfulSMul_iff_algebraMap_injective A _).2 (algebraMap_SL_injective L)

theorem iota_coe (L : FiniteGaloisIntermediateField K Ω) (s : integralClosure A L) :
    ((iota L s : integralClosure A Ω) : Ω) = ((s : L) : Ω) := rfl

variable (Q : Ideal (integralClosure A Ω))

/-- `Q_L := Q ∩ S_L`. -/
def QL (L : FiniteGaloisIntermediateField K Ω) : Ideal (integralClosure A L) := Q.comap (iota L)

theorem mem_QL (L : FiniteGaloisIntermediateField K Ω) (s : integralClosure A L) :
    s ∈ QL Q L ↔ iota L s ∈ Q := Iff.rfl

instance QL_isPrime [Q.IsPrime] (L : FiniteGaloisIntermediateField K Ω) : (QL Q L).IsPrime :=
  Ideal.comap_isPrime _ _

theorem QL_under (L : FiniteGaloisIntermediateField K Ω) :
    (QL Q L).comap (algebraMap A (integralClosure A L)) = Q.comap (algebraMap A (integralClosure A Ω)) := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, mem_QL, AlgHom.commutes]

end Fin

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Res =====
section

/-!
# S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`

Setting of `Fin`, plus `k` algebraically closed with `k → A`, a prime `Q` of `integralClosure A Ω` with
`p = Q ∩ A ≠ ⊥` and residue field `k` (`hk : ∀ a, ∃ c : k, a - c ∈ p`).

* `res_Q`, `res_QL`: every element of `integralClosure A Ω` (of `S_L`) is congruent mod `Q` (mod `Q_L`) to an
  element of `A` (the residue ring is integral over `A/p ≅ k`, which is algebraically closed);
* `mem_inertia_of_smul_eq`: the decomposition group of `Q_L` in `Gal(L/K)` is its inertia group
  (`smul_mem_iff_of_mem_inertia`: inertia elements preserve the ideal);
* `perfectField_of_res`: residue fields that are images of `k` are perfect (`perfectField_under`, `_QL`);
* K-model copies of `Swan.GlobE` with `[PerfectField]` in place of a finite residue field:
  `ramificationIdx'_under_eq_card'`, `intValuation_algebraMap_eq_pow'`, `adicAdd_algebraMap_eq'`
  (`|inertia Q| = e(Q | Q ∩ A)`, via Mathlib's `card_inertia_eq_ramificationIdxIn`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain WithZero
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

section Perfect

end Perfect

section Fix

end Fix

section ResQ

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

include h0 hk

/-- **Trivial residue extension**: every `y` is congruent mod `Q` to an element of `A`. -/
theorem res_Q (y : integralClosure A Ω) : ∃ a : A, y - algebraMap A (integralClosure A Ω) a ∈ Q := by
  have := under_isMaximal h0
  let _ : Field (A ⧸ Q.comap (algebraMap A (integralClosure A Ω))) := Ideal.Quotient.field _
  have hbij : Function.Bijective (algebraMap k (A ⧸ Q.comap (algebraMap A (integralClosure A Ω)))) := by
    refine ⟨RingHom.injective _, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨c, hc⟩ := hk a
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
    exact sub_mem_comm_iff.1 hc
  have : IsAlgClosed (A ⧸ Q.comap (algebraMap A (integralClosure A Ω))) :=
    IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective _ hbij)
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := A ⧸ Q.comap (algebraMap A (integralClosure A Ω)))
    (K := integralClosure A Ω ⧸ Q)).2 (Ideal.Quotient.mk Q y)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq]
  have hm : algebraMap (A ⧸ Q.comap (algebraMap A (integralClosure A Ω))) (integralClosure A Ω ⧸ Q)
      (Ideal.Quotient.mk (Q.comap (algebraMap A (integralClosure A Ω))) a) =
      Ideal.Quotient.mk Q (algebraMap A (integralClosure A Ω) a) := rfl
  exact ha.symm.trans hm

end ResQ

section GlobE'

end GlobE'

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Rst =====
section

/-!
# S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels

* `rst L : Gal(Ω/K) →* Gal(L/K)` (`restrictNormalHom`), `iota_rst_smul`: `iota (rst σ • s) = σ • iota s`;
* `inclS h : S_L1 → S_L2` for `L1 ≤ L2`, `rst_eq_of_le`: `rst L1 σ` only depends on `rst L2 σ`;
* `rst_mem_inertia_iff`: `rst L σ` is in the inertia group of `Q_L` iff `σ • y - y ∈ Q` for `y ∈ S_L`;
  `rst_mem_inertia_of_le`, and (`W` = `p`-elements of inertia, `PEl`) `rst_mem_W_of_le`: if `rst L2 σ ∈ W L2`
  then `rst L1 σ ∈ W L1`;
* `mem_inertia_of_forall`: the elementwise form of `mem_inertia_of_smul_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Rst

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

theorem rst_coe (L : FiniteGaloisIntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω) (x : L) :
    ((rst L σ x : L) : Ω) = σ (x : Ω) :=
  AlgEquiv.restrictNormal_commutes σ L x

theorem iota_rst_smul (L : FiniteGaloisIntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω) (s : integralClosure A L) :
    iota L (rst L σ • s) = σ • iota L s :=
  Subtype.ext (rst_coe L σ s)

end Rst

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Def =====
section

/-!
# S4-AbsWild, part 7 (Def): the pro-`p` wild inertia `Pw0 ⊆ Gal(Ω/K)`

`Pw0 K k h0 hk := ⨅ L, (W L Q).comap (rst L)` over all finite Galois `L ⊆ Ω` (`Ω / K` Galois). Then

* `exists_iota_eq`: every `y ∈ integralClosure A Ω` lies in some `S_L`;
* `pw0_stab`: elements of `Pw0` stabilise `Q` (they are in every finite-level inertia group);
* `pw0_normal`: `Pw0` is normalised by the stabiliser of `Q` (restrictions lie in the inertia groups of the
  `Q_L`, which normalise the `W L Q`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Def

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]

/-- Every element of `integralClosure A Ω` comes from some finite Galois level. -/
theorem exists_iota_eq (y : integralClosure A Ω) :
    ∃ (L : FiniteGaloisIntermediateField K Ω) (s : integralClosure A L), iota L s = y := by
  let L := FiniteGaloisIntermediateField.adjoin K ({(y : Ω)} : Set Ω)
  have hyL : (y : Ω) ∈ L.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin K ({(y : Ω)} : Set Ω) rfl
  have hint : IsIntegral A (⟨(y : Ω), hyL⟩ : L) :=
    (isIntegral_algHom_iff (L.val.restrictScalars A) L.val.toRingHom.injective).1 y.2
  exact ⟨L, ⟨_, hint⟩, rfl⟩

end Def

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtH2W_ChLift =====
section

/-!
# S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`

`A` a normal noetherian finite type `k`-domain, `t` a closed point, `j : U ⟶ Spec A` an open immersion, `U ≠ ∅`.
* `pb_shortExact`: pulling a short exact sequence back along `s : Y ⟶ X₃` keeps it short exact;
* `spInv_natural`, `spInv_oneStalk`: the specialisation `F_t̄ → F_η̄` is natural and keeps `1`;
* `FixLift`: `g : P ⟶ Λ_U` has an `II A t`-fixed generic lift of `1`;
* `exists_lift_of_inv`: `(j_* g)_t̄` hits `x` once an `II`-fixed generic vector maps to `sp x` (`RelFull.stalkEquiv`);
* **`exists_lift_of_fix`** (LOC-CRIT): for `0 → G → I → Q → 0` on `U` with `G` lisse and `s : Λ_U ⟶ Q`, if every
  lisse extension of `Λ_U` by `G` has a fixed lift of `1`, the germ of `s` at `t̄` lifts through `(j_* I)_t̄`;
  `exists_lift_of_fix'`: the same for any `c : Λ_{Spec A} ⟶ j_* Q`; `gg_eq_ofSec`: global germs are images of `1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.RelFull

section PB

end PB

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

/-- The global germ of `q` is the image of `1` under `ofSec q`. -/
theorem gg_eq_ofSec {Y : Scheme.{0}} (y : Y) {F : EtSh Λ Y} (q : F.obj.obj (op (etId Y))) :
    GGerm.gg (geomPtAt y) F q = (((geomPtAt y).stalkF Λ).map (PtSec.ofSec q)).hom (oneStalk Λ y) := by
  rw [SpOne.oneStalk_gg, GGerm.map_gg]
  exact congrArg _ (PtSec.sc_ofSec q).symm

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtFinite_LGerm =====
section

/-!
# S4-EtFinite, part LGerm: germs of restricted sections at closed points (D1 step T1b (ii))

For an etale `V → Y` and a section `w ∈ G(V)`, `resSec G V w` is the corresponding global section of
`res V.hom G` on `V.left`. Over an algebraically closed field `K` (`Y` locally of finite type):
* `germ_ptHom`: morphisms of points act on germs;
* `ratIso`, `ratStalkIso`: two `K`-rational geometric points with the same centre are isomorphic, so are their stalks;
* `resStalkIsoClosed`: at a closed point `v` of `V.left`, the stalk of `res V.hom G` is the stalk of `G` at `V.hom v`;
* `mem_supp_map`: supports pull back along maps of etale `Y`-schemes;
* **`ggerm_resSec_ne_zero`**: at a closed `v ∈ supp G w`, the germ of `resSec G V w` at `geomPtAt v` is nonzero.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

section Pt

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- The global section of `res V.hom G` defined by a section over `V`. -/
def resSec (G : EtSh Λ Y) (V : Y.Etale) (w : G.obj.obj (op V)) :
    ((res V.hom Λ).obj G).obj.obj (op (etId V.left)) :=
  (G.obj.map (EtPBC.EtMV.etCompTop V).hom.op).hom w

end Pt

section Rat

end Rat

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtH2W_Chart =====
section

/-!
# S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains

`B` etale over `k[X]` (`k` a field):
* `algebraMap_mem_nonZeroDivisors`, `algebraMap_injective`: `B` is flat, so nonzero polynomials stay regular;
* `comap_eq_bot_of_minimal`: minimal primes of `B` lie over `0`;
* **`isDomain_of_uniq`**: if only one prime of `B` lies over `0` (`GenPt.exists_chart_lift`), `B` is a domain
  (`B` is reduced, `EtKum.isReduced_of_loc`);
* **`isDedekindDomain_of_uniq`**: then `B` is a Dedekind domain (`EtDed.isDedekindDomain_of_unramified`).
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

variable (k : Type) [Field k] (B : Type) [CommRing B] [Algebra k[X] B] [Algebra.Etale k[X] B]

theorem algebraMap_injective [Nontrivial B] : Function.Injective (algebraMap k[X] B) :=
  (injective_iff_map_eq_zero _).2 fun a ha => by
    by_contra h0
    exact nonZeroDivisors.ne_zero (algebraMap_mem_nonZeroDivisors k B h0) ha

/-- Minimal primes of `B` lie over `0`. -/
theorem comap_eq_bot_of_minimal {p : Ideal B} (hp : p ∈ minimalPrimes B) :
    p.comap (algebraMap k[X] B) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
  by_contra h0
  exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) (Ideal.mem_comap.1 ha)
    (algebraMap_mem_nonZeroDivisors k B h0)

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Loc =====
section

/-!
# S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts

`k` algebraically closed, `t` a closed point of `A¹ = Spec k[X]`, `jI : U ⟶ A¹` an open immersion, `U ≠ ∅`.
* `FixAt k t jI G'`: on every etale chart `Spec B ⟶ A¹` (`B` a domain) and every point `v` over `t`, every lisse
  extension of `Λ` by `G'` (pulled back to `Spec B ×_{A¹} U`) has an `II B v`-fixed generic lift of `1`;
* `exists_pre_of_natIso`: preimages transported along a natural isomorphism;
* `exists_gg_lift`: on one chart, global germs of `j_* Q` lift through `j_* I` (`exists_lift_of_fix'`, `pushResBC`);
* **`epi_stalk_of_fixAt`**: for `0 → G' → I → Q → 0` on `U` with `G'` lisse, `FixAt` makes `(jI_* I)_t̄ → (jI_* Q)_t̄`
  onto (germs, `GenPt.exists_chart_lift`, `germ_mem_range`);
* **`locInf_of_fixAt`**: hence `LocInf k G` for `G` lisse on `A¹`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- The structure map `Spec B ⟶ A¹` of an etale chart (codomain stated as `A¹`). -/
def chMap (B : Type) [CommRing B] [Algebra k[X] B] [Algebra.Etale k[X] B] : Spec (CommRingCat.of B) ⟶ A1 k :=
  (LT.specEt k[X] B).hom

instance etale_chMap (B : Type) [CommRing B] [Algebra k[X] B] [Algebra.Etale k[X] B] : Etale (chMap k B) :=
  (LT.specEt k[X] B).prop

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_IPl =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form

For `A → B` injective with `g := Spec.map (A → B)` étale, `g (genPt B) = genPt A` (`gM_genPt`). The composite
`EE : Ω_A ≃+* Ω_B` of the identifications behind `conj` (`GenPt.sepE`), `GalTrE.sepE` and the point transport
`sepCongr` is `A`-linear (`EE_algebraMap`, from the `Over`-isomorphisms of geometric points and faithfulness of
`Spec`). `phi := galCongr ∘ galTrE g (genPt B) : Gal(genPt B) →* Gal(genPt A)` satisfies
`conj A (phi σ) = EE⁻¹ ∘ conj B σ ∘ EE` (`conj_phi`); it is injective (`phi_injective`), and every `ρ` whose
`EE`-conjugate fixes `B` is in its range (`exists_phi_eq`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IPl

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac

section Congr

universe u

variable {X : Scheme.{u}}

theorem galCongr_apply {y y' : X} (h : y = y') (σ : Gal y) (x : SeparableClosure (X.residueField y')) :
    galCongr h σ x = sepCongr h (σ ((sepCongr h).symm x)) := by
  subst h
  rfl

theorem specMap_sepCongr {y y' : X} (h : y = y') :
    Spec.map (CommRingCat.ofHom ((sepCongr h).symm : SeparableClosure (X.residueField y') →+*
      SeparableClosure (X.residueField y))) ≫ (geomPtAt y').pt = (geomPtAt y).pt := by
  subst h
  have e : CommRingCat.ofHom ((sepCongr (rfl : y = y)).symm : SeparableClosure (X.residueField y) →+*
      SeparableClosure (X.residueField y)) = 𝟙 _ := rfl
  rw [e, Spec.map_id]
  exact Category.id_comp _

end Congr

section Gen

end Gen

end RamanujanPetersson.EtH2W.IPl

end

end

-- ===== S4.Def_RP_EtH2W_IFix =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood

`T` an integrally closed domain over `A`, `R'` standard étale over `A`, `O` a local domain with `A`-algebra maps
`α : T → O` (injective) and `β : R' → O`. If `τ : T ≃ₐ[A] T` moves every element into `α⁻¹(𝔪_O)` (an inertia
element at that prime), then `τ ⊗ 1` preserves the kernel of `α ⊗ β : T ⊗[A] R' → O` (unibranch property:
both kernels are primes over `(0)` below `α⁻¹ ⊗ β⁻¹ (𝔪_O)`). Consequence `fix_of_eq`: if `α x = β r` then
`τ x = x`.
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtH2W.IFix

open RamanujanPetersson.EtSheaves

variable {A T R' O : Type*} [CommRing A] [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [Algebra A T]
  [CommRing R'] [Algebra A R'] [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra A O]

/-- An inertia automorphism `τ ⊗ 1` preserves the kernel of `α ⊗ β`. -/
theorem mu_tauT_eq_zero (P0 : StandardEtalePresentation A R') (α : T →ₐ[A] O) (hα : Function.Injective α)
    (β : R' →ₐ[A] O) (τ : T ≃ₐ[A] T) (hτ : ∀ x, α (τ x - x) ∈ IsLocalRing.maximalIdeal O)
    (s : T ⊗[A] R') (hs : mu α β s = 0) : mu α β (InertiaFix.tauT τ s) = 0 := by
  let μ := mu α β
  let 𝔮 : Ideal (T ⊗[A] R') := (IsLocalRing.maximalIdeal O).comap μ
  let 𝔭 : Ideal (T ⊗[A] R') := RingHom.ker μ
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have : 𝔮.IsPrime := Ideal.comap_isPrime _ _
  let Q : Ideal T := (IsLocalRing.maximalIdeal O).comap α
  have hQ : ∀ b ∈ Q, b ⊗ₜ[A] (1 : R') ∈ 𝔮 := by
    intro b hb
    show μ (b ⊗ₜ[A] (1 : R')) ∈ IsLocalRing.maximalIdeal O
    have e : μ (b ⊗ₜ[A] (1 : R')) = α b := by simp [μ, mu]
    rw [e]
    exact hb
  have hτQ : ∀ b, τ b - b ∈ Q := fun b => hτ b
  have h𝔮 : 𝔮.comap (InertiaFix.tauT τ) = 𝔮 := InertiaFix.comap_tauT_eq τ Q hτQ 𝔮 hQ
  have h𝔭𝔮 : 𝔭 ≤ 𝔮 := by
    intro s hs
    show μ s ∈ IsLocalRing.maximalIdeal O
    rw [RingHom.mem_ker.mp hs]
    exact Ideal.zero_mem _
  have h0 : 𝔭.comap (algebraMap T (T ⊗[A] R')) = ⊥ := by
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_bot, 𝔭, RingHom.mem_ker]
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    constructor
    · intro h
      apply hα
      simpa [μ, mu] using h
    · rintro rfl
      simp
  have h0' : (𝔭.comap (InertiaFix.tauT τ)).comap (algebraMap T (T ⊗[A] R')) = ⊥ := by
    ext x
    simp only [Ideal.mem_comap]
    rw [InertiaFix.tauT_algebraMap, ← Ideal.mem_comap, h0, Ideal.mem_bot,
      Ideal.mem_bot, map_eq_zero_iff τ τ.injective]
  have h1 : 𝔭.comap (InertiaFix.tauT τ) ≤ 𝔮 := by
    calc 𝔭.comap (InertiaFix.tauT τ) ≤ 𝔮.comap (InertiaFix.tauT τ) := Ideal.comap_mono h𝔭𝔮
      _ = 𝔮 := h𝔮
  have heq : 𝔭.comap (InertiaFix.tauT τ) = 𝔭 :=
    Unibranch.unibranch (P0.baseChange (T := T)) h1 h𝔭𝔮 h0' h0
  have : s ∈ 𝔭.comap (InertiaFix.tauT τ) := by
    rw [heq]
    exact RingHom.mem_ker.mpr hs
  exact RingHom.mem_ker.mp (Ideal.mem_comap.mp this)

end RamanujanPetersson.EtH2W.IFix

end

end

-- ===== S4.Def_RP_EtH2W_IFld =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)

`B` an `A`-algebra with `A → B → Ω` (`Ω` a field algebraic over `A`), `PB` a prime of `integralClosure B Ω` and
`Q := PB ∩ integralClosure A Ω`. Assume `B_f` is standard étale over `A` for some `f ∉ PB` and that every element of
`integralClosure A Ω` is congruent modulo `PB` to an element of `A` (residue field of the base point algebraically
closed). Then every `A`-automorphism `ρ` of `Ω` stabilizing `Q` fixes `B` pointwise (`fix_of_stab`).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtH2W.IFld

open RamanujanPetersson.EtCompact.SpecLift

variable {A B Ω : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  [Field Ω] [Algebra A Ω] [Algebra B Ω] [IsScalarTower A B Ω]

/-- `galB ρ` as an automorphism. -/
def galE (ρ : Ω ≃ₐ[A] Ω) : integralClosure A Ω ≃ₐ[A] integralClosure A Ω :=
  AlgEquiv.ofAlgHom (galB ρ) (galB ρ.symm)
    (AlgHom.ext fun x => Subtype.ext (by simp [galB_coe]))
    (AlgHom.ext fun x => Subtype.ext (by simp [galB_coe]))

theorem galE_coe (ρ : Ω ≃ₐ[A] Ω) (x : integralClosure A Ω) : ((galE ρ x : integralClosure A Ω) : Ω) = ρ x := rfl

end RamanujanPetersson.EtH2W.IFld

end

end

-- ===== S4.Def_RP_EtH2W_Thm =====
section

/-!
# S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts

`k` algebraically closed, `t` a point of `A¹ = Spec k[X]`, `jI : U ⟶ A¹` an open immersion, `U ≠ ∅`.
* `WildAt k t jI G'`: on every etale chart `(Spec B, v)` over `t` (`B` a domain) there is a pro-(unit in `Λ`) subgroup
  `Pw ≤ Gal(η̄_B)`, normalised by the inertia `II B v`, with no nonzero `Pw`-fixed vector in the generic stalk of
  `G'` pulled back to `Spec B ×_{A¹} U` and pushed to `Spec B` (absolute wild inertia, chart form);
* `fixAt_of_wildAt`: `WildAt → FixAt` (`exists_fixed_push` at the generic point of the chart);
* **`hc2_eq_zero_of_wildAt`** (H2W, chart form): `H²_c(A¹, G) = 0` for `G` lisse on `A¹` with `WildAt` at `∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

omit [IsAlgClosed k] in
/-- A chart over a point meets every nonempty open of `A¹`. -/
theorem nonempty_pb_chMap (B : Type) [CommRing B] [Algebra k[X] B] [Algebra.Etale k[X] B]
    (v : Spec (CommRingCat.of B)) {U : Scheme.{0}} (jI : U ⟶ A1 k) [IsOpenImmersion jI] [Nonempty U] :
    Nonempty (pullback (chMap k B) jI : Scheme.{0}) := by
  obtain ⟨p, ⟨x, hx⟩, ⟨y, hy⟩⟩ := nonempty_preirreducible_inter
    (chMap k B).isOpenMap.isOpen_range jI.isOpenEmbedding.isOpen_range ⟨_, v, rfl⟩ (Set.range_nonempty _)
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x y (hx.trans hy.symm)
  exact ⟨z⟩

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_IPro =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map

* `proUnit_comap`: for `φ : G₁ →* G₂` such that every open `N ≤ G₁` contains `φ⁻¹ N'` for an open normal
  `N' ≤ G₂`, `ProUnit Λ P → P ≤ range φ → ProUnit Λ (P.comap φ)`.
* `phi_apply`: `phi σ = T⁻¹ ∘ σ ∘ T` for `T := GalTrE.sepE ∘ sepCongr⁻¹`.
* `phi_open`: `phi` has the property above (Krull topology: a finite subextension `E` upstairs, a basis of `E`
  pulled back by `T`, the normal closure of what it generates downstairs).
* **`proUnit_comap_phi`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IPro

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W.IPl

theorem proUnit_comap {Λ : Type*} [CommRing Λ] {G₁ G₂ : Type*} [Group G₁] [Group G₂] [TopologicalSpace G₁]
    [TopologicalSpace G₂] (φ : G₁ →* G₂) (P : Subgroup G₂) (hP : P ≤ φ.range)
    (hopen : ∀ N : Subgroup G₁, IsOpen (N : Set G₁) → ∃ N' : Subgroup G₂, IsOpen (N' : Set G₂) ∧ N'.Normal ∧
      ∀ x : G₁, φ x ∈ N' → x ∈ N)
    (h : ProUnit Λ P) : ProUnit Λ (P.comap φ) := by
  intro N hN _
  obtain ⟨N', hN'o, hN'n, hN'⟩ := hopen N hN
  have hu := h N' hN'o hN'n
  let ψ : P.comap φ →* P := (φ.comp (P.comap φ).subtype).codRestrict P (fun x => x.2)
  have hψ : Function.Surjective ψ := by
    rintro ⟨p, hp⟩
    obtain ⟨x, hx⟩ := hP hp
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    show φ x ∈ P
    rw [hx]
    exact hp
  have hle : (N'.subgroupOf P).comap ψ ≤ N.subgroupOf (P.comap φ) := by
    intro x hx
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf] at hx
    rw [Subgroup.mem_subgroupOf]
    exact hN' x hx
  have hd : (N.subgroupOf (P.comap φ)).index ∣ (N'.subgroupOf P).index := by
    rw [← Subgroup.index_comap_of_surjective _ hψ]
    exact Subgroup.index_dvd_of_le hle
  obtain ⟨c, hc⟩ := hd
  rw [hc, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

end RamanujanPetersson.EtH2W.IPro

end

end

-- ===== S4.Def_RP_EtH2W_IStk =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 5: the generic stalk of an étale chart, Galois-equivariantly

For `A → B` injective with `gM A B` étale and an open immersion `jI : U ⟶ Spec A`, the generic stalk of
`(push fst)(res snd G')` on `Spec B` is linearly isomorphic to the generic stalk of `(push jI) G'` on `Spec A`,
equivariantly along `phi : Gal(genPt B) →* Gal(genPt A)` (`exists_stalkTr`): base change `pushResBC`, the stalk
of a restriction `GalTrE.resTrIsoE`, and the point transport `gM (genPt B) = genPt A`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2W.IStk

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W.IPl

/-- Stalks along an equality of points, equivariantly along `galCongr`. -/
theorem exists_congr {X : Scheme.{0}} {Λ : Type} [CommRing Λ] (F : EtSh Λ X) {y y' : X} (h : y = y') :
    ∃ e : stalk Λ F y ≃ₗ[Λ] stalk Λ F y', ∀ σ m, e (galRep Λ F y σ m) = galRep Λ F y' (galCongr h σ) (e m) := by
  subst h
  exact ⟨LinearEquiv.refl Λ _, fun _ _ => rfl⟩

end RamanujanPetersson.EtH2W.IStk

end

end

-- ===== S4.Def_RP_EtH2W_IStab =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs

For `A → B` injective and étale, `v ∈ Spec B`, put `QA := fA⁻¹ (PP B v)`, a prime of `integralClosure A Ω_A`
over `gM v` (`QA_comap`), where `fA x = EE x`. Then `phi` maps `II B v` into the stabilizer of `QA`
(`phi_mem_stab`), and, when every element of `integralClosure B Ω_B` is congruent mod `PP B v` to an element
of `A` (trivial residue extension), every element of that stabilizer is in the range of `phi`
(`exists_phi_of_stab`, through `IFld.fix_of_stab` and `IPl.exists_phi_eq`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IStab

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtH2W.IPl

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

/-- The `A`-algebra structure on `Ω_B` through `B`. -/
abbrev algAB : Algebra A (GenPt.genS B).Ω := ((algebraMap B (GenPt.genS B).Ω).comp (algebraMap A B)).toAlgebra

/- Low priority, so that `GenPt.algS` stays the instance on `Ω_A` (else `algAB A A` competes). -/
attribute [local instance 10] algAB

omit [IsDomain A] in
theorem towerAB : IsScalarTower A B (GenPt.genS B).Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] towerAB

theorem isAlg_A : Algebra.IsAlgebraic A (GenPt.genS A).Ω := by
  have : Algebra.IsAlgebraic A (κ0 A) := IsLocalization.isAlgebraic (κ0 A) (nonZeroDivisors A)
  exact Algebra.IsAlgebraic.trans A (κ0 A) (SeparableClosure (κ0 A))

end RamanujanPetersson.EtH2W.IStab

end

end

-- ===== S4.Def_RP_AbsWild_Cnj =====
section

/-!
# S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`

`Ω_A = (genS A).Ω = SeparableClosure κ0` with `κ0 = Frac A`.

* `conjK : Gal(genPt A) ≃* Gal(Ω_A/κ0)` (conjugation by `sepE`), with `conjK_open` (the `IPro.phi_open` pattern);
* `Pw A k h0 hk := (Pw0 κ0 k h0 hk).comap conjK`, with **`pw_stab`**, **`pw_normal`**, **`proUnit_pw`** and
  **`exists_pw_restr`** (`Pw` maps onto every finite-level `W L`);
* `A = k[X]`, `t` closed: `PwT k t ht Q hQ hQt` and **`wildBase_of_pw`**: `WildBase t jI G'` as soon as every
  `Pw`-invariant stalk element vanishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain
open RamanujanPetersson.EtSheaves

namespace RamanujanPetersson.AbsWild

section Cnj

variable (A : Type) [CommRing A] [IsDomain A]

instance towerKS : IsScalarTower A (EtCompact.GenFrac.κ0 A) (EtCompact.GenPt.genS A).Ω :=
  EtCompact.GenFrac.towerΩ A

instance isGalois_KS : IsGalois (EtCompact.GenFrac.κ0 A) (EtCompact.GenPt.genS A).Ω :=
  (inferInstance : IsGalois (EtCompact.GenFrac.κ0 A) (SeparableClosure (EtCompact.GenFrac.κ0 A)))

end Cnj

section Pw

variable (A : Type) [CommRing A] [IsDedekindDomain A] (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A (EtCompact.GenPt.genS A).Ω)} [Q.IsPrime]
  (h0 : Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈
    Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)))

/-- `CharP κ0 p` from `CharP k p`. -/
theorem charP_κ0 (p : ℕ) [CharP k p] : CharP (EtCompact.GenFrac.κ0 A) p :=
  charP_of_injective_ringHom (f := (algebraMap A (EtCompact.GenFrac.κ0 A)).comp (algebraMap k A))
    (RingHom.injective _) p

end Pw

section Base

open Polynomial

variable (k : Type) [Field k] [IsAlgClosed k]

/-- A closed point of `A¹_k` is a nonzero prime. -/
theorem asIdeal_ne_bot_of_closed (t : Spec (CommRingCat.of k[X]))
    (ht : IsClosed ({t} : Set (Spec (CommRingCat.of k[X])))) : t.asIdeal ≠ ⊥ := by
  have hmax : t.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mp ht
  intro h
  rw [h] at hmax
  exact Polynomial.not_isField (R := k) (Ring.isField_iff_maximal_bot.2 hmax)

/-- At a closed point of `A¹_k` every function is congruent to a constant (Nullstellensatz). -/
theorem res_const_of_closed (t : Spec (CommRingCat.of k[X]))
    (ht : IsClosed ({t} : Set (Spec (CommRingCat.of k[X])))) :
    ∀ a : k[X], ∃ c : k, a - algebraMap k k[X] c ∈ t.asIdeal := by
  have hmax : t.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mp ht
  intro a
  let _ := Ideal.Quotient.field t.asIdeal
  have : Module.Finite k (k[X] ⧸ t.asIdeal) := finite_of_finite_type_of_isJacobsonRing k (k[X] ⧸ t.asIdeal)
  obtain ⟨c0, hc0⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := k[X] ⧸ t.asIdeal)).2
    (Ideal.Quotient.mk t.asIdeal a)
  refine ⟨c0, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, Ideal.Quotient.mk_algebraMap, hc0, sub_self]

end Base

end RamanujanPetersson.AbsWild

end

end


