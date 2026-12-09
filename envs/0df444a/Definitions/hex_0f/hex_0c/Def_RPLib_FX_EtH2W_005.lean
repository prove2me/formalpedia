-- Prove2me | Definitions.hex_0f.hex_0c.Def_RPLib_FX_EtH2W_005
-- name    : RPLib_FX_EtH2W_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:05:51.244957+00:00
-- url     : https://prove2.me/theorems/0f0ca76c-8bea-5e0e-b880-8d4a7f015159
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 005
-- statement:
--   File 005 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Lsh`: S4-EtSheaves, part 12: extension by zero `j_!`
--   * `S4.Def_RP_EtSheaves_LshFF`: S4-EtSheaves, part 13: `j_!` is fully faithful for a monomorphism `j`
--   * `S4.Def_RP_EtSheaves_LiftFull`: S4-EtSheaves, part 16: base change along a closed immersion is locally full
--   * `S4.Def_RP_EtSheaves_LiftSch`: S4-EtSheaves, part 18: base change along a closed immersion is cover dense
--   * `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
--   * `S4.Def_RP_EtCompact_P1`: S4-EtCompact, part 11: the projective line `P^1_K = Proj K[X₀, X₁]` (O6, explicit compactifications)
--   * `S4.Def_RP_EtSheaves_CutSet`: S4-EtSheaves, part 21: `F_S` for a subset `S`
--   * `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
--   * `S4.Def_RP_EtCompact_P1Cover`: S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)
--   * `S4.Def_RP_EtCompact_P1Sky`: S4-EtCompact, E1b (O7b): `H¹` of point-supported sheaves on a union of two affines; `P¹`
--   * `S4.Def_RP_EtCompact_StkTr`: S4-EtCompact, E2 (O7b): stalks along an open immersion
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_ResPt`: S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`
--   * `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
--   * `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_PushStk`: S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`
--   * `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
--   * `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
--   * `S4.Def_RP_EtPBC_A_O2Fl`: S4-EtPBC-A, O2 (MV route), Fl: free sheaves are extensions by zero
--   * `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
--   * `S4.Def_RP_EtCompact_ParPush`: S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`
--   * `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
--   * `S4.Def_RP_EtPBC_A_O2E1`: S4-EtPBC-A, O2 C-plan S4a: rings of finite type and unramified over a Dedekind domain
--   * `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
--   * `S4.Def_RP_EtH2W_IFld`: S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)
--   * `S4.Def_RP_EtPi1Geo_Ker`: S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_52.hex_c1.Def_RPLib_FX_EtH2W_004

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 005

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Lsh`: S4-EtSheaves, part 12: extension by zero `j_!`
* `S4.Def_RP_EtSheaves_LshFF`: S4-EtSheaves, part 13: `j_!` is fully faithful for a monomorphism `j`
* `S4.Def_RP_EtSheaves_LiftFull`: S4-EtSheaves, part 16: base change along a closed immersion is locally full
* `S4.Def_RP_EtSheaves_LiftSch`: S4-EtSheaves, part 18: base change along a closed immersion is cover dense
* `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
* `S4.Def_RP_EtCompact_P1`: S4-EtCompact, part 11: the projective line `P^1_K = Proj K[X₀, X₁]` (O6, explicit compactifications)
* `S4.Def_RP_EtSheaves_CutSet`: S4-EtSheaves, part 21: `F_S` for a subset `S`
* `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
* `S4.Def_RP_EtCompact_P1Cover`: S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)
* `S4.Def_RP_EtCompact_P1Sky`: S4-EtCompact, E1b (O7b): `H¹` of point-supported sheaves on a union of two affines; `P¹`
* `S4.Def_RP_EtCompact_StkTr`: S4-EtCompact, E2 (O7b): stalks along an open immersion
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_ResPt`: S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`
* `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
* `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_PushStk`: S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`
* `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
* `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
* `S4.Def_RP_EtPBC_A_O2Fl`: S4-EtPBC-A, O2 (MV route), Fl: free sheaves are extensions by zero
* `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
* `S4.Def_RP_EtCompact_ParPush`: S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`
* `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
* `S4.Def_RP_EtPBC_A_O2E1`: S4-EtPBC-A, O2 C-plan S4a: rings of finite type and unramified over a Dedekind domain
* `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
* `S4.Def_RP_EtH2W_IFld`: S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)
* `S4.Def_RP_EtPi1Geo_Ker`: S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`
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

/-- **Extension by zero** `j_!`: the left adjoint of restriction along the etale `j`. -/
abbrev lsh : EtSh Λ U ⥤ EtSh Λ X :=
  (etComp j).sheafPullback (ModuleCat.{u} Λ) U.smallEtaleTopology X.smallEtaleTopology

/-- `j_! ⊣ res j`. -/
def lshAdj : lsh j Λ ⊣ res j Λ := Functor.sheafAdjunctionContinuous _ _ _ _

end Lsh

section Stalks

/-- The point of `U`'s site with fibre `etComp j ⋙ (t ≫ j).fiber`, for `j` mono. -/
def lshPt [Mono j] (t : GeomPt U) : (U.smallEtaleTopology).Point where
  fiber := etComp j ⋙ (t.map j).point.fiber
  isCofiltered := IsCofiltered.of_equivalence (lshElemEquiv j t)
  initiallySmall := by
    have : InitiallySmall.{u} t.point.fiber.Elements := t.point.initiallySmall
    exact initiallySmall_of_initial_of_initiallySmall (lshElemEquiv j t).functor
  jointly_surjective {W} R hR x := by
    obtain ⟨Y, f, hf, y, hy⟩ := t.point.jointly_surjective R hR ((lshFiberIso j t).inv.app W x)
    refine ⟨Y, f, hf, (lshFiberIso j t).hom.app Y y, ?_⟩
    calc (etComp j ⋙ (t.map j).point.fiber).map f ((lshFiberIso j t).hom.app Y y)
        = (lshFiberIso j t).hom.app W (t.point.fiber.map f y) :=
          (types_congr_hom ((lshFiberIso j t).hom.naturality f) y).symm
      _ = (lshFiberIso j t).hom.app W ((lshFiberIso j t).inv.app W x) := by rw [hy]
      _ = x := types_congr_hom ((lshFiberIso j t).inv_hom_id_app W) x

variable (Λ : Type u) [CommRing Λ]

/-- **Stalks of `j_!` off the image of `j`** vanish. -/
theorem lsh_stalk_isZero (s : GeomPt X) (hs : s.center ∉ Set.range j) (G : EtSh Λ U) :
    IsZero ((s.stalkF Λ).obj ((lsh j Λ).obj G)) := by
  let adj := (lshAdj j Λ).comp (s.point.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ))
  have hE : ∀ W : U.Etale, IsEmpty (s.point.fiber.obj ((etComp j).obj W)) := fun W =>
    ⟨fun (b : Over.mk s.pt ⟶ (Scheme.Etale.forget X).obj ((etComp j).obj W)) => hs
      ⟨(b.left ≫ W.hom : Spec (CommRingCat.of s.Ω) ⟶ U) default, by
        have hw : (b.left ≫ W.hom) ≫ j = s.pt := (Category.assoc _ _ _).trans (Over.w b)
        rw [← Scheme.Hom.comp_apply, hw]; rfl⟩⟩
  have hsub : ∀ f g : G ⟶ (s.point.skyscraperSheafFunctor ⋙ res j Λ).obj
      ((s.stalkF Λ).obj ((lsh j Λ).obj G)), f = g := by
    intro f g
    refine Sheaf.hom_ext (NatTrans.ext (funext fun W => ?_))
    exact Pi.hom_ext _ _ (fun i => (hE W.unop).elim i)
  rw [IsZero.iff_id_eq_zero]
  exact (adj.homEquiv G _).injective (hsub _ _)

end Stalks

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

/-- The adjoint triple `j_! ⊣ j^* ⊣ j_*` (with `j^* = res j`). -/
def lshTriple : Adjunction.Triple (lsh j Λ) (res j Λ) (push j Λ) := ⟨lshAdj j Λ, resAdj j Λ⟩

instance isIso_lshAdj_unit : IsIso (lshAdj j Λ).unit :=
  (lshTriple j Λ).isIso_unit_iff_isIso_counit.2 (isIso_resAdj_counit j Λ)

end Mono

section OpenImm

end OpenImm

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

variable {Z X : Scheme.{u}} (i : Z ⟶ X) {U V : X.Etale}
  (f : (etPull i).obj U ⟶ (etPull i).obj V)

variable [IsClosedImmersion i]

/-- `O ⟶ U`. -/
def graphL : graphEt i f ⟶ U :=
  MorphismProperty.Over.homMk ((graphOpens i f).ι ≫ pullback.fst U.hom V.hom) (by
    rw [Category.assoc]; rfl)

/-- `O ⟶ V`. -/
def graphR : graphEt i f ⟶ V :=
  MorphismProperty.Over.homMk ((graphOpens i f).ι ≫ pullback.snd U.hom V.hom) (by
    rw [Category.assoc, ← pullback.condition]; rfl)

/-- `O_Z ⟶ (U ×_X V)_Z`. -/
def graphRho : pullback (graphEt i f).hom i ⟶ pullback (prodHom U V) i :=
  pullback.lift (pullback.fst _ i ≫ (graphOpens i f).ι) (pullback.snd _ i) (by
    rw [Category.assoc]; exact pullback.condition)

theorem map_graphL_left : ((etPull i).map (graphL i f)).left = graphRho i f ≫ prU i U V := by
  rw [etPull_map_left]
  apply pullback.hom_ext
  · simp [graphRho, prU, graphL]
  · simp [graphRho, prU]

theorem map_graphR_left : ((etPull i).map (graphR i f)).left = graphRho i f ≫ prV i U V := by
  rw [etPull_map_left]
  apply pullback.hom_ext
  · simp [graphRho, prV, graphR]
  · simp [graphRho, prV]

theorem range_graphRho : Set.range (graphRho i f) ⊆ Set.range (graphSec i f) := by
  rintro _ ⟨y, rfl⟩
  rw [← graphOpens_spec i f, Set.mem_preimage, ← Scheme.Hom.comp_apply, graphRho,
    pullback.lift_fst, Scheme.Hom.comp_apply, ← Scheme.Opens.range_ι]
  exact ⟨_, rfl⟩

/-- `O_Z ⟶ U_Z`. -/
def graphTau : pullback (graphEt i f).hom i ⟶ pullback U.hom i :=
  IsOpenImmersion.lift (graphSec i f) (graphRho i f) (range_graphRho i f)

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

variable {B : Type u} [CommRing B] [Algebra (A ⧸ I) B] (W : Z.Etale)
  (b0 : Spec (.of B) ⟶ W.left)
  (hb : b0 ≫ W.hom = Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) B)) ≫ eR.inv ≫
    pullback.snd e i)
  (g : B) (E : Localization.Away g ≃ₐ[A ⧸ I] (A ⧸ I) ⊗[A] P.Ring)

include hb in
theorem liftMap_w : liftMap i e I eR hfst P W b0 g E ≫ W.hom = pullback.snd (hP e P) i := by
  simp only [liftMap, Category.assoc]
  rw [hb, spec_comp_assoc, pullbackSpecIso_hom_fst'_assoc, toPB_fst_assoc, Iso.hom_inv_id_assoc,
    toZ0, pullback.lift_snd]

end Local

section Global

end Global

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_Exact =====
section

/-!
# S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)

Exactness is detected on stalks (`exact_iff_stalk`, `exact_of_family`):
* `f^*` for every `f`: `(f^*F)_s ≅ F_(s ≫ f)` (`pullStalkIso`);
* `i_*` for a closed immersion `i`: at points of `Z`, `i_* ⋙ (t ≫ i)-stalk ≅ t-stalk` (counit iso),
  off `Z` the stalks vanish;
* `j_!` for an open immersion `j`: `lshStalkIso` on the image, zero stalks off it.
Each functor is additive and preserves homology, hence preserves finite limits and colimits.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

section Pull

end Pull

section Closed

end Closed

section Open

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

instance lsh_additive : (lsh j Λ).Additive := (lshAdj j Λ).left_adjoint_additive

end Open

end RamanujanPetersson.EtCompact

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

/-- **`P^1_K` is proper over `K`.** -/
instance P1.isProper_toSpecK : IsProper (P1.toSpecK K) := by
  unfold P1.toSpecK
  infer_instance

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtSheaves_CutSet =====
section

/-!
# S4-EtSheaves, part 21: `F_S` for a subset `S`

For an open `W`: `openCut W F = j_! j^* F` with `openCutι : F_W ⟶ F`. For the closed complement of an open `V`:
`quotCut V F = coker (F_V ⟶ F)` (`= i_* i^* F`, part 19). For any `S`: `cut S F = (F_{closure S})_O` with
`O = interior (coborder S)` (`= coborder S`, open, when `S` is locally closed). For `S` locally closed the stalk of
`cut S F` is `F_s` over `S` (`cutStalkIso`) and zero elsewhere (`isZero_stalk_cut`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Topology

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

/-- `F_W = j_! j^* F` for an open `W`. -/
abbrev openCut (W : X.Opens) (F : EtSh Λ X) : EtSh Λ X := (lsh W.ι Λ).obj ((res W.ι Λ).obj F)

/-- The inclusion `F_W ⟶ F`. -/
abbrev openCutι (W : X.Opens) (F : EtSh Λ X) : openCut Λ W F ⟶ F := (lshAdj W.ι Λ).counit.app F

/-- `F_Z = F / F_V` for the closed complement `Z` of an open `V`. -/
abbrev quotCut (V : X.Opens) (F : EtSh Λ X) : EtSh Λ X := cokernel (openCutι Λ V F)

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_Cpt =====
section

/-!
# S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)

A compactification `c : Cpt f` of `f : X ⟶ B` is an open immersion `j : X ⟶ Z`, a closed immersion
`i : Z ⟶ P` and a proper `fbar : P ⟶ B` with `j ≫ i ≫ fbar = f`. Then
* `c.ext = j_! ⋙ i_*` (exact), `R^n f_! := R^n fbar_* ∘ c.ext` (`Functor.rightDerived`);
* `H^n_c(S, F) := H^n(P, c.ext (cut S F))` for `S ⊆ X` locally closed (`c.Hc`), with the excision
  long exact sequence (`excE_exact₁/₂/₃` for any exact `E`, here `E = c.ext`);
* independence of the compactification along a closed change of ambient `ι : P ⟶ P'`
  (`Cpt.pushAlong`, `Cpt.hcPushAlong`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ]

section ExcE

end ExcE

namespace Cpt

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

variable (Λ) in
/-- The extension `i_* j_! : EtSh Λ X ⥤ EtSh Λ P`. -/
abbrev ext : EtSh Λ X ⥤ EtSh Λ c.P := lsh c.j Λ ⋙ push c.i Λ

instance ext_additive : (c.ext Λ).Additive := inferInstance

end Cpt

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

theorem eq_zero_of_dehom' {n : ℕ} {a : MvPolynomial (Fin 2) K} (ha : a.IsHomogeneous n)
    (h0 : dehom' a = 0) : a = 0 := by
  have hs : (swapP a).IsHomogeneous n := ha.rename_isHomogeneous
  have h1 : swapP a = 0 := eq_zero_of_dehom hs h0
  exact rename_injective _ (Equiv.injective _) (h1.trans (map_zero _).symm)

/-- `K[X₀, X₁]_(X₁) → K[t]`, induced by `dehom'`. -/
def awayDehom' : Away (homogeneousSubmodule (Fin 2) K) (X 1 : MvPolynomial (Fin 2) K) →+* Polynomial K :=
  (Localization.awayLift ((dehom' : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K) :
      MvPolynomial (Fin 2) K →+* Polynomial K) (X 1) isUnit_dehom'_X1).comp
    (algebraMap (Away (homogeneousSubmodule (Fin 2) K) (X 1 : MvPolynomial (Fin 2) K))
      (Localization.Away (X 1 : MvPolynomial (Fin 2) K)))

end Chart1

section Cover

end Cover

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1Sky =====
section

/-!
# S4-EtCompact, E1b (O7b): `H¹` of point-supported sheaves on a union of two affines; `P¹`

* **`sections_surj_cover`**: for a short exact `0 → X₁ → X₂ → X₃ → 0` with `X₁` supported on closed points (Galois-trivial
  there), global sections of `X₂ → X₃` are surjective on `Y = U ∪ V` with `U`, `V`, `U ∩ V` affine;
* **`H1_eq_zero_of_cover`**: then `H¹(Y, X₁) = 0` (Cartan's argument with `0 → F → god F → Q → 0`);
* `P1.isLocallyNoetherian`; **`P1.H1_closed`**: `H¹(P¹, Z) = 0` when `Z` has zero stalk at the generic point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- **Global sections are surjective** on a union of two affines with affine intersection. -/
theorem sections_surj_cover {S : ShortComplex (EtSh Λ Y)} (hS : S.ShortExact) [IsLocallyNoetherian Y]
    (hF : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → IsZero (Mx S.X₁ y))
    (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y))
    (U V : Y.Opens) (hUV : ∀ x : Y, x ∈ U ∨ x ∈ V) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUVa : IsAffineOpen (U ⊓ V)) :
    Function.Surjective (S.g.hom.app (op (etId Y))).hom := by
  intro q
  let T : Y.Etale := etId Y
  have h1 : CechExact Λ S.X₁ := cechExact_of_closed S.X₁ hF hG
  have : IsAffine (opn T U).left := hU
  have : IsAffine (opn T V).left := hV
  have : IsAffine (opn T (U ⊓ V)).left := hUVa
  obtain ⟨a1, ha1⟩ := sections_surj hS h1 (opn T U) ((S.X₃.obj.map (opnι T U).op).hom q)
  obtain ⟨a2, ha2⟩ := sections_surj hS h1 (opn T V) ((S.X₃.obj.map (opnι T V).op).hom q)
  let i1 : opn T (U ⊓ V) ⟶ opn T U := opnLE T inf_le_left
  let i2 : opn T (U ⊓ V) ⟶ opn T V := opnLE T inf_le_right
  -- naturality of `S.g` and `S.f` along restrictions
  have ng : ∀ {A B : Y.Etale} (r : A ⟶ B) (x : S.X₂.obj.obj (op B)),
      (S.g.hom.app (op A)).hom ((S.X₂.obj.map r.op).hom x) = (S.X₃.obj.map r.op).hom ((S.g.hom.app (op B)).hom x) :=
    fun r x => by rw [← ModuleCat.comp_apply, NatTrans.naturality, ModuleCat.comp_apply]
  have nf : ∀ {A B : Y.Etale} (r : A ⟶ B) (x : S.X₁.obj.obj (op B)),
      (S.f.hom.app (op A)).hom ((S.X₁.obj.map r.op).hom x) = (S.X₂.obj.map r.op).hom ((S.f.hom.app (op B)).hom x) :=
    fun r x => by rw [← ModuleCat.comp_apply, NatTrans.naturality, ModuleCat.comp_apply]
  have mc : ∀ {A B C : Y.Etale} (r : A ⟶ B) (r' : B ⟶ C) (x : S.X₃.obj.obj (op C)),
      (S.X₃.obj.map r.op).hom ((S.X₃.obj.map r'.op).hom x) = (S.X₃.obj.map (r ≫ r').op).hom x :=
    fun r r' x => by rw [← ModuleCat.comp_apply, ← Functor.map_comp, ← op_comp]
  have hi1 : i1 ≫ opnι T U = opnι T (U ⊓ V) := opnLE_comp T _
  have hi2 : i2 ≫ opnι T V = opnι T (U ⊓ V) := opnLE_comp T _
  let d := (S.X₂.obj.map i1.op).hom a1 - (S.X₂.obj.map i2.op).hom a2
  have hd : (S.g.hom.app (op (opn T (U ⊓ V)))).hom d = 0 := by
    rw [map_sub, ng, ng, ha1, ha2, mc, mc, hi1, hi2, sub_self]
  obtain ⟨z, hz⟩ := sec_exact hS (opn T (U ⊓ V)) d hd
  obtain ⟨z1, hz1⟩ := ext_of_inj S.X₁ hF hG i1 (opnLE_injective T _) z
  let a1' := a1 - (S.f.hom.app (op (opn T U))).hom z1
  have hga1' : (S.g.hom.app (op (opn T U))).hom a1' = (S.X₃.obj.map (opnι T U).op).hom q := by
    rw [map_sub, sec_fg, sub_zero, ha1]
  have hres : (S.X₂.obj.map i1.op).hom a1' = (S.X₂.obj.map i2.op).hom a2 := by
    rw [map_sub, ← nf, hz1, hz]
    exact sub_sub_cancel _ _
  have mc2 : ∀ {A B C : Y.Etale} (r : A ⟶ B) (r' : B ⟶ C) (x : S.X₂.obj.obj (op C)),
      (S.X₂.obj.map (r ≫ r').op).hom x = (S.X₂.obj.map r.op).hom ((S.X₂.obj.map r'.op).hom x) :=
    fun r r' x => by rw [← ModuleCat.comp_apply, ← Functor.map_comp, ← op_comp]
  have hcov : ∀ p : T.left, (∃ w, (opnι T U).left w = p) ∨ ∃ v, (opnι T V).left v = p := fun p => by
    rcases hUV p with hp | hp
    · left
      have hm : p ∈ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact hp
      exact hm
    · right
      have hm : p ∈ Set.range V.ι := by rw [Scheme.Opens.range_ι]; exact hp
      exact hm
  obtain ⟨p, hp1, hp2⟩ := glue2 S.X₂ (opnι T U) (opnι T V) hcov a1' a2
    (fun _ u v huv => by rw [opnι_cancel T U u v huv])
    (fun _ u v huv => by
      obtain ⟨w, hw1, hw2⟩ := exists_factor T U V u v huv
      rw [← hw1, ← hw2, mc2, mc2, hres])
    (fun _ u v huv => by rw [opnι_cancel T V u v huv])
  refine ⟨p, eq_of_germs S.X₃ _ _ fun x a => ?_⟩
  rcases hUV (fpt x a) with hp | hp
  · obtain ⟨w, hw⟩ : fpt x a ∈ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact hp
    obtain ⟨b, hb, -⟩ := exists_lift_fib (opnι T U) x a w hw
    rw [← hb, ← germ_map, ← germ_map, ← ng, hp1, hga1']
  · obtain ⟨w, hw⟩ : fpt x a ∈ Set.range V.ι := by rw [Scheme.Opens.range_ι]; exact hp
    obtain ⟨b, hb, -⟩ := exists_lift_fib (opnι T V) x a w hw
    rw [← hb, ← germ_map, ← germ_map, ← ng, hp2, ha2]

end RamanujanPetersson.EtCompact.Cech

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtCompact Polynomial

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

variable (Λ : Type u) [CommRing Λ]

/-- **`(j^* F)_t ≅ F_(j t)`**, naturally in `F`. -/
def resStkIso (t : U) : res j Λ ⋙ (geomPtAt t).stalkF Λ ≅ (geomPtAt (j t)).stalkF Λ :=
  resStalkIso j Λ (geomPtAt t) ≪≫ ptIsoSheafFiber Λ (mapPtIso j t).symm

variable {Λ}

theorem isZero_res (F : EtSh Λ X) (t : U) (h : IsZero (stalk Λ F (j t))) :
    IsZero (stalk Λ ((res j Λ).obj F) t) :=
  h.of_iso ((resStkIso j Λ t).app F)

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

end Res

section Pt

end Pt

section Open

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

theorem mapPtIso_eq : StkTr.mapPtIso g y = GPtIso.ptIso (eO g y) := rfl

/-- `Ω_(g y) ≃ Ω_y`: the `IsSepClosure.equiv` of `eO`. -/
def sepO : SeparableClosure (X.residueField (g y)) ≃+* SeparableClosure (U.residueField y) :=
  letI : Algebra (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    (g.residueFieldMap y ≫ CommRingCat.ofHom (algebraMap (U.residueField y)
      (SeparableClosure (U.residueField y)))).hom.toAlgebra
  haveI : IsSepClosure (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    ⟨inferInstance, StkTr.sep_map g y⟩
  (IsSepClosure.equiv (X.residueField (g y)) (SeparableClosure (X.residueField (g y)))
    (SeparableClosure (U.residueField y))).toRingEquiv

variable (Λ : Type u) [CommRing Λ]

/-- **`(g^* F)_y ≅ F_(g y)`** from germs (`resFibIso`) and `mapPtIso`. -/
def resTrIso (F : EtSh Λ X) : stalk Λ ((res g Λ).obj F) y ≅ stalk Λ F (g y) :=
  resFibIso g (geomPtAt y) Λ F ≪≫ ((ptIsoSheafFiber Λ (StkTr.mapPtIso g y)).app F).symm

theorem resTrIso_hom (F : EtSh Λ X) : (resTrIso g y Λ F).hom =
    resFib g (geomPtAt y) Λ F ≫ (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv.app F := rfl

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

variable {V : (Spec (CommRingCat.of R)).Etale} {B : CommRingCat.{u}} (e : V.left ⟶ Spec B)

/-- `psi` as an `R`-algebra map, for the `R`-algebra structure `chi t` on `Ω_t`. -/
def psiAlg {B' : Type u} [CommRing B'] [Algebra R B'] {V : (Spec (CommRingCat.of R)).Etale}
    (e : V.left ⟶ Spec (CommRingCat.of B'))
    (he : e ≫ Spec.map (CommRingCat.ofHom (algebraMap R B')) = V.hom) (a : (geomPtAt t).point.fiber.obj V) :
    @AlgHom R B' (Om t) _ _ _ _ (chi t).hom.toAlgebra :=
  letI := (chi t).hom.toAlgebra
  { toRingHom := (psi t e a).hom
    commutes' := fun r => congrArg (fun f => f.hom r) (psi_comp t e _ he a) }

end Gen

section Closed

variable (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

include k ht in
theorem isAlgClosed_residue : IsAlgClosed ((Spec (CommRingCat.of A)).residueField t) :=
  IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective _ (base_bijective k A t ht))

include k ht in
/-- **`Ω_t` is algebraically closed** at a closed point. -/
theorem isAlgClosed_Om : IsAlgClosed (Om t) := by
  have := isAlgClosed_residue k A t ht
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective
    (algebraMap ((Spec (CommRingCat.of A)).residueField t) (Om t))
    ⟨(algebraMap ((Spec (CommRingCat.of A)).residueField t) (Om t)).injective, sepClosure_surjective _⟩)

include k ht in
/-- **`chi t : A → Ω_t` is onto** at a closed point. -/
theorem chi_surjective : Function.Surjective (chi t).hom := by
  have := isAlgClosed_residue k A t ht
  intro z
  obtain ⟨c, rfl⟩ := sepClosure_surjective _ z
  obtain ⟨a, rfl⟩ := (base_bijective k A t ht).2 c
  refine ⟨algebraMap k A a, ?_⟩
  rw [chi_eq]
  rfl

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

/-- HEADLINE (C1, existence): a simple root modulo `𝔓` of a monic `f` lifts to a root in `B`. -/
theorem exists_root_lift [IsSepClosed Ω] (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]
    {f : A[X]} (hf : f.Monic) (c : integralClosure A Ω) (hc : aeval c f ∈ 𝔓)
    (hc' : aeval c (derivative f) ∉ 𝔓) :
    ∃ a : integralClosure A Ω, aeval a f = 0 ∧ a - c ∈ 𝔓 := by
  classical
  let ι : Ω →ₐ[A] AlgebraicClosure Ω := IsScalarTower.toAlgHom A Ω (AlgebraicClosure Ω)
  have hιinj : Function.Injective ι := (ι : Ω →+* AlgebraicClosure Ω).injective
  let φ : integralClosure A Ω →ₐ[A] integralClosure A (AlgebraicClosure Ω) :=
    (ι.comp (integralClosure A Ω).val).codRestrict (integralClosure A (AlgebraicClosure Ω))
      (fun b => mem_ic ((ic_isIntegral b).map ι))
  have hφ : ∀ b, ((φ b : integralClosure A (AlgebraicClosure Ω)) : AlgebraicClosure Ω) =
      ι (b : Ω) := fun _ => rfl
  letI : Algebra (integralClosure A Ω) (integralClosure A (AlgebraicClosure Ω)) :=
    φ.toRingHom.toAlgebra
  haveI : IsScalarTower A (integralClosure A Ω) (integralClosure A (AlgebraicClosure Ω)) :=
    IsScalarTower.of_algebraMap_eq (fun a => (φ.commutes a).symm)
  haveI : Algebra.IsIntegral (integralClosure A Ω) (integralClosure A (AlgebraicClosure Ω)) :=
    ⟨fun x => (integralClosure.isIntegral x).tower_top⟩
  have hker : RingHom.ker (algebraMap (integralClosure A Ω)
      (integralClosure A (AlgebraicClosure Ω))) ≤ 𝔓 := by
    intro x hx
    have hx' : φ x = 0 := hx
    have h1 : ι (x : Ω) = 0 := by rw [← hφ, hx']; rfl
    have hx0 : x = 0 := Subtype.ext ((map_eq_zero_iff ι hιinj).mp h1)
    rw [hx0]
    exact 𝔓.zero_mem
  obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain 𝔓 hker
  -- roots of `f` in the algebraic closure
  set p : (AlgebraicClosure Ω)[X] := f.map (algebraMap A (AlgebraicClosure Ω)) with hp
  have hpm : p.Monic := hf.map _
  have hprod : (p.roots.map fun a => X - Polynomial.C a).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpm IsAlgClosed.card_roots_eq_natDegree
  have hroot : ∀ r ∈ p.roots, aeval r f = 0 := fun r hr => by
    have h := (mem_roots hpm.ne_zero).mp hr
    rwa [IsRoot, hp, eval_map_algebraMap] at h
  have hint : ∀ r ∈ p.roots, r ∈ integralClosure A (AlgebraicClosure Ω) := fun r hr =>
    mem_ic (isIntegral_of_root hf (hroot r hr))
  have heval : aeval (ι c) f = (p.roots.map fun r => ι c - r).prod := by
    rw [← eval_map_algebraMap, ← hp]
    conv_lhs => rw [← hprod]
    rw [eval_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl (fun r _ => ?_))
    simp
  let s : Multiset (integralClosure A (AlgebraicClosure Ω)) :=
    p.roots.attach.map (fun r => ⟨ι c - r.1, Subalgebra.sub_mem _ (φ c).2 (hint r.1 r.2)⟩)
  have hs : s.prod = φ (aeval c f) := by
    apply Subtype.ext
    rw [hφ, coe_aeval, ← aeval_algHom_apply, heval]
    rw [show ((s.prod : integralClosure A (AlgebraicClosure Ω)) : AlgebraicClosure Ω) =
        (s.map (integralClosure A (AlgebraicClosure Ω)).val).prod from
        map_multiset_prod (integralClosure A (AlgebraicClosure Ω)).val s]
    rw [Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.attach_map_val' p.roots (fun r => ι c - r))
  have hsQ : s.prod ∈ Q := by
    rw [hs]
    have : aeval c f ∈ Q.comap (algebraMap (integralClosure A Ω)
        (integralClosure A (AlgebraicClosure Ω))) := hQc ▸ hc
    exact this
  obtain ⟨y, hy, hyQ⟩ := (hQ.multiset_prod_mem_iff_exists_mem s).mp hsQ
  obtain ⟨⟨r, hr⟩, -, rfl⟩ := Multiset.mem_map.mp hy
  let rr : integralClosure A (AlgebraicClosure Ω) := ⟨r, hint r hr⟩
  have hcr : φ c - rr ∈ Q := hyQ
  -- the derivative at `rr` is outside `Q`
  have hdc : φ (aeval c (derivative f)) ∉ Q := fun h => hc' (by
    have : aeval c (derivative f) ∈ Q.comap (algebraMap (integralClosure A Ω)
        (integralClosure A (AlgebraicClosure Ω))) := h
    rwa [hQc] at this)
  have hdr : aeval rr (derivative f) ∉ Q := by
    intro h
    apply hdc
    rw [← aeval_algHom_apply]
    have hdiv := Polynomial.sub_dvd_eval_sub (φ c) rr
      ((derivative f).map (algebraMap A (integralClosure A (AlgebraicClosure Ω))))
    rw [eval_map_algebraMap, eval_map_algebraMap] at hdiv
    have h2 : aeval (φ c) (derivative f) - aeval rr (derivative f) ∈ Q :=
      Q.mem_of_dvd hdiv hcr
    have h3 := Q.add_mem h2 h
    rwa [sub_add_cancel] at h3
  have hdr' : aeval r (derivative f) ≠ 0 := by
    intro h0
    apply hdr
    have : aeval rr (derivative f) = 0 := by
      apply Subtype.ext
      rw [coe_aeval]
      exact h0
    rw [this]
    exact Q.zero_mem
  -- `r` is a simple root, hence comes from `Ω`
  have hmem : r ∈ (algebraMap Ω (AlgebraicClosure Ω)).range := by
    refine mem_range_of_simple_root (g := f.map (algebraMap A Ω)) ?_ ?_
    · rw [aeval_map_algebraMap]; exact hroot r hr
    · rw [derivative_map, aeval_map_algebraMap]; exact hdr'
  obtain ⟨a0, ha0⟩ := hmem
  have hιa0 : ι a0 = r := ha0
  have ha0f : aeval a0 f = 0 := by
    apply hιinj
    rw [map_zero, ← aeval_algHom_apply, hιa0]
    exact hroot r hr
  refine ⟨⟨a0, mem_ic (isIntegral_of_root hf ha0f)⟩, ?_, ?_⟩
  · apply Subtype.ext
    rw [coe_aeval]
    exact ha0f
  · have hrr : φ ⟨a0, mem_ic (isIntegral_of_root hf ha0f)⟩ = rr :=
      Subtype.ext hιa0
    have : (⟨a0, mem_ic (isIntegral_of_root hf ha0f)⟩ - c :
        integralClosure A Ω) ∈ Q.comap (algebraMap (integralClosure A Ω)
          (integralClosure A (AlgebraicClosure Ω))) := by
      show φ (_ - c) ∈ Q
      rw [map_sub, hrr, ← neg_sub]
      exact Q.neg_mem_iff.mpr hcr
    rwa [hQc] at this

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

/-- HEADLINE (C2a, decomposition = inertia): when `A → B ⧸ 𝔓` is onto, an automorphism preserving `𝔓` acts
trivially modulo `𝔓`. -/
theorem galB_sub_mem (hs : Function.Surjective (algebraMap A (integralClosure A Ω ⧸ 𝔓)))
    (σ : Ω ≃ₐ[A] Ω) (hσ : ∀ b, b ∈ 𝔓 → galB σ b ∈ 𝔓) (b : integralClosure A Ω) :
    galB σ b - b ∈ 𝔓 := by
  obtain ⟨a, ha⟩ := exists_sub_mem 𝔓 hs b
  have h1 : galB σ b - b = galB σ (b - algebraMap A (integralClosure A Ω) a) -
      (b - algebraMap A (integralClosure A Ω) a) := by
    rw [map_sub, AlgHom.commutes]; ring
  rw [h1]
  exact 𝔓.sub_mem (hσ _ ha) ha

end RamanujanPetersson.EtCompact.SpecLift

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

theorem eS_inv_left : (eS A).inv.left =
    Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) := rfl

theorem sepE_algebraMap (r : (Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) :
    sepE A (algebraMap _ (SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))) r) =
      algebraMap (κ0 A) (SeparableClosure (κ0 A)) ((ptResidueIso (GenBr.genPt A)).hom.hom r) :=
  letI : Algebra ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) (SeparableClosure (κ0 A)) :=
    ((ptResidueIso (GenBr.genPt A)).hom ≫
      CommRingCat.ofHom (algebraMap (κ0 A) (SeparableClosure (κ0 A)))).hom.toAlgebra
  haveI : IsSepClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) (SeparableClosure (κ0 A)) :=
    ⟨inferInstance, sep_gen A⟩
  (IsSepClosure.equiv ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))
    (SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))
      (SeparableClosure (κ0 A))).commutes r

/-- `σ ∈ Gal(Ω_η/κ(η))` transported to `Ω_genS` along `sepE`. -/
def conjR (σ : Gal (GenBr.genPt A)) : SeparableClosure (κ0 A) ≃+* SeparableClosure (κ0 A) :=
  (sepE A).symm.trans (σ.toRingEquiv.trans (sepE A))

theorem conjR_apply (σ : Gal (GenBr.genPt A)) (x : SeparableClosure (κ0 A)) :
    conjR A σ x = sepE A (σ ((sepE A).symm x)) := rfl

end Conj

section Stab

end Stab

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SpInj =====
section

/-!
# S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective

`j : U ⟶ Spec A` an open immersion (`U` nonempty), `G` a locally constant sheaf on `U`.

* `openPtIso j u0 : (geomPtAt (j u0)).point ≅ comapPt j (geomPtAt u0)` (residue fields agree along `j`).
* **`push_eq_zero`**: a section of `j_* G` over `W` whose germs at all lifts of `geomPtAt (j u0)` vanish is zero
  (`u0` generic in `U`): through `pushFib` these are germs of `G` at lifts of `geomPtAt u0`, then
  `GenUniq.eq_zero_of_germ`.
* `exists_gen_open`: the generic point of `Spec A` is `j u0` for a generic point `u0` of `U`.
* `exists_chart_lift` (chart with one generic prime + lifted fibre point), `spEta_nat` (naturality of `spEta` on
  fibre points), `germ_spEta_restr`, `restr_zero_of_uniq`, `exists_restr_zero`.
* **`spEta_injective`**: a germ `y` at `(W, a)` with zero specialized germ: shrink `W` to a chart with one generic
  point (`Chart.exists_chart`); all lifts of `η̄` through it are one `Gal(η)`-orbit (`exists_galAct_eq_of_pt`), so all
  generic germs vanish (`Trans.galRep_germ`), so `y = 0` there (`push_eq_zero`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GPtIso

section Push

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u0 : U)

/-- **The two geometric points at `j u0`**: `geomPtAt (j u0) ≅ comapPt j (geomPtAt u0)`. -/
def openPtIso : (geomPtAt (j u0)).point ≅ comapPt j (geomPtAt u0) :=
  (ptIso (overIsoGeomPtAt (j u0) ((geomPtAt u0).map j) _ (pt_map_open j u0) (sep_open j u0))).symm ≪≫
    comapPtIso j (geomPtAt u0)

variable {Λ : Type u} [CommRing Λ]

/-- **Generic germs detect zero in `j_* G`** for `G` locally constant and `u0` generic in `U`. -/
theorem push_eq_zero (hgen : ∀ O : Set U, IsOpen O → O.Nonempty → u0 ∈ O) {G : EtSh Λ U} (hG : IsLocConst Λ G)
    (W : X.Etale) (y : ((push j Λ).obj G).obj.obj (op W))
    (h : ∀ b : (geomPtAt (j u0)).point.fiber.obj W,
      ((geomPtAt (j u0)).point.toPresheafFiber W b ((push j Λ).obj G).obj).hom y = 0) : y = 0 := by
  refine GenUniq.eq_zero_of_germ u0 hgen hG ((etPull j).obj W) y fun a => ?_
  let a' : (comapPt j (geomPtAt u0)).fiber.obj W := a
  let e := openPtIso j u0
  have hb : e.inv.hom.app W (e.hom.hom.app W a') = a' := by
    have h0 : (e.inv ≫ e.hom).hom.app W a' = a' := by
      rw [e.inv_hom_id]
      try rfl
    exact h0
  have h2 : (geomPtAt (j u0)).point.toPresheafFiber W (e.hom.hom.app W a') ((push j Λ).obj G).obj ≫
      (GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) e.inv).app ((push j Λ).obj G).obj =
      (comapPt j (geomPtAt u0)).toPresheafFiber W a' ((push j Λ).obj G).obj := by
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc, hb]
  have h3 : ((comapPt j (geomPtAt u0)).toPresheafFiber W a' ((push j Λ).obj G).obj).hom y = 0 :=
    (congrArg (fun φ => φ.hom y) h2).symm.trans
      ((congrArg ((GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) e.inv).app
        ((push j Λ).obj G).obj).hom (h (e.hom.hom.app W a'))).trans (map_zero _))
  have h1 := congrArg (fun φ => φ.hom y) (germ_pushFib Λ j (geomPtAt u0) G W a')
  exact h1.symm.trans ((congrArg (pushFib Λ j (geomPtAt u0) G).hom h3).trans (map_zero _))

end Push

section Orbit

end Orbit

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_PushSec =====
section

/-!
# S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)

`j : U ⟶ X` an open immersion, `u0` generic in `U`, `G` locally constant on `U` with charts at `u0`.

* `pushTr`: the transport `(j_* G)_{x̄} → G_{ū₀}` (`x = j u0`) through `openPtIso j u0`; `pushTr_germ`.
* **`exists_push_sec`**: if every lift of `x̄` shrinks to an etale `W₂` with at most one point over `x`, then for a lift
  `b` of `x̄` to `W` and `m ∈ (j_* G)_{x̄}` fixed by the stabilizer of `b` there is a section of `j_* G` over `W` with
  germ `m` at `b`. No comparison of `Gal(u0)` with `Gal(x)` is needed: a `Gal(u0)`-element fixing the transported `b`
  is matched by a `Gal(x)`-element through the one-point chart, and the final germ identity is checked on `U`.
* `hChart_open`: lisse sheaves on an open of `Spec A` have charts at the generic point (`ChartSch.hChart` with `j`).
* **`fixed_mem_range`** (C4): for `G` lisse on `U ⊆ Spec A`, every `m ∈ (j_* G)_η̄` fixed by `II A t` is the
  specialization of a germ at `t̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.Cech

universe u

section Push

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u0 : U) (G : EtSh Λ U)

/-- The transport `(j_* G)_{x̄} → G_{ū₀}` at `x = j u0`. -/
def pushTr (v : stalk Λ ((push j Λ).obj G) (j u0)) : stalk Λ G u0 :=
  (pushFib Λ j (geomPtAt u0) G).hom
    (((GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) (openPtIso j u0).inv).app
      ((push j Λ).obj G).obj).hom v)

theorem eInv_hom (W : X.Etale) (a : (comapPt j (geomPtAt u0)).fiber.obj W) :
    (openPtIso j u0).inv.hom.app W ((openPtIso j u0).hom.hom.app W a) = a := by
  have h0 : ((openPtIso j u0).inv ≫ (openPtIso j u0).hom).hom.app W a = a := by
    rw [Iso.inv_hom_id]
    try rfl
  exact h0

theorem eHom_inv (W : X.Etale) (b : (geomPtAt (j u0)).point.fiber.obj W) :
    (openPtIso j u0).hom.hom.app W ((openPtIso j u0).inv.hom.app W b) = b := by
  have h0 : ((openPtIso j u0).hom ≫ (openPtIso j u0).inv).hom.app W b = b := by
    rw [Iso.hom_inv_id]
    try rfl
  exact h0

theorem eHom_nat {W W' : X.Etale} (g : W' ⟶ W) (a : (comapPt j (geomPtAt u0)).fiber.obj W') :
    (geomPtAt (j u0)).point.fiber.map g ((openPtIso j u0).hom.hom.app W' a) =
      (openPtIso j u0).hom.hom.app W ((comapPt j (geomPtAt u0)).fiber.map g a) := by
  have h := ConcreteCategory.congr_hom ((openPtIso j u0).hom.hom.naturality g) a
  simp only [CategoryTheory.comp_apply] at h
  exact h.symm

end Push

section Spec

end Spec

end RamanujanPetersson.EtCompact.RelFull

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

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i]
  (Λ : Type u) [CommRing Λ] (G : EtSh Λ Y) (η : U')

/-- **`(j'_* i^* G)_{j' η} ≅ G_{i η}`**: `resTrIso` for `j'`, the counit of `res j' ⊣ j'_*`, `resTrIso` for `i`. -/
def chainIso : stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) (j' η) ≅ stalk Λ G (i η) :=
  (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).symm ≪≫
    ((geomPtAt η).stalkF Λ).mapIso ((asIso (resAdj j' Λ).counit).app ((res i Λ).obj G)) ≪≫
    resTrIso i η Λ G

end Chain

section Gen

variable (B : Type) [CommRing B] [IsDomain B]

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

/-- **Both generic points come from one point of `U'`.** -/
theorem exists_gen [Nonempty U'] : ∃ η : U', j' η = GenBr.genPt A0 ∧ i η = GenBr.genPt A := by
  obtain ⟨η, hη⟩ := genPt_mem A0 _ j'.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  refine ⟨η, hη, ?_⟩
  have h1 : i η ⤳ GenBr.genPt A :=
    specializes_iff_forall_open.2 fun O hO hy => mem_open_of_gen A0 A j' i η hη O hO ⟨_, hy⟩
  have h2 : GenBr.genPt A ⤳ i η := by
    rw [GenBr.genPt_eq]
    exact (genericPoint_spec _).specializes trivial
  exact (h1.antisymm h2).eq

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_PushStk =====
section

/-!
# S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`

* **`pushStkIso j u F : (j_* F)_{j u} ≅ F_u`** for an open immersion `j` (`resTrIso⁻¹` and the counit iso),
  `pushStkIso_hom`, **`pushStkIso_natural`**;
* `isClosed_of_not_mem_range`: for a nonempty open `j : Spec A ⟶ P¹`, every point off the image is closed.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.PushStk

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

section Gen

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u : U)

/-- **(T3) `(j_* F)_{j u} ≅ F_u`** for an open immersion `j`. -/
def pushStkIso (F : EtSh Λ U) : stalk Λ ((push j Λ).obj F) (j u) ≅ stalk Λ F u :=
  (resTrIso j u Λ ((push j Λ).obj F)).symm ≪≫ ((geomPtAt u).stalkF Λ).mapIso ((asIso (resAdj j Λ).counit).app F)

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.PushStk

end

end

-- ===== S4.Def_RP_EtCompact_BdSeq =====
section

/-!
# S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`

For an open immersion `j : U ⟶ X` and `G` on `U`:
* `cnt j G : j_! j^* j_* G ⟶ j_* G` (the counit; mono), `bdQ j G` its cokernel, **`bd_shortExact`**;
* `lshIso j G : j_! G ≅ j_! j^* j_* G`; the long exact sequence maps `cmp` (`H^n(j_! G) → H^n(j_* G)`) and
  `toQ`; elementwise exactness **`bd_exact₂`**, `toQ_cmp`, **`cmp_exact`**.

The boundary map `bdδ` and the other exactness statements are in `Def_RP_EtCompact_BdLes`, the injectivity and
surjectivity of `cmp` and `H^0(X, j_* G) ≃ H^0(U, G)` in `Def_RP_EtCompact_BdCmp`, the `P¹` part in
`Def_RP_EtCompact_BdP1`. (Split for compile time: every declaration mentioning `H` costs the kernel ≥ 2 s.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- `j_! G ≅ j_! j^* j_* G`. -/
def lshIso (G : EtSh Λ U) : (lsh j Λ).obj G ≅ (lsh j Λ).obj ((res j Λ).obj ((push j Λ).obj G)) :=
  (lsh j Λ).mapIso ((asIso (resAdj j Λ).counit).app G).symm

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtCompact_PtSec =====
section

/-!
# S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points

`Y` locally noetherian and quasi-compact, `S` a finite set of closed points with trivial `Gal`, `Q` with zero stalks
off `S`:
* `h0Pt Q S : H^0(Y, Q) → ∏_{s ∈ S} Q_s̄` (the stalk values `α_s̄(1)`); `h0Pt_injective`;
* `sc_homEquiv`: `c(1)` over the terminal object is the adjunct of `c`; `h0Eval_ofSec`: the map attached to a global
  section `q` has stalk value the germ of `q`;
* **`h0Pt_surjective`** (sections with prescribed germs, `Cech.exists_ux_eq`), **`h0PtEquiv`**;
* on `P¹`: **`P1.h0BdEquiv`**: `H^0(P¹, Q) ≃ ∏_{s ∉ U} Q_s̄` for the boundary sheaf `Q = coker(j_! G → j_* G)` of a
  nonempty open `j : U ⟶ P¹` with finite complement `S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PtSec

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact Cech Supp

universe u

end RamanujanPetersson.EtCompact.PtSec

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq PtSec

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

instance P1.compactSpace : CompactSpace (P1 k) := QuasiCompact.compactSpace_of_compactSpace (P1.toSpecK k)

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtPBC_A_O2Fl =====
section

/-!
# S4-EtPBC-A, O2 (MV route), Fl: free sheaves are extensions by zero

For an etale `e : U ⟶ X` and `V : U.Etale`:
* `res e` is additive and exact (left and right adjoint);
* **`lshFreeIso`**: `Λ[e ∘ V] ≅ e_! Λ[V]`.
For `W : P.Etale`:
* **`freeLshIso`**: `Λ[W] ≅ e_! Λ_W` (`e = W.hom`);
* **`extFree`**: `Ext_P(Λ[W], F) ≃ H(W, F|_W)`, with `extFree_comp_mk₀` (natural in `F`) and `ext_free_eq_zero`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC.EtMV

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.GenAlg

universe u

variable {Λ : Type u} [CommRing Λ]

section Free

variable {U X : Scheme.{u}} (e : U ⟶ X) [Etale e]

instance res_preservesFiniteLimits' : PreservesFiniteLimits (res e Λ) := inferInstance

end Free

section GenFl

universe w₁ v₁ u₁ v₂ u₂

end GenFl

section Obj

end Obj

end RamanujanPetersson.EtPBC.EtMV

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

variable (Q : Ideal (integralClosure A Ω))

variable {Q}

theorem QL_ne_bot (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
    (L : FiniteGaloisIntermediateField K Ω) : QL Q L ≠ ⊥ := by
  intro h
  apply h0
  rw [← QL_under Q L, h, ← RingHom.ker_eq_comap_bot,
    (RingHom.injective_iff_ker_eq_bot _).1 (algebraMap_SL_injective L)]

end Fin

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtCompact_ParPush =====
section

/-!
# S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`

* `adj_tri`, `map_zero_of` (generic), `unitPush j : Λ_X ⟶ j_* Λ_U`, `cu j F : j^* j_* F ⟶ F`, `push_shortExact`;
* **`resPush_unitPush`**: `resPush` of `[Λ_X → j_* Λ_U] ∘ [j_* S]` is `[S]`.

(Split from `ParExt` on 2026-11-20: the kernel check of the combined file was over the per-file budget.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.ParExt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr

section Gen

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- `Λ_X → j_* Λ_U`. -/
def unitPush : unitSh Λ X ⟶ (push j Λ).obj (unitSh Λ U) :=
  (resAdj j Λ).unit.app (unitSh Λ X) ≫ (push j Λ).map (resUnitIsoOf (Λ := Λ) j).hom

end Gen

end RamanujanPetersson.EtCompact.ParExt

end

end

-- ===== S4.Def_RP_EtH2W_Gen =====
section

/-!
# S4-EtH2-W (c): stalks of `j_*` at points of the open

`j : Y ⟶ X` an open immersion, `u0 : Y`.
* **`pushGenIso j u0 F : (j_* F)_{j u0} ≅ F_{u0}`** (`resTrIso`, counit of `res j ⊣ j_*`), natural in `F`
  (`pushGenIso_natural`) and Galois equivariant along `galTr` (`pushGenIso_galRep`);
* `isIso_stalk_unitPush`: `Λ_X → j_* Λ_Y` is an isomorphism on the stalk at `j u0`;
* `isOpen_ker_galRep_of_finite`: a finite stalk has an open Galois kernel.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

variable {Λ : Type u} [CommRing Λ] {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (u0 : Y)

/-- **`(j_* F)_{j u0} ≅ F_{u0}`** for an open immersion `j`. -/
def pushGenIso (F : EtSh Λ Y) : stalk Λ ((push j Λ).obj F) (j u0) ≅ stalk Λ F u0 :=
  (resTrIso j u0 Λ ((push j Λ).obj F)).symm ≪≫
    ((geomPtAt u0).stalkF Λ).mapIso ((asIso (resAdj j Λ).counit).app F)

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtPBC_A_O2E1 =====
section

/-!
# S4-EtPBC-A, O2 C-plan S4a: rings of finite type and unramified over a Dedekind domain

`A` Dedekind, `B` of finite type and formally unramified over `A` (e.g. etale).
* **`maximalIdeal_eq_map`**: at a prime `q` over a maximal `p`, `𝔪(B_q) = p B_q` (Mathlib's proof for finite `B`,
  with the Artinian fibre from `FormallyUnramified.finite_of_free`);
* **`isDedekindDomain_of_unramified`**: a domain `B` (with `A ↪ B`) is a Dedekind domain (incomparability from
  `Algebra.QuasiFinite.eq_of_le_of_under_eq` instead of integrality);
* **`isDomain_atPrime`**: if `B` is flat and `q` lies over `(π) ≠ 0`, then `B_q` is a domain (`𝔪 = (π)`, `π` regular,
  Krull intersection);
* **`exists_away_isDomain`**: if `B` is noetherian and `B_q` is a domain, some `B_g` (`g ∉ q`) is a domain;
* **`span_eq_of_unique`**: if `q` is the only maximal ideal containing `π`, then `π B = q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.EtPBC.EtDed

open IsLocalRing

section Max

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Algebra.EssFiniteType A B]
  [Algebra.FormallyUnramified A B]

/-- `𝔪(B_q) = (π)` when `q` lies over `(π)` maximal. -/
theorem maximalIdeal_eq_span (q : Ideal B) [q.IsPrime] (π : A) (hπ : q.under A = Ideal.span {π})
    (hp : (q.under A).IsMaximal) :
    maximalIdeal (Localization.AtPrime q) =
      Ideal.span {algebraMap B (Localization.AtPrime q) (algebraMap A B π)} := by
  rw [maximalIdeal_eq_map A B q hp, hπ, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]

end Max

section Ded

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [IsDedekindDomain A] [IsDomain B]
  [Algebra.FiniteType A B] [Algebra.FormallyUnramified A B]

theorem isDVR_of_ne_bot (hinj : Function.Injective (algebraMap A B)) (q : Ideal B) [hqp : q.IsPrime]
    (hq : q ≠ ⊥) : IsDiscreteValuationRing (Localization.AtPrime q) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let q' := IsLocalRing.maximalIdeal (Localization.AtPrime q)
  suffices q'.IsPrincipal from ((IsDiscreteValuationRing.TFAE (Localization.AtPrime q)
    (IsLocalization.AtPrime.not_isField B hq (Localization.AtPrime q))).out 4 0).mp this
  let p := q.under A
  let := Localization.AtPrime.algebraOfLiesOver p q
  have hpm : p.IsMaximal := (hqp.under A).isMaximal (under_ne_bot A B hinj q hq)
  have e := maximalIdeal_eq_map A B q hpm
  show (maximalIdeal (Localization.AtPrime q)).IsPrincipal
  rw [e, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
    IsScalarTower.algebraMap_eq A (Localization.AtPrime p) (Localization.AtPrime q), ← Ideal.map_map]
  infer_instance

end Ded

section Dom

end Dom

section Loc

end Loc

section Away

end Away

section Span

end Span

end RamanujanPetersson.EtPBC.EtDed


end

-- ===== S4.Def_RP_EtCompact_BdP1 =====
section

/-!
# S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`

For a nonempty open `j : U ⟶ P¹` (`k = k̄`): `P1.genPt_mem_range`, `P1.isZero_bdQ` (the boundary sheaf
`Q = coker (j_! G → j_* G)` has zero generic stalk), **`P1.bdQ_acyclic`** (`H^(m+1)(P¹, Q) = 0`), the
compactification **`P1.cptOf j`** (`Z = P = P¹`) and **`P1.hcLshEquiv`**: `H^n_c(U, G) ≃ H^n(P¹, j_! G)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable {k} {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j]

/-- The compactification `U ⊆ P¹ → Spec k` (`Z = P = P¹`, `i = 𝟙`). -/
def P1.cptOf : Cpt (j ≫ P1.toSpecK k) where
  P := P1 k
  Z := P1 k
  j := j
  i := 𝟙 _
  fbar := P1.toSpecK k
  isOpenImmersion_j := inferInstance
  isClosedImmersion_i := inferInstance
  isProper_fbar := inferInstance
  comm := by rw [Category.id_comp]

end RamanujanPetersson.EtCompact.CurveHn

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

theorem eT_coe (x : integralClosure A Ω) : ((eT x : integralClosure B Ω) : Ω) = x := rfl

end RamanujanPetersson.EtH2W.IFld

end

end

-- ===== S4.Def_RP_EtPi1Geo_Ker =====
section

/-!
# S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`

* `chi_eq_zero_iff`: the ring map `chi t : R → Ω_t` of the geometric point at `t` has kernel `t`.
* `algebraMap_mem_chartPrime`: `a ∈ p1Pt s ⟹ a ∈ P_s` (`Inert.chartPrime`, the prime of the pro-chart).
* `algebraMap_notMem_chartPrime_inf`: at `s = ∞`, a polynomial with `P(0) ≠ 0` is not in `P_∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.InGal Polynomial

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

section Rho

variable {R : Type} [CommRing R] (t : Spec (CommRingCat.of R))

theorem chi_eq_zero_iff (a : R) : (chi t).hom a = 0 ↔ a ∈ t.asIdeal := by
  have hp : t.asIdeal.IsPrime := PrimeSpectrum.isPrime t
  have e : rho t = CommRingCat.ofHom (algebraMap R t.asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso (CommRingCat.of R) t).inv := by
    apply Spec.map_injective
    rw [rho, Spec.map_preimage, Spec.map_comp, Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  have key : (chi t).hom a = algebraMap _ (Om t) ((Scheme.Spec.residueFieldIso (CommRingCat.of R) t).inv.hom
      (algebraMap R t.asIdeal.ResidueField a)) := by
    have k1 := congrArg (fun f => CommRingCat.Hom.hom f a) (chi_eq t)
    rw [e] at k1
    exact k1
  exact (Iff.of_eq (congrArg (· = 0) key)).trans (((map_eq_zero_iff _ (RingHom.injective _)).trans
    (map_eq_zero_iff _ (RingHom.injective _))).trans Ideal.algebraMap_residueField_eq_zero)

end Rho

section Chart

end Chart

end RamanujanPetersson.EtPi1Geo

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

end Cnj

section Pw

end Pw

section Base

open Polynomial

variable (k : Type) [Field k] [IsAlgClosed k]

variable {k} in
theorem h0_of_over {t : Spec (CommRingCat.of k[X])} (ht : IsClosed ({t} : Set (Spec (CommRingCat.of k[X]))))
    {Q : Ideal (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)}
    (hQt : Q.comap (algebraMap k[X] (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) = t.asIdeal) :
    Q.comap (algebraMap k[X] (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) ≠ ⊥ := by
  rw [hQt]
  exact asIdeal_ne_bot_of_closed k t ht

end Base

end RamanujanPetersson.AbsWild

end

end


