-- Prove2me | Definitions.hex_1d.hex_56.Def_RPLib_FX_EtH2W_008
-- name    : RPLib_FX_EtH2W_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:16:51.128235+00:00
-- url     : https://prove2.me/theorems/1d563546-f709-59d4-a89e-11d1b08d3c38
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 008
-- statement:
--   File 008 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Lsh`: S4-EtSheaves, part 12: extension by zero `j_!`
--   * `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
--   * `S4.Def_RP_EtSheaves_HomLoc`: S4-EtSheaves, part 10: the internal Hom is local
--   * `S4.Def_RP_EtSheaves_LshFF`: S4-EtSheaves, part 13: `j_!` is fully faithful for a monomorphism `j`
--   * `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
--   * `S4.Def_RP_EtSheaves_LiftFull`: S4-EtSheaves, part 16: base change along a closed immersion is locally full
--   * `S4.Def_RP_EtSheaves_CutSet`: S4-EtSheaves, part 21: `F_S` for a subset `S`
--   * `S4.Def_RP_EtCompact_CutMap`: S4-EtCompact, part 4: maps between cut sheaves
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtCompact_A1Hc`: S4-EtCompact, part 29: `H^*_c(A^1, Λ)` inside `P^1` (O8a, file 3)
--   * `S4.Def_RP_EtCompact_Glue`: S4-EtCompact, part 31: gluing along a Zariski cover; endomorphisms of `Λ_X` (O8b, file 1)
--   * `S4.Def_RP_EtCompact_P1Cover`: S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)
--   * `S4.Def_RP_EtCompact_StkTr`: S4-EtCompact, E2 (O7b): stalks along an open immersion
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_DecInst`: S4-EtCompact (b2) C4b: a separating element for `PP A t` and an `II`-fixed generic germ
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_EtPBC_A_O2E1`: S4-EtPBC-A, O2 C-plan S4a: rings of finite type and unramified over a Dedekind domain
--   * `S4.Def_RP_EtPBC_A_O2N1a`: S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`
--   * `S4.Def_RP_EtH2W_Tr`: S4-EtH2-W (a): germs over an etale neighbourhood are transported global germs
--   * `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
--   * `S4.Def_RP_EtH2W_IThm`: S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_61.hex_62.Def_RPLib_FX_EtH2W_006
import Definitions.hex_a1.hex_3a.Def_RPLib_FX_EtH2W_007

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 008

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
* `S4.Def_RP_EtSheaves_HomLoc`: S4-EtSheaves, part 10: the internal Hom is local
* `S4.Def_RP_EtSheaves_LshFF`: S4-EtSheaves, part 13: `j_!` is fully faithful for a monomorphism `j`
* `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
* `S4.Def_RP_EtSheaves_LiftFull`: S4-EtSheaves, part 16: base change along a closed immersion is locally full
* `S4.Def_RP_EtSheaves_CutSet`: S4-EtSheaves, part 21: `F_S` for a subset `S`
* `S4.Def_RP_EtCompact_CutMap`: S4-EtCompact, part 4: maps between cut sheaves
* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtCompact_A1Hc`: S4-EtCompact, part 29: `H^*_c(A^1, Λ)` inside `P^1` (O8a, file 3)
* `S4.Def_RP_EtCompact_Glue`: S4-EtCompact, part 31: gluing along a Zariski cover; endomorphisms of `Λ_X` (O8b, file 1)
* `S4.Def_RP_EtCompact_P1Cover`: S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)
* `S4.Def_RP_EtCompact_StkTr`: S4-EtCompact, E2 (O7b): stalks along an open immersion
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_DecInst`: S4-EtCompact (b2) C4b: a separating element for `PP A t` and an `II`-fixed generic germ
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_EtPBC_A_O2E1`: S4-EtPBC-A, O2 C-plan S4a: rings of finite type and unramified over a Dedekind domain
* `S4.Def_RP_EtPBC_A_O2N1a`: S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`
* `S4.Def_RP_EtH2W_Tr`: S4-EtH2-W (a): germs over an etale neighbourhood are transported global germs
* `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
* `S4.Def_RP_EtH2W_IThm`: S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart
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

end Lsh

section Stalks

/-- `t` and `lshPt j t` are isomorphic points. -/
def lshPtIso [Mono j] (t : GeomPt U) : t.point ≅ lshPt j t where
  hom := ⟨(lshFiberIso j t).inv⟩
  inv := ⟨(lshFiberIso j t).hom⟩
  hom_inv_id := by ext : 1; exact (lshFiberIso j t).hom_inv_id
  inv_hom_id := by ext : 1; exact (lshFiberIso j t).inv_hom_id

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

variable {Λ : Type u} [CommRing Λ] (F G : EtSh Λ X)

set_option backward.isDefEq.respectTransparency false in
/-- `HomOver F G V ≃ Hom(F|_V, G|_V)`, morphisms of etale sheaves on `V.left`. -/
def homOverEquiv (V : X.Etale) :
    HomOver F G V ≃ ((res V.hom Λ).obj F ⟶ (res V.hom Λ).obj G) :=
  (presheafHomEquiv F.obj G.obj (overOf V)).trans
    { toFun := fun α => ⟨α⟩
      invFun := fun β => β.hom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_HomLoc =====
section

/-!
# S4-EtSheaves, part 10: the internal Hom is local

For an etale `g : U ⟶ X`, `Over.post (etComp g) : Over V ⥤ Over (etComp g V)` is an equivalence, so
restricting `Hom(F, G)` to `U` gives `Hom(F|_U, G|_U)` (`resHomIso`, `pullHomIso`); in particular
`g^*(F^∨) ≅ (g^*F)^∨` (`pullDualIso`). `homShCongr` transports `Hom(-, -)` along isomorphisms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

section Post

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g]

instance (V : U.Etale) : (Over.post (X := V) (etComp g)).IsEquivalence where

end Post

section Congr

end Congr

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

end Mono

section OpenImm

variable [IsOpenImmersion j]

variable (Λ : Type u) [CommRing Λ]

/-- Stalks of the counit `j_! j^* F ⟶ F` are monomorphisms (isomorphisms over `U`, zero source off `U`). -/
theorem mono_stalk_counit (F : EtSh Λ X) (s : GeomPt X) :
    Mono ((s.stalkF Λ).map ((lshAdj j Λ).counit.app F)) := by
  rcases em (s.center ∈ Set.range j) with hs | hs
  · obtain ⟨t, rfl⟩ := exists_map_eq j s hs
    have := isIso_stalk_counit j Λ t F
    exact IsIso.mono_of_iso _
  · exact ⟨fun _ _ _ => (lsh_stalk_isZero j Λ s hs ((res j Λ).obj F)).eq_of_tgt _ _⟩

/-- **`j_! j^* F ⟶ F` is a monomorphism** for an open immersion `j`. -/
theorem mono_lshAdj_counit (F : EtSh Λ X) : Mono ((lshAdj j Λ).counit.app F) :=
  (mono_iff_stalk Λ ((lshAdj j Λ).counit.app F)).2 (fun x => mono_stalk_counit j Λ F (geomPtAt x))

end OpenImm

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

variable (M : ModuleCat.{u} Λ) (G : EtSh Λ X)

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition with the restricted unit is bijective on maps into `G|_V`. -/
theorem bijective_constUnitOver_comp (V : X.Etale) :
    Function.Bijective (fun α : HomOver (constSh Λ X M) G V => constUnitOver M V ≫ α) := by
  let e₀ := presheafHomEquiv (constPre M) G.obj (overOf V)
  let e₁ := presheafHomEquiv (constSh Λ X M).obj G.obj (overOf V)
  have hW := etW_whisker V.hom _ (GrothendieckTopology.W_toSheafify X.smallEtaleTopology (constPre M))
  have hb := hW _ ((res V.hom Λ).obj G).property
  have key : (fun α : HomOver (constSh Λ X M) G V => constUnitOver M V ≫ α) =
      e₀.symm ∘ (fun β => Functor.whiskerLeft (etComp V.hom).op
        (toSheafify X.smallEtaleTopology (constPre M)) ≫ β) ∘ e₁ := by
    funext α
    apply e₀.injective
    rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  rw [key]
  exact e₀.symm.bijective.comp (hb.comp e₁.bijective)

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

/-- **Base change along a closed immersion is locally full** on small etale sites. -/
instance etPull_isLocallyFull : (etPull i).IsLocallyFull Z.smallEtaleTopology where
  functorPushforward_imageSieve_mem {U V} f := by
    rw [mem_smallEtale_iff]
    intro x
    obtain ⟨w, hw⟩ := exists_graphTau_eq i f x
    refine ⟨(etPull i).obj (graphEt i f), (etPull i).map (graphL i f), w,
      Sieve.image_mem_functorPushforward _ _ ⟨graphR i f, map_graphR_eq i f⟩, ?_⟩
    rw [map_graphL_left']
    exact hw

end RamanujanPetersson.EtSheaves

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

variable {Λ}

theorem isZero_stalk_openCut (W : X.Opens) (F : EtSh Λ X) (s : GeomPt X) (hs : s.center ∉ W) :
    IsZero ((s.stalkF Λ).obj (openCut Λ W F)) :=
  lsh_stalk_isZero W.ι Λ s (by rw [W.range_ι]; exact hs) _

theorem isIso_stalk_quotCutπ (V : X.Opens) (F : EtSh Λ X) (s : GeomPt X) (hs : s.center ∉ V) :
    IsIso ((s.stalkF Λ).map (quotCutπ Λ V F)) := by
  have h0 : (s.stalkF Λ).map (openCutι Λ V F) = 0 := (isZero_stalk_openCut V F s hs).eq_of_src _ _
  have := cokernel.π_of_zero h0
  have : IsIso ((s.stalkF Λ).map (quotCutπ Λ V F) ≫
      (PreservesCokernel.iso (s.stalkF Λ) (openCutι Λ V F)).hom) := by
    rw [PreservesCokernel.π_iso_hom]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (PreservesCokernel.iso (s.stalkF Λ) (openCutι Λ V F)).hom

theorem isZero_stalk_quotCut (V : X.Opens) (F : EtSh Λ X) (s : GeomPt X) (hs : s.center ∈ V) :
    IsZero ((s.stalkF Λ).obj (quotCut Λ V F)) := by
  have := isIso_stalk_openCutι V F s hs
  have he : Epi ((s.stalkF Λ).map (openCutι Λ V F)) := IsIso.epi_of_iso _
  exact (isZero_cokernel_of_epi (C := ModuleCat.{u} Λ) ((s.stalkF Λ).map (openCutι Λ V F))).of_iso
    (PreservesCokernel.iso (s.stalkF Λ) (openCutι Λ V F))

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_CutMap =====
section

/-!
# S4-EtCompact, part 4: maps between cut sheaves

For opens `W' ≤ W` the inclusion `j_{W'!} G|_{W'} ⟶ j_{W!} G|_W` (`openCutLe`, the lift of
`openCutι W'` through the monomorphism `openCutι W`), for opens `V ≤ V'` the quotient map
`G / j_{V!} ⟶ G / j_{V'!}` (`quotCutLe`), functoriality `openCutMap`, and their stalks.
`cutWV W V F := j_{W!}(F / j_{V!} F|_V)|_W` is `F` cut to `W ∩ Vᶜ`; its stalks are
`F_x` for `x ∈ W \ V` and `0` otherwise.
All identities are checked on stalks at the points `geomPtAt x`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

instance mono_openCutι (W : X.Opens) (G : EtSh Λ X) : Mono (openCutι Λ W G) :=
  mono_lshAdj_counit W.ι Λ G

/-- `openCutι W' G ≫ (G ⟶ G / j_{W!}) = 0` for `W' ≤ W`. -/
theorem openCutι_comp_quotCutπ {W W' : X.Opens} (h : W' ≤ W) (G : EtSh Λ X) :
    openCutι Λ W' G ≫ quotCutπ Λ W G = 0 := by
  refine eq_zero_of_stalk _ (fun x => ?_)
  by_cases hx : x ∈ W'
  · exact (isZero_stalk_quotCut W G _ (mem_center_geomPtAt (h hx))).eq_of_tgt _ _
  · exact (isZero_stalk_openCut W' G _ (not_mem_center_geomPtAt hx)).eq_of_src _ _

section OpenLe

end OpenLe

section QuotLe

end QuotLe

section OpenMap

end OpenMap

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

theorem isIso_openCutι_of_forall (W : X.Opens) (G : EtSh Λ X) (h : ∀ x : X, x ∈ W) :
    IsIso (openCutι Λ W G) := by
  rw [isIso_iff_stalk]
  intro x
  exact isIso_stalk_openCutι W G (geomPtAt x) (mem_center_geomPtAt (h x))

theorem isIso_quotCutπ_of_forall (V : X.Opens) (G : EtSh Λ X) (h : ∀ x : X, x ∉ V) :
    IsIso (quotCutπ Λ V G) := by
  rw [isIso_iff_stalk]
  intro x
  exact isIso_stalk_quotCutπ V G (geomPtAt x) (not_mem_center_geomPtAt (h x))

/-- For closed `S`, `cut S F ≅ quotCut (cutCompl S) F`. -/
def cutClosedIso {S : Set X} (hS : IsClosed S) (F : EtSh Λ X) :
    cut Λ S F ≅ quotCut Λ (cutCompl S) F :=
  haveI := isIso_openCutι_of_forall (cutOpen S) (quotCut Λ (cutCompl S) F) (mem_cutOpen_of_isClosed hS)
  (asIso (openCutι Λ (cutOpen S) (quotCut Λ (cutCompl S) F)) :
    openCut Λ (cutOpen S) (quotCut Λ (cutCompl S) F) ≅ quotCut Λ (cutCompl S) F)

/-- **`cut univ F ≅ F`.** -/
def cutUnivIso (F : EtSh Λ X) : cut Λ Set.univ F ≅ F :=
  haveI := isIso_quotCutπ_of_forall (cutCompl (Set.univ : Set X)) F (fun x hx => by
    have h : x ∈ (closure (Set.univ : Set X))ᶜ := hx
    rw [closure_univ] at h
    exact h (Set.mem_univ x))
  cutClosedIso isClosed_univ F ≪≫ (asIso (quotCutπ Λ (cutCompl Set.univ) F)).symm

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

theorem lsh_counit_comp_quotCutπ (G : EtSh Λ X) :
    (lshAdj j Λ).counit.app G ≫ quotCutπ Λ j.opensRange G = 0 := by
  refine eq_zero_of_stalk _ (fun x => ?_)
  by_cases hx : x ∈ Set.range j
  · exact (isZero_stalk_quotCut j.opensRange G _ (center_mem_opensRange j hx)).eq_of_tgt _ _
  · exact (lsh_stalk_isZero j Λ _ (not_mem_center_geomPtAt hx) _).eq_of_src _ _

/-- The counit `j_! j^* G ⟶ G` lands in `openCut (range j) G`. -/
def lshToOpenCut (G : EtSh Λ X) : (lsh j Λ).obj ((res j Λ).obj G) ⟶ openCut Λ j.opensRange G :=
  Abelian.monoLift (openCutι Λ j.opensRange G) ((lshAdj j Λ).counit.app G) (lsh_counit_comp_quotCutπ j G)

end OpenIm

section OpenCut

end OpenCut

section A1

end A1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Glue =====
section

/-!
# S4-EtCompact, part 31: gluing along a Zariski cover; endomorphisms of `Λ_X` (O8b, file 1)

* `comp_quotCutπ_inf`: a map into `G` factoring through `j_{U!}G|_U` and `j_{V!}G|_V` factors through `j_{U⊓V!}`.
* **`exists_glue`**: for opens `U, V` covering `X`, maps `φ_U : j_{U!}F|_U ⟶ G`, `φ_V : j_{V!}F|_V ⟶ G` agreeing on
  `j_{U⊓V!}F|_{U⊓V}` glue to `φ : F ⟶ G` (Mayer-Vietoris: `j_{U!} ⊞ j_{V!} ⟶ F` is epi with kernel `j_{U⊓V!}`).
* **`eq_smulEnd`**: on a connected `X`, every `φ : Λ_X ⟶ Λ_X` is multiplication by a scalar.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section Glue

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

theorem comp_quotCutπ_inf {T G : EtSh Λ X} {U V : X.Opens} (t : T ⟶ G) (a : T ⟶ openCut Λ U G)
    (ha : a ≫ openCutι Λ U G = t) (b : T ⟶ openCut Λ V G) (hb : b ≫ openCutι Λ V G = t) :
    t ≫ quotCutπ Λ (U ⊓ V) G = 0 := by
  refine eq_zero_of_stalk _ (fun x => ?_)
  by_cases hU : x ∈ U
  · by_cases hV : x ∈ V
    · exact (isZero_stalk_quotCut (U ⊓ V) G _
        (mem_center_geomPtAt (show x ∈ (U ⊓ V : X.Opens) from Opens.mem_inf.2 ⟨hU, hV⟩))).eq_of_tgt _ _
    · rw [← hb, Category.assoc, CategoryTheory.Functor.map_comp,
        (isZero_stalk_openCut V G _ (not_mem_center_geomPtAt hV)).eq_of_src
          (((geomPtAt x).stalkF Λ).map (openCutι Λ V G ≫ quotCutπ Λ (U ⊓ V) G)) 0, comp_zero]
  · rw [← ha, Category.assoc, CategoryTheory.Functor.map_comp,
      (isZero_stalk_openCut U G _ (not_mem_center_geomPtAt hU)).eq_of_src
        (((geomPtAt x).stalkF Λ).map (openCutι Λ U G ≫ quotCutπ Λ (U ⊓ V) G)) 0, comp_zero]

/-- `j_{U!} F ⊞ j_{V!} F ⟶ F` is epi when `U, V` cover `X`. -/
theorem epi_biprod_desc_openCutι {F : EtSh Λ X} {U V : X.Opens} (hUV : ∀ x : X, x ∈ U ∨ x ∈ V) :
    Epi (biprod.desc (openCutι Λ U F) (openCutι Λ V F)) := by
  rw [epi_iff_stalk]
  intro x
  rcases hUV x with hx | hx
  · have : IsIso (((geomPtAt x).stalkF Λ).map (biprod.inl : openCut Λ U F ⟶ openCut Λ U F ⊞ openCut Λ V F) ≫
        ((geomPtAt x).stalkF Λ).map (biprod.desc (openCutι Λ U F) (openCutι Λ V F))) := by
      rw [← CategoryTheory.Functor.map_comp, biprod.inl_desc]
      exact isIso_stalk_openCutι U F _ (mem_center_geomPtAt hx)
    exact @epi_of_epi _ _ _ _ _ (((geomPtAt x).stalkF Λ).map
      (biprod.inl : openCut Λ U F ⟶ openCut Λ U F ⊞ openCut Λ V F)) _ (IsIso.epi_of_iso _)
  · have : IsIso (((geomPtAt x).stalkF Λ).map (biprod.inr : openCut Λ V F ⟶ openCut Λ U F ⊞ openCut Λ V F) ≫
        ((geomPtAt x).stalkF Λ).map (biprod.desc (openCutι Λ U F) (openCutι Λ V F))) := by
      rw [← CategoryTheory.Functor.map_comp, biprod.inr_desc]
      exact isIso_stalk_openCutι V F _ (mem_center_geomPtAt hx)
    exact @epi_of_epi _ _ _ _ _ (((geomPtAt x).stalkF Λ).map
      (biprod.inr : openCut Λ V F ⟶ openCut Λ U F ⊞ openCut Λ V F)) _ (IsIso.epi_of_iso _)

end Glue

section Scalar

end Scalar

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

theorem awayDehom'_injective : Function.Injective (awayDehom' (K := K)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (homogeneousSubmodule (Fin 2) K) (P1.X_mem K 1) x
  rw [awayDehom'_mk] at hx
  have ha' : a.IsHomogeneous n := by simpa [mem_homogeneousSubmodule] using ha
  obtain rfl := eq_zero_of_dehom' ha' hx
  ext
  rw [Away.val_mk, val_zero]
  exact Localization.mk_zero _

theorem awayDehom'_surjective : Function.Surjective (awayDehom' (K := K)) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    exact ⟨x + y, map_add _ _ _⟩
  | monomial n c =>
    have hmem : (C c * X 0 ^ n : MvPolynomial (Fin 2) K) ∈ homogeneousSubmodule (Fin 2) K (n • 1) := by
      rw [smul_eq_mul, mul_one, mem_homogeneousSubmodule]
      exact isHomogeneous_C_mul_X_pow c 0 n
    refine ⟨Away.mk (homogeneousSubmodule (Fin 2) K) (P1.X_mem K 1) n _ hmem, ?_⟩
    rw [awayDehom'_mk, map_mul, map_pow, dehom'_X0, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [dehom']

end Chart1

section Cover

end Cover

end RamanujanPetersson.EtCompact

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

variable {Λ}

/-- The cokernel of the counit `j_! j^* F ⟶ F` vanishes at `j t`. -/
theorem isZero_cokernel_counit (F : EtSh Λ X) (t : U) :
    IsZero (stalk Λ (cokernel ((lshAdj j Λ).counit.app F)) (j t)) := by
  refine GPtIso.isZero_cokernel Λ (geomPtAt (j t)) _ ?_
  have h : IsIso ((((geomPtAt t).map j).point.sheafFiber (A := ModuleCat.{u} Λ)).map
      ((lshAdj j Λ).counit.app F)) := isIso_stalk_counit j Λ (geomPtAt t) F
  exact GPtIso.epi_of_ptIso Λ (mapPtIso j t).symm _ (@IsIso.epi_of_iso _ _ _ _ _ h)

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

theorem galTrR_apply (σ : Gal (g y)) (x : SeparableClosure (U.residueField y)) :
    galTrR g y σ x = sepO g y (σ ((sepO g y).symm x)) := rfl

theorem galTrR_fix (σ : Gal (g y)) (r : U.residueField y) :
    galTrR g y σ (algebraMap (U.residueField y) (SeparableClosure (U.residueField y)) r) =
      algebraMap (U.residueField y) (SeparableClosure (U.residueField y)) r := by
  obtain ⟨r', rfl⟩ : ∃ r', (g.residueFieldMap y).hom r' = r :=
    ⟨(inv (g.residueFieldMap y)).hom r, congrArg (fun f => f.hom r) (IsIso.inv_hom_id (g.residueFieldMap y))⟩
  rw [galTrR_apply, ← sepO_algebraMap, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

end Open

end RamanujanPetersson.EtCompact.GalTr

end

end

-- ===== S4.Def_RP_EtCompact_RelFull =====
section

/-!
# S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)

`x0 : X` lies in every nonempty open of `X`, `G` is a locally constant etale sheaf on `X` with charts at `x0`
(`FullAbs.HChart`), `V : X.Etale`. A function `μ` from the lifts of `x̄₀ = geomPtAt x0` to `V` into the stalk `G_x̄₀`
which is Galois-equivariant (`Equi`) is the germ function of a section of `G` over `V` (`exists_sec`). The proof is
the gluing argument of `FullAbs.exists_good`, with the local existence `LocalEx.exists_good` redone for `μ`.

* `orbFun b m`: the equivariant function extending `b ↦ m` along the Galois orbit of `b` (zero elsewhere), for `m`
  fixed by the stabilizer of `b` (`orbFun_equi`, `orbFun_val`).
* **`exists_sec_orb`**: under the same hypotheses, a section of `G` over `V` with germ `m` at `b`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X) (G : EtSh Λ X) {V : X.Etale}

variable {x0 G}

theorem good_map {μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0} {T T' : X.Etale} (g : T ⟶ V)
    (k : T' ⟶ T) {y : G.obj.obj (op T)} (hy : Good x0 G μ g y) :
    Good x0 G μ (k ≫ g) ((G.obj.map k.op).hom y) := fun a => by
  have e : (geomPtAt x0).point.fiber.map (k ≫ g) a =
      (geomPtAt x0).point.fiber.map g ((geomPtAt x0).point.fiber.map k a) :=
    Functor.map_comp_apply (geomPtAt x0).point.fiber k g a
  exact (FullAbs.germ_map x0 G k a y).trans ((hy ((geomPtAt x0).point.fiber.map k a)).trans (congrArg μ e.symm))

/-- **Local existence** on a chart trivialising `G` with at most one point over `x0`. -/
theorem exists_good_chart {μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0} (hμ : Equi x0 G μ)
    {T : Scheme.{u}} (h : T ⟶ X) [Etale h] (M : ModuleCat.{u} Λ) (e : (pull h Λ).obj G ≅ constSh Λ T M)
    (huniq : ∀ w₁ w₂ : T, h w₁ = x0 → h w₂ = x0 → w₁ = w₂) (g : (etComp h).obj (etId T) ⟶ V) :
    ∃ y : G.obj.obj (op ((etComp h).obj (etId T))), Good x0 G μ g y := by
  by_cases hne : Nonempty ((geomPtAt x0).point.fiber.obj ((etComp h).obj (etId T)))
  swap
  · exact ⟨0, fun b => (hne ⟨b⟩).elim⟩
  obtain ⟨b0⟩ := hne
  have hc0 : h (((geomPtAt x0).liftOf b0).left
      (IsLocalRing.closedPoint (SeparableClosure (X.residueField x0)))) = (geomPtAt x0).center :=
    (LocalEx.centre_over_chart x0 h b0).trans (center_geomPtAt x0).symm
  obtain ⟨t, -, htx⟩ := exists_geomPt_lift (Y := T) h (geomPtAt x0) _ hc0
  have key : ∀ P : GeomPt X, t.map h = P → ∃ b' : P.point.fiber.obj ((etComp h).obj (etId T)),
      ∀ v : (P.stalkF Λ).obj G, ∃ y : G.obj.obj (op ((etComp h).obj (etId T))),
        (P.point.toPresheafFiber _ b' G.obj).hom y = v := by
    rintro P rfl
    exact ⟨liftX h t t.top, fun v => exists_germ_of_triv h G M e t v⟩
  obtain ⟨b', hb'⟩ := key _ htx
  obtain ⟨y, hy⟩ := hb' (μ ((geomPtAt x0).point.fiber.map g b'))
  refine ⟨y, fun b => ?_⟩
  have hab := huniq _ _ (LocalEx.centre_over_chart x0 h b') (LocalEx.centre_over_chart x0 h b)
  obtain ⟨σ, rfl⟩ := Trans.exists_galAct_eq x0 _ b' b hab
  have hnat := ConcreteCategory.congr_hom ((galAct x0 σ).naturality g) b'
  simp only [CategoryTheory.comp_apply] at hnat
  exact (Trans.galRep_germ x0 Λ G σ _ b' y).symm.trans ((congrArg (galRep Λ G x0 σ) hy).trans
    ((hμ σ _).symm.trans (congrArg μ hnat)))

end RamanujanPetersson.EtCompact.RelFull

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

end RamanujanPetersson.EtCompact.ResPt

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

section Chart

/-- (C2d-iii-a) `psiS` is natural along maps of standard charts. -/
theorem psiS_map (P P₄ : StandardEtalePair R) (k : specE R P₄.Ring ⟶ specE R P.Ring)
    (a₄ : (geomPtAt t).point.fiber.obj (specE R P₄.Ring)) (c : P.Ring) :
    psiS t P ((geomPtAt t).point.fiber.map k a₄) c = psiS t P₄ a₄ (chartHom k c) :=
  (congrArg (fun f => f.hom c) (psi_map t (V := specE R P₄.Ring) (V' := specE R P.Ring)
    (B := CommRingCat.of P₄.Ring) (B' := CommRingCat.of P.Ring) (𝟙 _) (𝟙 _) k
    (Spec.preimage (k.left : Spec (CommRingCat.of P₄.Ring) ⟶ Spec (CommRingCat.of P.Ring)))
    ((Category.id_comp _).trans ((Spec.map_preimage _).trans (Category.comp_id _).symm)) a₄)).symm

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

/-- A chosen prime `𝔓` of `integralClosure A Ω` over the closed point `t`. -/
def PP : Ideal (integralClosure A (genS A).Ω) := (exists_PP A t).choose

instance PP_isPrime : (PP A t).IsPrime := (exists_PP A t).choose_spec.1

theorem PP_ker : RingHom.ker (chi t).hom = (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω)) :=
  (exists_PP A t).choose_spec.2.symm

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

/-- `conjR` as an `A`-algebra automorphism of `Ω_genS`. -/
def conj (σ : Gal (GenBr.genPt A)) : (genS A).Ω ≃ₐ[A] (genS A).Ω :=
  AlgEquiv.ofRingEquiv (f := conjR A σ) (fun a => conjR_fix A σ (algebraMap A (κ0 A) a))

theorem conj_apply (σ : Gal (GenBr.genPt A)) (x : (genS A).Ω) : conj A σ x = sepE A (σ ((sepE A).symm x)) := rfl

/-- `σ ↦ conj σ` is a group homomorphism. -/
def conjHom : Gal (GenBr.genPt A) →* ((genS A).Ω ≃ₐ[A] (genS A).Ω) where
  toFun := conj A
  map_one' := AlgEquiv.ext fun x => (sepE A).apply_symm_apply x
  map_mul' σ ρ := AlgEquiv.ext fun x =>
    congrArg (fun y => sepE A (σ y)) ((sepE A).symm_apply_apply (ρ ((sepE A).symm x))).symm

theorem conj_left (σ : Gal (GenBr.genPt A)) :
    galSpec (GenBr.genPt A) σ ≫ Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) =
    Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) ≫
      Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) : (genS A).Ω →+* (genS A).Ω)) := by
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
  refine congrArg Spec.map ?_
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  exact ((sepE A).symm_apply_apply (σ ((sepE A).symm x))).symm

/-- `conj σ` as an endomorphism of `Over.mk genS.pt`. -/
abbrev conjH (σ : Gal (GenBr.genPt A)) :
    CategoryTheory.Over.mk (genS A).pt ⟶ CategoryTheory.Over.mk (genS A).pt :=
  Over.homMk (Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) : (genS A).Ω →+* (genS A).Ω)))
    (tau_w (genS A) (genS_pt A) (conj A σ))

end Conj

section Stab

end Stab

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_DecInst =====
section

/-!
# S4-EtCompact (b2) C4b: a separating element for `PP A t` and an `II`-fixed generic germ

`Gal(η)` acts on `integralClosure A Ω_genS` through `conjHom` (`actB`); the action is continuous for the discrete
topology. For `m` in the generic stalk fixed by `II A t`, its stabilizer `H` is open and contains `II A t`, so
`DecSep.exists_sep` gives `x ∈ PP A t`, fixed by `H`, with `galB (conj σ) x ∉ PP A t` for `σ ∉ H`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

section Act

variable (A : Type) [CommRing A] [IsDomain A]

/-- `Gal(η)` acts on `integralClosure A Ω_genS` through `conjHom`. -/
abbrev actB : MulSemiringAction (Gal (GenBr.genPt A)) (integralClosure A (genS A).Ω) :=
  MulSemiringAction.compHom (integralClosure A (genS A).Ω) (conjHom A)

end Act

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SepNbd =====
section

/-!
# S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element

`A` an integrally closed domain, `K` its fraction field, `Ω ⊇ K` separably closed and separable over `K`,
`B = integralClosure A Ω`, `P` a prime of `B`, `x ∈ P` such that every conjugate `y ≠ x` of `x` lies outside `P`.

* `SepNbd.deriv_notMem`: `f'(x) ∉ P` for `f = minpoly A x` (`f' (x) = ∏ (x - y)` over the other roots).
* `SepNbd.sepPair x`: the standard etale pair `(f, f')`.
* `GenPt.sepPt`: the fibre point `X ↦ x mod 𝔓` of `geomPtAt t` over `Spec (sepPair x).Ring`; `gl_sepPt_X`: its
  generic lift sends `X ↦ x`; `fix_of_genL`: an automorphism fixing the generic lift fixes `x`.
* `GenPt.conj_surj`: every `κ0 A`-automorphism of `Ω_genS` is a `conj σ`.
* **`GenPt.exists_sepNbd`** (C4c): for `m` in the generic stalk fixed by `II A t`, a standard etale neighbourhood
  `(specE A (sepPair x).Ring, sepPtA x hd)` of `t̄` whose specialized generic point `b` has `Stab(b) ⊆ Stab(m)`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SepNbd

open RamanujanPetersson.EtCompact.SpecLift

section Alg

variable {A K Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]

variable [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Algebra K Ω] [IsScalarTower A K Ω]
  [IsIntegrallyClosed A] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]

variable (K) in
/-- **`f'(x) ∉ P`** when `x ∈ P` and every other conjugate of `x` lies outside `P`. -/
theorem deriv_notMem (P : Ideal (integralClosure A Ω)) (hP : P.IsPrime) (x : integralClosure A Ω) (hxP : x ∈ P)
    (hout : ∀ y : integralClosure A Ω, (y : Ω) ≠ x → minpoly K (y : Ω) = minpoly K (x : Ω) → y ∉ P) :
    aeval x (derivative (minpoly A (x : Ω))) ∉ P := by
  classical
  have := hP
  have hx : IsIntegral A (x : Ω) := ic_isIntegral x
  have hK : minpoly K (x : Ω) = (minpoly A (x : Ω)).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hx
  obtain ⟨fΩ, hfΩ⟩ : ∃ p : Polynomial Ω, p = (minpoly A (x : Ω)).map (algebraMap A Ω) := ⟨_, rfl⟩
  have hfK : fΩ = (minpoly K (x : Ω)).map (algebraMap K Ω) := by
    rw [hfΩ, hK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hsepK : (minpoly K (x : Ω)).Separable := Algebra.IsSeparable.isSeparable K (x : Ω)
  have hspl : fΩ.Splits := by
    rw [hfK]
    exact IsSepClosed.splits_codomain (f := algebraMap K Ω) _ hsepK
  have hmon : fΩ.Monic := by
    rw [hfΩ]
    exact (minpoly.monic hx).map _
  have hnd : fΩ.roots.Nodup := by
    rw [hfK]
    exact nodup_roots hsepK.map
  have hroot : (x : Ω) ∈ fΩ.roots := by
    rw [mem_roots hmon.ne_zero, IsRoot, hfΩ, eval_map_algebraMap, minpoly.aeval]
  have hd := hspl.eval_root_derivative hmon hroot
  have hs : ∀ y ∈ (fΩ.roots.erase (x : Ω)).map ((x : Ω) - ·),
      ∃ b : integralClosure A Ω, (b : Ω) = y ∧ b ∉ P := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨hzx, hz⟩ := hnd.mem_erase_iff.1 hz
    have hz0 : aeval z (minpoly A (x : Ω)) = 0 := by
      rw [mem_roots hmon.ne_zero, IsRoot, hfΩ, eval_map_algebraMap] at hz
      exact hz
    let zB : integralClosure A Ω := ⟨z, mem_ic (isIntegral_of_root (minpoly.monic hx) hz0)⟩
    have hxK : IsIntegral K (x : Ω) := Algebra.IsSeparable.isIntegral K (x : Ω)
    have hzK : minpoly K z = minpoly K (x : Ω) := by
      refine (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hxK) ?_ (minpoly.monic hxK)).symm
      rw [hK, aeval_map_algebraMap]
      exact hz0
    refine ⟨x - zB, rfl, fun h => hout zB hzx hzK ?_⟩
    have h2 := P.sub_mem hxP h
    rwa [sub_sub_cancel] at h2
  obtain ⟨b, hb, hbP⟩ := exists_prod_notMem P _ hs
  have he : aeval x (derivative (minpoly A (x : Ω))) = b := by
    apply Subtype.ext
    rw [coe_aeval, hb, ← hd, hfΩ, derivative_map, eval_map_algebraMap]
  rw [he]
  exact hbP

end Alg

end RamanujanPetersson.EtCompact.SepNbd

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.SepNbd RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.GPtIso

section Nbd

end Nbd

section Conj

end Conj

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

/-- `pushTr` on germs: the germ at `e(a')` goes to the germ at `a'`. -/
theorem pushTr_germ (W : X.Etale) (a' : (comapPt j (geomPtAt u0)).fiber.obj W)
    (z : ((push j Λ).obj G).obj.obj (op W)) :
    pushTr j u0 G (((geomPtAt (j u0)).point.toPresheafFiber W ((openPtIso j u0).hom.hom.app W a')
      ((push j Λ).obj G).obj).hom z) =
      ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W) a' G.obj).hom z := by
  have h2 : (geomPtAt (j u0)).point.toPresheafFiber W ((openPtIso j u0).hom.hom.app W a') ((push j Λ).obj G).obj ≫
      (GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) (openPtIso j u0).inv).app
        ((push j Λ).obj G).obj =
      (comapPt j (geomPtAt u0)).toPresheafFiber W a' ((push j Λ).obj G).obj := by
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc, eInv_hom]
  have h1 := congrArg (fun φ => φ.hom z) (germ_pushFib Λ j (geomPtAt u0) G W a')
  exact (congrArg (pushFib Λ j (geomPtAt u0) G).hom (congrArg (fun φ => φ.hom z) h2)).trans h1

end Push

section Spec

end Spec

end RamanujanPetersson.EtCompact.RelFull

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

variable {V X U : Scheme.{u}} (c : V ⟶ X) [Etale c] (j : U ⟶ X)

variable (Λ : Type u) [CommRing Λ]

/-- `(j_* G)_(c t) ≅ (j'_* (i^* G))_t` for an open immersion `c`. -/
def stkBC [IsOpenImmersion c] (G : EtSh Λ U) (t : V) :
    stalk Λ ((push j Λ).obj G) (c t) ≅
      stalk Λ ((push (pullback.fst c j) Λ).obj ((res (pullback.snd c j) Λ).obj G)) t :=
  ((StkTr.resStkIso c Λ t).app ((push j Λ).obj G)).symm ≪≫
    ((geomPtAt t).stalkF Λ).mapIso ((pushResBC c j Λ).app G)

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

theorem genEta_fst [Nonempty U'] : j' (genEta A0 A j' i) = GenBr.genPt A0 := (exists_gen A0 A j' i).choose_spec.1

theorem genEta_snd [Nonempty U'] : i (genEta A0 A j' i) = GenBr.genPt A := (exists_gen A0 A j' i).choose_spec.2

variable (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))

/-- **The generic stalks are isomorphic**: `(j'_* i^* G)_{η̄_{A0}} ≅ G_{η̄_A}`. -/
def genIso [Nonempty U'] :
    stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) (GenBr.genPt A0) ≅ stalk Λ G (GenBr.genPt A) :=
  trIso A0 A j' i Λ G (genEta A0 A j' i) (genEta_fst A0 A j' i) (genEta_snd A0 A j' i)

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_SpNat =====
section

/-!
# S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`

For an open immersion `j : Spec A ⟶ P¹` and a closed point `s`, the isomorphism
`Inert.stalkEquivInert K j s G hG hs : (j_* G)_s̄ ≃ M^{I_s}` (and `GenTr.stalkEquivGen`) has as underlying map the
morphism **`spHom j s hs G : (j_* G)_s̄ ⟶ G_η̄`**, defined for every sheaf `G` (no lisse hypothesis):
transport along `p1Chart k s (p1Pt k s) = s`, `PushBC.stkBC`, the specialization `sheafFiber spEta`, `GenTr.genIso`.
* `paste4` (pasting four commutative squares); naturality of the pieces: `eqToHom_stalk_natural`, `resTrIso_natural`, `chainIso_natural`, `trIso_natural`,
  `genIso_natural`, `stkBC_natural`;
* **`spHom_natural`**: `(j_* φ)_s̄ ≫ spHom G' = spHom G ≫ φ_η̄`;
* `stalkEquivGen_val`, `stalkEquivInert_val` (both `rfl`) and **`spS_natural`** (elementwise, for lisse `G`, `G'`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpNat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt

section Pt

end Pt

section Paste

end Paste

section Tr

end Tr

section Chain

end Chain

section Gen

end Gen

section BC

variable {V X U : Scheme.{u}} (c : V ⟶ X) [IsOpenImmersion c] (j : U ⟶ X) (Λ : Type u) [CommRing Λ] (t : V)

/-- **`stkBC` is natural in the sheaf.** -/
theorem stkBC_natural {G G' : EtSh Λ U} (φ : G ⟶ G') :
    ((geomPtAt (c t)).stalkF Λ).map ((push j Λ).map φ) ≫ (stkBC c j Λ G' t).hom =
      (stkBC c j Λ G t).hom ≫
        ((geomPtAt t).stalkF Λ).map ((push (pullback.fst c j) Λ).map ((res (pullback.snd c j) Λ).map φ)) := by
  have e1 : ((geomPtAt (c t)).stalkF Λ).map ((push j Λ).map φ) ≫
      (StkTr.resStkIso c Λ t).inv.app ((push j Λ).obj G') =
      (StkTr.resStkIso c Λ t).inv.app ((push j Λ).obj G) ≫
        ((geomPtAt t).stalkF Λ).map ((res c Λ).map ((push j Λ).map φ)) :=
    (StkTr.resStkIso c Λ t).inv.naturality ((push j Λ).map φ)
  have e2 : (res c Λ).map ((push j Λ).map φ) ≫ (pushResBC c j Λ).hom.app G' =
      (pushResBC c j Λ).hom.app G ≫ (push (pullback.fst c j) Λ).map ((res (pullback.snd c j) Λ).map φ) :=
    (pushResBC c j Λ).hom.naturality φ
  change ((geomPtAt (c t)).stalkF Λ).map ((push j Λ).map φ) ≫
      ((StkTr.resStkIso c Λ t).inv.app ((push j Λ).obj G') ≫
        ((geomPtAt t).stalkF Λ).map ((pushResBC c j Λ).hom.app G')) =
    ((StkTr.resStkIso c Λ t).inv.app ((push j Λ).obj G) ≫
        ((geomPtAt t).stalkF Λ).map ((pushResBC c j Λ).hom.app G)) ≫
      ((geomPtAt t).stalkF Λ).map ((push (pullback.fst c j) Λ).map ((res (pullback.snd c j) Λ).map φ))
  rw [reassoc_of% e1, ← Functor.map_comp, e2, Functor.map_comp, Category.assoc]

end BC

section P1

end P1

end RamanujanPetersson.EtCompact.SpNat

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

end Max

section Ded

end Ded

section Dom

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- A noetherian local ring whose maximal ideal is generated by a regular element is a domain. -/
theorem isDomain_of_span_regular (t : R) (ht : maximalIdeal R = Ideal.span {t}) (hreg : IsRegular t) :
    IsDomain R := by
  have : NoZeroDivisors R := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨n, u, hu, rfl⟩ := exists_pow_mul_unit t ht x hne.1
    obtain ⟨m, v, hv, rfl⟩ := exists_pow_mul_unit t ht y hne.2
    have h1 : t ^ (n + m) * (u * v) = 0 := by rw [← hxy, pow_add]; ring
    have h2 : t ^ (n + m) = 0 := by
      have := (hu.mul hv).mul_left_eq_zero.1 h1
      exact this
    have h3 : IsRegular (t ^ (n + m)) := hreg.pow _
    have h4 : (1 : R) = 0 := h3.left (show t ^ (n + m) * 1 = t ^ (n + m) * 0 by rw [h2, zero_mul, zero_mul])
    exact one_ne_zero h4
  exact NoZeroDivisors.to_isDomain R

end Dom

section Loc

end Loc

section Away

end Away

section Span

end Span

end RamanujanPetersson.EtPBC.EtDed


end

-- ===== S4.Def_RP_EtPBC_A_O2N1a =====
section

/-!
# S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`

For an etale `g : U ⟶ X` and `y : U` (generalizing `GalTr`, which treats open immersions):
* `eE g y`: the geometric points `ȳ ≫ g` and `(g y)‾` are isomorphic (`κ(y)/κ(g y)` is finite separable, so
  `κ(y)^sep` is a separable closure of `κ(g y)`); `sepE g y : κ(g y)^sep ≃ κ(y)^sep`;
* `galTrE g y : Gal y →* Gal (g y)` (conjugation by `sepE`, `galTrE_left`);
* `resTrIsoE g y Λ F : (g^* F)_ȳ ≅ F_(g y)‾`, natural (`resTrIsoE_natural`) and **Galois equivariant**
  (`galRep_resTrE`: `galRep (g^* F) y σ` corresponds to `galRep F (g y) (galTrE σ)`);
* `unitRes g Λ : Λ_U ⟶ g^* Λ_X` (the section `1` goes to the restriction of `1`), `resTrIsoE_unitRes`
  (`1 ↦ 1` on stalks), **`isIso_unitRes`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GalTrE

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GGerm RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtPBC.GenAlg

universe u

variable {U X : Scheme.{u}} (g : U ⟶ X) (y : U)

variable [Etale g]

/-- `κ(g y)^sep ≃ κ(y)^sep`: the `IsSepClosure.equiv` behind `eE`. -/
def sepE : SeparableClosure (X.residueField (g y)) ≃+* SeparableClosure (U.residueField y) :=
  letI : Algebra (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    (g.residueFieldMap y ≫ CommRingCat.ofHom (algebraMap (U.residueField y)
      (SeparableClosure (U.residueField y)))).hom.toAlgebra
  haveI : IsSepClosure (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    ⟨inferInstance, sep_mapE g y⟩
  (IsSepClosure.equiv (X.residueField (g y)) (SeparableClosure (X.residueField (g y)))
    (SeparableClosure (U.residueField y))).toRingEquiv

variable (Λ : Type u) [CommRing Λ]

theorem resTrIsoE_natural {F G : EtSh Λ X} (φ : F ⟶ G) :
    ((geomPtAt y).stalkF Λ).map ((res g Λ).map φ) ≫ (resTrIsoE g y Λ G).hom =
      (resTrIsoE g y Λ F).hom ≫ ((geomPtAt (g y)).stalkF Λ).map φ := by
  rw [resTrIsoE_hom, resTrIsoE_hom]
  erw [reassoc_of% (resFib_natural g (geomPtAt y) Λ φ),
    (ptIsoSheafFiber Λ (GPtIso.ptIso (eE g y))).inv.naturality φ]
  exact (Category.assoc _ _ _).symm

theorem resTrIsoE_natural_apply {F G : EtSh Λ X} (φ : F ⟶ G) (v : stalk Λ ((res g Λ).obj F) y) :
    (resTrIsoE g y Λ G).hom.hom ((((geomPtAt y).stalkF Λ).map ((res g Λ).map φ)).hom v) =
      (((geomPtAt (g y)).stalkF Λ).map φ).hom ((resTrIsoE g y Λ F).hom.hom v) :=
  congrArg (fun ψ => ModuleCat.Hom.hom ψ v) (resTrIsoE_natural g y Λ φ)

/-! ### `Λ_U ⟶ g^* Λ_X` -/

end RamanujanPetersson.EtCompact.GalTrE

end

end

-- ===== S4.Def_RP_EtH2W_Tr =====
section

/-!
# S4-EtH2-W (a): germs over an etale neighbourhood are transported global germs

For an etale `V ⟶ X`, a point `v` of `V` with `Gal (V.hom v)` trivial and a lift `b` of the geometric point at
`V.hom v` sitting over `v`:
* **`germ_eq_resTrIsoE`**: the germ at `b` of `z ∈ F(V)` is `resTrIsoE` of the global germ of `resSec F V z` at `v`;
* **`germ_mem_range`**: hence the germ lies in the image of `φ_{V.hom v}` once the global germ lies in the image of
  `(V.hom^* φ)_v` (`resTrIsoE_natural_apply`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- The germ at a lift `b` over `v` of a section over `V` is the transported global germ at `v`. -/
theorem germ_eq_resTrIsoE (F : EtSh Λ X) (V : X.Etale) [Etale V.hom] (v : V.left)
    [Subsingleton (Gal (V.hom v))] (b : (geomPtAt (V.hom v)).point.fiber.obj V)
    (hb : Cech.fpt (V.hom v) b = v) (z : F.obj.obj (op V)) :
    ((geomPtAt (V.hom v)).point.toPresheafFiber V b F.obj).hom z =
      (GalTrE.resTrIsoE V.hom v Λ F).hom.hom
        (GGerm.gg (geomPtAt v) ((res V.hom Λ).obj F) (EtFinite.resSec F V z)) := by
  let t' : GeomPt X := (geomPtAt v).map V.hom
  let c' : t'.point.fiber.obj V :=
    t'.point.fiber.map (EtPBC.EtMV.etCompTop V).hom (liftX V.hom (geomPtAt v) (geomPtAt v).top)
  have h1 : (resFib V.hom (geomPtAt v) Λ F).hom
      (GGerm.gg (geomPtAt v) ((res V.hom Λ).obj F) (EtFinite.resSec F V z)) =
        (t'.point.toPresheafFiber V c' F.obj).hom z := by
    have h2 := resFib_germ V.hom (geomPtAt v) Λ F (etId V.left) (geomPtAt v).top (EtFinite.resSec F V z)
    have h4 := congrArg (fun φ => ModuleCat.Hom.hom φ z)
      (t'.point.toPresheafFiber_w (EtPBC.EtMV.etCompTop V).hom
        (liftX V.hom (geomPtAt v) (geomPtAt v).top) F.obj)
    exact h2.trans h4
  have hfa : Cech.fpt (V.hom v) ((GPtIso.ptIso (GalTrE.eE V.hom v)).inv.hom.app V c') = v := by
    have h6 : Cech.fpt (V.hom v) ((GPtIso.ptIso (GalTrE.eE V.hom v)).inv.hom.app V c') = (geomPtAt v).pt
        ((show Spec (CommRingCat.of (geomPtAt (V.hom v)).Ω) ⟶ Spec (CommRingCat.of t'.Ω) from
          (GalTrE.eE V.hom v).inv.left) default) := rfl
    rw [h6, Subsingleton.elim ((show Spec (CommRingCat.of (geomPtAt (V.hom v)).Ω) ⟶
      Spec (CommRingCat.of t'.Ω) from (GalTrE.eE V.hom v).inv.left) default) default]
    exact center_geomPtAt v
  have hbb : b = (GPtIso.ptIso (GalTrE.eE V.hom v)).inv.hom.app V c' :=
    Cech.fiber_eq_of_pt _ b _ (hb.trans hfa.symm)
  rw [GalTrE.resTrIsoE_hom]
  refine Eq.trans ?_ (congrArg ((ptIsoSheafFiber Λ (GPtIso.ptIso (GalTrE.eE V.hom v))).inv.app F).hom h1).symm
  rw [hbb]
  exact (EtFinite.germ_ptHom (GPtIso.ptIso (GalTrE.eE V.hom v)).inv F V c' z).symm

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

end Congr

section Gen

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

variable (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

theorem conj_injective {τ τ' : Gal (GenBr.genPt A)} (h : ∀ x, GenPt.conj A τ x = GenPt.conj A τ' x) : τ = τ' := by
  refine AlgEquiv.ext fun w => ?_
  have := h (GenPt.sepE A w)
  change GenPt.sepE A (τ ((GenPt.sepE A).symm (GenPt.sepE A w))) =
    GenPt.sepE A (τ' ((GenPt.sepE A).symm (GenPt.sepE A w))) at this
  rw [RingEquiv.symm_apply_apply] at this
  exact (GenPt.sepE A).injective this

end Gen

end RamanujanPetersson.EtH2W.IPl

end

end

-- ===== S4.Def_RP_EtH2W_IThm =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart

`WildBase t jI G'`: for every prime `Q` of `integralClosure A Ω_A` over `t` there is a subgroup `Pw` of
`Gal(genPt A)` inside the stabilizer of `Q`, normalised by that stabilizer, with `ProUnit Λ Pw`, and with no
nonzero `Pw`-fixed vector in the generic stalk of `(push jI) G'`. This is the absolute wild inertia at `t`
(the stabilizer of `Q` is the inertia group at `t`, the residue field being algebraically closed).

* `chart_wild`: on an étale chart `(B, v)` over `t` with trivial residue extension, `Pw.comap phi` works:
  normalised by `II B v` (`IStab.phi_mem_stab`), pro-unit (`IPro.proUnit_comap_phi`, as `Pw ⊆ range phi` by
  `IStab.exists_phi_of_stab`), no fixed vectors (`IStk.exists_stalkTr`).
* **`wildAt_of_wildBase`** (`A = k[X]`, `t` closed), and **`hc2_eq_zero_of_wildBase`**: H2W under `WildBase`
  at `∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.SpecLift
  RamanujanPetersson.EtH2W.IPl

section Base

variable {Λ : Type} [CommRing Λ]

/-- **Absolute wild inertia at the base point `t`** (for every prime `Q` of `integralClosure A Ω_A` over `t`). -/
def WildBase {A : Type} [CommRing A] [IsDomain A] (t : Spec (CommRingCat.of A)) {U : Scheme.{0}}
    (jI : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion jI] (G' : EtSh Λ U) : Prop :=
  ∀ Q : Ideal (integralClosure A (GenPt.genS A).Ω), Q.IsPrime →
    Q.comap (algebraMap A (integralClosure A (GenPt.genS A).Ω)) = t.asIdeal →
    ∃ Pw : Subgroup (Gal (GenBr.genPt A)),
      (∀ π ∈ Pw, ∀ y, galB (GenPt.conj A π) y ∈ Q ↔ y ∈ Q) ∧
      (∀ σ : Gal (GenBr.genPt A), (∀ y, galB (GenPt.conj A σ) y ∈ Q ↔ y ∈ Q) → ∀ π ∈ Pw, σ⁻¹ * π * σ ∈ Pw) ∧
      ProUnit Λ Pw ∧
      ∀ m : stalk Λ ((push jI Λ).obj G') (GenBr.genPt A),
        (∀ π ∈ Pw, galRep Λ _ (GenBr.genPt A) π m = m) → m = 0

end Base

end RamanujanPetersson.EtH2W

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

/-- **`Gal(genPt A) ≃* Gal(Ω_A / κ0)`**, `σ ↦ sepE ∘ σ ∘ sepE⁻¹`. -/
def conjK : Gal (GenBr.genPt A) ≃*
    ((EtCompact.GenPt.genS A).Ω ≃ₐ[EtCompact.GenFrac.κ0 A] (EtCompact.GenPt.genS A).Ω) where
  toFun σ := AlgEquiv.ofRingEquiv (f := EtCompact.GenPt.conjR A σ) (EtCompact.GenPt.conjR_fix A σ)
  invFun g := AlgEquiv.ofRingEquiv
    (f := (EtCompact.GenPt.sepE A).trans (g.toRingEquiv.trans (EtCompact.GenPt.sepE A).symm))
    (fun r => by
      show (EtCompact.GenPt.sepE A).symm (g (EtCompact.GenPt.sepE A (algebraMap _ _ r))) = algebraMap _ _ r
      exact (congrArg (fun z => (EtCompact.GenPt.sepE A).symm (g z)) (EtCompact.GenPt.sepE_algebraMap A r)).trans
        ((congrArg (EtCompact.GenPt.sepE A).symm (g.commutes _)).trans
          ((congrArg (EtCompact.GenPt.sepE A).symm (EtCompact.GenPt.sepE_algebraMap A r)).symm.trans
            ((EtCompact.GenPt.sepE A).symm_apply_apply _))))
  left_inv σ := AlgEquiv.ext fun x => by
    show (EtCompact.GenPt.sepE A).symm (EtCompact.GenPt.sepE A
      (σ ((EtCompact.GenPt.sepE A).symm (EtCompact.GenPt.sepE A x)))) = σ x
    rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  right_inv g := AlgEquiv.ext fun x => by
    show EtCompact.GenPt.sepE A ((EtCompact.GenPt.sepE A).symm
      (g (EtCompact.GenPt.sepE A ((EtCompact.GenPt.sepE A).symm x)))) = g x
    exact ((EtCompact.GenPt.sepE A).apply_symm_apply _).trans
      (congrArg (fun z => g z) ((EtCompact.GenPt.sepE A).apply_symm_apply x))
  map_mul' σ ρ := AlgEquiv.ext fun x =>
    congrArg (fun y => EtCompact.GenPt.sepE A (σ y))
      ((EtCompact.GenPt.sepE A).symm_apply_apply (ρ ((EtCompact.GenPt.sepE A).symm x))).symm

end Cnj

section Pw

end Pw

section Base

open Polynomial

end Base

end RamanujanPetersson.AbsWild

end

end


