-- Prove2me | Definitions.hex_61.hex_62.Def_RPLib_FX_EtH2W_006
-- name    : RPLib_FX_EtH2W_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:08:41.967903+00:00
-- url     : https://prove2.me/theorems/61629f5f-39b4-5d46-a717-3f7944ce8edb
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 006
-- statement:
--   File 006 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
--   * `S4.Def_RP_EtSheaves_LshFF`: S4-EtSheaves, part 13: `j_!` is fully faithful for a monomorphism `j`
--   * `S4.Def_RP_EtSheaves_LiftFull`: S4-EtSheaves, part 16: base change along a closed immersion is locally full
--   * `S4.Def_RP_EtSheaves_LiftSch`: S4-EtSheaves, part 18: base change along a closed immersion is cover dense
--   * `S4.Def_RP_EtSheaves_CutSet`: S4-EtSheaves, part 21: `F_S` for a subset `S`
--   * `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
--   * `S4.Def_RP_EtCompact_A1`: S4-EtCompact, part 12: the affine line inside `P^1` (O6, explicit compactifications)
--   * `S4.Def_RP_EtCompact_P1Pts`: S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)
--   * `S4.Def_RP_EtCompact_P1Cover`: S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_ResPt`: S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_EtCompact_PushStk`: S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`
--   * `S4.Def_RP_EtCompact_P1Clo`: S4-EtCompact, E3 (O7b): sheaves on `P¹` with zero generic stalk are acyclic
--   * `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
--   * `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_0f.hex_0c.Def_RPLib_FX_EtH2W_005

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 006

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
* `S4.Def_RP_EtSheaves_LshFF`: S4-EtSheaves, part 13: `j_!` is fully faithful for a monomorphism `j`
* `S4.Def_RP_EtSheaves_LiftFull`: S4-EtSheaves, part 16: base change along a closed immersion is locally full
* `S4.Def_RP_EtSheaves_LiftSch`: S4-EtSheaves, part 18: base change along a closed immersion is cover dense
* `S4.Def_RP_EtSheaves_CutSet`: S4-EtSheaves, part 21: `F_S` for a subset `S`
* `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
* `S4.Def_RP_EtCompact_A1`: S4-EtCompact, part 12: the affine line inside `P^1` (O6, explicit compactifications)
* `S4.Def_RP_EtCompact_P1Pts`: S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)
* `S4.Def_RP_EtCompact_P1Cover`: S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_ResPt`: S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`
* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_EtCompact_PushStk`: S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`
* `S4.Def_RP_EtCompact_P1Clo`: S4-EtCompact, E3 (O7b): sheaves on `P¹` with zero generic stalk are acyclic
* `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
* `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
* `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
-/

set_option autoImplicit false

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

instance (V : X.Etale) : (overOf V).IsEquivalence where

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

theorem isIso_res_counit (F : EtSh Λ X) :
    IsIso ((res j Λ).map ((lshAdj j Λ).counit.app F)) := by
  have h := (lshAdj j Λ).right_triangle_components F
  have : IsIso ((lshAdj j Λ).unit.app ((res j Λ).obj F) ≫
      (res j Λ).map ((lshAdj j Λ).counit.app F)) := by
    rw [h]; exact IsIso.id _
  exact IsIso.of_isIso_comp_left ((lshAdj j Λ).unit.app ((res j Λ).obj F)) _

/-- **The counit `j_! j^* F ⟶ F` is an isomorphism on stalks over `U`.** -/
theorem isIso_stalk_counit (t : GeomPt U) (F : EtSh Λ X) :
    IsIso (((t.map j).stalkF Λ).map ((lshAdj j Λ).counit.app F)) := by
  have := isIso_res_counit j Λ F
  have : IsIso ((res j Λ ⋙ t.stalkF Λ).map ((lshAdj j Λ).counit.app F)) :=
    Functor.map_isIso (t.stalkF Λ) ((res j Λ).map ((lshAdj j Λ).counit.app F))
  exact (NatIso.isIso_map_iff (resStalkIso j Λ t) _).1 this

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

theorem graphTau_fac : graphTau i f ≫ graphSec i f = graphRho i f :=
  IsOpenImmersion.lift_fac _ _ _

theorem map_graphL_left' : ((etPull i).map (graphL i f)).left = graphTau i f := by
  rw [map_graphL_left, ← graphTau_fac, Category.assoc, graphSec_prU, Category.comp_id]

theorem map_graphR_eq : (etPull i).map (graphR i f) = (etPull i).map (graphL i f) ≫ f := by
  apply MorphismProperty.Over.Hom.ext
  rw [MorphismProperty.Comma.comp_left, map_graphR_left, map_graphL_left', ← graphTau_fac,
    Category.assoc, graphSec_prV]

theorem exists_graphTau_eq (x : ↥(pullback U.hom i)) : ∃ w, graphTau i f w = x := by
  have hx : pullback.fst (prodHom U V) i (graphSec i f x) ∈ SetLike.coe (graphOpens i f) := by
    rw [← Set.mem_preimage, graphOpens_spec]; exact ⟨x, rfl⟩
  rw [← Scheme.Opens.range_ι] at hx
  obtain ⟨o, ho⟩ := hx
  have h : (graphEt i f).hom o = i (pullback.snd (prodHom U V) i (graphSec i f x)) := by
    show ((graphOpens i f).ι ≫ prodHom U V) o = _
    rw [Scheme.Hom.comp_apply, ho, ← Scheme.Hom.comp_apply, pullback.condition,
      Scheme.Hom.comp_apply]
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback o _ h
  refine ⟨w, (graphSec i f).isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, graphTau_fac]
  apply (pullback.fst (prodHom U V) i).isClosedEmbedding.injective
  rw [← Scheme.Hom.comp_apply, graphRho, pullback.lift_fst, Scheme.Hom.comp_apply]
  exact (congrArg (graphOpens i f).ι hw1).trans ho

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

theorem liftMap_hit (q : Spec (.of B)) (hq : g ∉ q.asIdeal) :
    ∃ v, liftMap i e I eR hfst P W b0 g E v = b0 q := by
  have hr := PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
  obtain ⟨c, hc⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away g))) := by
    rw [hr]; exact hq
  have hE : Spec.map (CommRingCat.ofHom E.symm.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom E.toAlgHom.toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    show E.symm (E x) = x
    exact E.symm_apply_apply x
  have hd : Spec.map (CommRingCat.ofHom E.toAlgHom.toRingHom)
      (Spec.map (CommRingCat.ofHom E.symm.toAlgHom.toRingHom) c) = c := by
    rw [← Scheme.Hom.comp_apply, hE]; rfl
  obtain ⟨v, hv⟩ := toPB_surjective i e I eR hfst P
    ((pullbackSpecIso A (A ⧸ I) P.Ring).inv (Spec.map (CommRingCat.ofHom E.symm.toAlgHom.toRingHom) c))
  refine ⟨v, ?_⟩
  rw [liftMap, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
    Scheme.Hom.comp_apply, hv, Scheme.inv_hom_apply, hd]
  exact congrArg b0 hc

end Local

section Global

end Global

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

/-- The projection `F ⟶ F_Z`. -/
abbrev quotCutπ (V : X.Opens) (F : EtSh Λ X) : F ⟶ quotCut Λ V F := cokernel.π (openCutι Λ V F)

/-- **`F_S`**: `F` restricted to `S` and extended by zero. -/
def cut (S : Set X) (F : EtSh Λ X) : EtSh Λ X := openCut Λ (cutOpen S) (quotCut Λ (cutCompl S) F)

variable {Λ}

theorem isIso_stalk_openCutι (W : X.Opens) (F : EtSh Λ X) (s : GeomPt X) (hs : s.center ∈ W) :
    IsIso ((s.stalkF Λ).map (openCutι Λ W F)) := by
  obtain ⟨t, rfl⟩ := exists_map_eq W.ι s (by rw [W.range_ι]; exact hs)
  exact isIso_stalk_counit W.ι Λ t F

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

variable {X Y : Scheme.{u}} (E : EtSh Λ X ⥤ EtSh Λ Y) [E.Additive] [PreservesFiniteLimits E]
  [PreservesFiniteColimits E] (F : EtSh Λ X)

/-- `H^n(Y, E(cut S F))` (for `E = c.ext` this is `H^n_c(S, F)`). -/
abbrev HE (S : Set X) (n : ℕ) : Type u := H Λ (E.obj (cut Λ S F)) n

end ExcE

namespace Cpt

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

variable (Λ) in
/-- **`H^n_c(S, F) := H^n(P, i_* j_! (cut S F))`** for `S ⊆ X` locally closed. -/
abbrev Hc (S : Set X) (F : EtSh Λ X) (n : ℕ) : Type u := HE (c.ext Λ) F S n

end Cpt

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

theorem awayDehom_injective : Function.Injective (awayDehom (K := K)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (homogeneousSubmodule (Fin 2) K) (P1.X_mem K 0) x
  rw [awayDehom_mk] at hx
  have ha' : a.IsHomogeneous n := by simpa [mem_homogeneousSubmodule] using ha
  obtain rfl := eq_zero_of_dehom ha' hx
  ext
  rw [Away.val_mk, val_zero]
  exact Localization.mk_zero _

theorem awayDehom_surjective : Function.Surjective (awayDehom (K := K)) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    exact ⟨x + y, map_add _ _ _⟩
  | monomial n c =>
    have hmem : (C c * X 1 ^ n : MvPolynomial (Fin 2) K) ∈ homogeneousSubmodule (Fin 2) K (n • 1) := by
      rw [smul_eq_mul, mul_one, mem_homogeneousSubmodule]
      exact isHomogeneous_C_mul_X_pow c 1 n
    refine ⟨Away.mk (homogeneousSubmodule (Fin 2) K) (P1.X_mem K 0) n _ hmem, ?_⟩
    rw [awayDehom_mk, map_mul, map_pow, dehom_X1, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [dehom]

theorem awayDehom_fromZero (y : homogeneousSubmodule (Fin 2) K 0) :
    awayDehom (fromZeroRingHom (homogeneousSubmodule (Fin 2) K) _ y) = dehom y.1 := by
  have hy : (y.1 : MvPolynomial (Fin 2) K) ∈ homogeneousSubmodule (Fin 2) K (0 • 1) := by
    rw [zero_smul]
    exact y.2
  have he : fromZeroRingHom (homogeneousSubmodule (Fin 2) K) (Submonoid.powers (X 0 : MvPolynomial (Fin 2) K)) y =
      Away.mk (homogeneousSubmodule (Fin 2) K) (P1.X_mem K 0) 0 y.1 hy := by
    ext
    simp [fromZeroRingHom]
    rfl
  rw [he, awayDehom_mk]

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

/-! ### The generic point -/

/-! ### The point at infinity -/

/-- **The only point whose ideal contains `X₀` is `∞`.** -/
theorem P1.eq_infPt_of_X0_mem (x : P1 K) (h0 : (X 0 : MvPolynomial (Fin 2) K) ∈ x.asHomogeneousIdeal) :
    x = P1.infPt K := by
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.toIdeal_injective
  rw [P1.infPt_ideal, P1.infIdeal_toIdeal]
  refine le_antisymm (P1.le_span_X0 K x h0) ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact h0

/-! ### The chart `A^1_K ⊆ P^1_K` and its complement `{∞}` -/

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

theorem awayDehom'_mk (n : ℕ) (a : MvPolynomial (Fin 2) K)
    (ha : a ∈ homogeneousSubmodule (Fin 2) K (n • 1)) :
    awayDehom' (Away.mk (homogeneousSubmodule (Fin 2) K) (P1.X_mem K 1) n a ha) = dehom' a := by
  rw [awayDehom', RingHom.comp_apply]
  change Localization.awayLift _ _ _
    (Away.mk (homogeneousSubmodule (Fin 2) K) (P1.X_mem K 1) n a ha).val = _
  rw [Away.val_mk, Localization.awayLift_mk _ (X 1) a 1 (by rw [AlgHom.coe_toRingHom, dehom'_X1, one_mul]) n]
  simp

variable (K) in
/-- **The second chart `A^1_K ⟶ P^1_K`** (`t ↦ [t : 1]`). -/
def chartA1' : A1 K ⟶ P1 K :=
  Spec.map (CommRingCat.ofHom (awayDehom' (K := K))) ≫
    Proj.awayι (homogeneousSubmodule (Fin 2) K) (X 1) (P1.X_mem K 1) one_pos

end Chart1

section Cover

end Cover

end RamanujanPetersson.EtCompact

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

variable {X : Scheme.{u}}

variable (Λ : Type u) [CommRing Λ]

/-- `autHom_ptIso` on stalk functors: `τ` on `t` and its conjugate on `s` correspond under `ptIsoSheafFiber`. -/
theorem stalkAut_ptIso {s t : GeomPt X} (e : CategoryTheory.Over.mk s.pt ≅ CategoryTheory.Over.mk t.pt)
    (τ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of t.Ω)) (hτ : τ ≫ t.pt = t.pt)
    (hτs : (e.hom.left ≫ τ ≫ e.inv.left) ≫ s.pt = s.pt) :
    t.stalkAut Λ τ hτ ≫ (ptIsoSheafFiber Λ (GPtIso.ptIso e)).hom =
      (ptIsoSheafFiber Λ (GPtIso.ptIso e)).hom ≫ s.stalkAut Λ (e.hom.left ≫ τ ≫ e.inv.left) hτs := by
  change GrothendieckTopology.Point.Hom.sheafFiber (t.autHom τ hτ) ≫
      GrothendieckTopology.Point.Hom.sheafFiber (GPtIso.ptIso e).hom =
    GrothendieckTopology.Point.Hom.sheafFiber (GPtIso.ptIso e).hom ≫
      GrothendieckTopology.Point.Hom.sheafFiber (s.autHom (e.hom.left ≫ τ ≫ e.inv.left) hτs)
  rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ← GrothendieckTopology.Point.Hom.sheafFiber_comp,
    autHom_ptIso e τ hτ hτs]

end Pt

section Open

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

theorem eO_hom_left : (eO g y).hom.left = Spec.map (CommRingCat.ofHom ((sepO g y : SeparableClosure
    (X.residueField (g y)) →+* SeparableClosure (U.residueField y)))) := rfl

theorem eO_inv_left : (eO g y).inv.left = Spec.map (CommRingCat.ofHom (((sepO g y).symm : SeparableClosure
    (U.residueField y) →+* SeparableClosure (X.residueField (g y))))) := rfl

/-- `σ ∈ Gal(Ω_(g y)/κ(g y))` transported to `Ω_y` along `sepO`. -/
def galTrR (σ : Gal (g y)) : SeparableClosure (U.residueField y) ≃+* SeparableClosure (U.residueField y) :=
  (sepO g y).symm.trans (σ.toRingEquiv.trans (sepO g y))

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

variable (x0 G)

variable {x0 G} {b : (geomPtAt x0).point.fiber.obj V} {m : stalk Λ G x0}

theorem orbFun_val (hst : ∀ σ : Gal x0, (galAct x0 σ).app V b = b → galRep Λ G x0 σ m = m) (σ : Gal x0) :
    orbFun x0 G b m ((galAct x0 σ).app V b) = galRep Λ G x0 σ m := by
  have h : ∃ τ : Gal x0, (galAct x0 τ).app V b = (galAct x0 σ).app V b := ⟨σ, rfl⟩
  unfold orbFun
  rw [dif_pos h]
  have hτ := Classical.choose_spec h
  have hfix : (galAct x0 (σ⁻¹ * Classical.choose h)).app V b = b := by
    rw [galAct_mul, hτ, ← galAct_mul, inv_mul_cancel, galAct_one]
  rw [← mul_inv_cancel_left σ (Classical.choose h), galRep_mul_apply, hst _ hfix]

end RamanujanPetersson.EtCompact.RelFull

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

theorem psiAlg_apply {B' : Type u} [CommRing B'] [Algebra R B'] {V : (Spec (CommRingCat.of R)).Etale}
    (e : V.left ⟶ Spec (CommRingCat.of B'))
    (he : e ≫ Spec.map (CommRingCat.ofHom (algebraMap R B')) = V.hom) (a : (geomPtAt t).point.fiber.obj V)
    (c : B') : psiAlg t e he a c = (psi t e a).hom c :=
  rfl

end Gen

section Closed

end Closed

end RamanujanPetersson.EtCompact.ResPt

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

/-- `psiAlg` on a standard chart (the chart map is the identity). -/
def psiS (P : StandardEtalePair R) (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)) :
    @AlgHom R P.Ring (Om t) _ _ _ _ (chi t).hom.toAlgebra :=
  psiAlg t (B' := P.Ring) (V := specE R P.Ring) (𝟙 _) (Category.id_comp _) a'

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

/-- A prime of `integralClosure A Ω` over `t` exists (lying over). -/
theorem exists_PP : ∃ 𝔓 : Ideal (integralClosure A (genS A).Ω), 𝔓.IsPrime ∧
    𝔓.comap (algebraMap A (integralClosure A (genS A).Ω)) = RingHom.ker (chi t).hom := by
  have : (RingHom.ker (chi t).hom).IsPrime := RingHom.ker_isPrime _
  exact exists_prime_over (genS_inj A) _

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

theorem conjR_fix (σ : Gal (GenBr.genPt A)) (y : κ0 A) :
    conjR A σ (algebraMap (κ0 A) (SeparableClosure (κ0 A)) y) = algebraMap (κ0 A) (SeparableClosure (κ0 A)) y := by
  obtain ⟨r, rfl⟩ : ∃ r, (ptResidueIso (GenBr.genPt A)).hom.hom r = y :=
    ⟨(ptResidueIso (GenBr.genPt A)).inv.hom y,
      congrArg (fun f => f.hom y) (ptResidueIso (GenBr.genPt A)).inv_hom_id⟩
  rw [conjR_apply, ← sepE_algebraMap, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

end Conj

section Stab

end Stab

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

end Alg

end RamanujanPetersson.EtCompact.SepNbd

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.SepNbd RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.GPtIso

section Nbd

end Nbd

section Conj

variable (A : Type) [CommRing A] [IsDomain A]

/-- **Every `κ0 A`-automorphism of `Ω_genS` is a `conj σ`.** -/
theorem conj_surj (τ : SeparableClosure (κ0 A) ≃ₐ[κ0 A] SeparableClosure (κ0 A)) :
    ∃ σ : Gal (GenBr.genPt A), ∀ y, conjR A σ y = τ y := by
  refine ⟨AlgEquiv.ofRingEquiv (f := (sepE A).trans (τ.toRingEquiv.trans (sepE A).symm)) (fun r => ?_),
    fun y => ?_⟩
  · change (sepE A).symm (τ (sepE A (algebraMap _ _ r))) = algebraMap _ _ r
    rw [sepE_algebraMap, AlgEquiv.commutes, ← sepE_algebraMap, RingEquiv.symm_apply_apply]
  · change sepE A ((sepE A).symm (τ (sepE A ((sepE A).symm y)))) = τ y
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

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

theorem eInv_nat {W W' : X.Etale} (g : W' ⟶ W) (b : (geomPtAt (j u0)).point.fiber.obj W') :
    (comapPt j (geomPtAt u0)).fiber.map g ((openPtIso j u0).inv.hom.app W' b) =
      (openPtIso j u0).inv.hom.app W ((geomPtAt (j u0)).point.fiber.map g b) := by
  have h := ConcreteCategory.congr_hom ((openPtIso j u0).inv.hom.naturality g) b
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

theorem chainIso_hom : (chainIso j' i Λ G η).hom =
    (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).inv ≫
      ((geomPtAt η).stalkF Λ).map ((resAdj j' Λ).counit.app ((res i Λ).obj G)) ≫ (resTrIso i η Λ G).hom := rfl

end Chain

section Gen

variable (B : Type) [CommRing B] [IsDomain B]

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

/-- The chosen common generic point. -/
def genEta [Nonempty U'] : U' := (exists_gen A0 A j' i).choose

variable (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))

/-- `chainIso` moved to arbitrary points `x0 = j' η`, `x1 = i η`. -/
def trIso (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0) (h1 : i η = x1) :
    stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) x0 ≅ stalk Λ G x1 := by
  subst h0 h1
  exact chainIso j' i Λ G η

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

variable (Λ : Type u) [CommRing Λ] {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

/-- `resTrIso` is natural in the sheaf. -/
theorem resTrIso_natural {F F' : EtSh Λ X} (φ : F ⟶ F') :
    ((geomPtAt y).stalkF Λ).map ((res g Λ).map φ) ≫ (resTrIso g y Λ F').hom =
      (resTrIso g y Λ F).hom ≫ ((geomPtAt (g y)).stalkF Λ).map φ := by
  have r := resFib_natural g (geomPtAt y) Λ φ
  have e := (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv.naturality φ
  rw [resTrIso_hom, resTrIso_hom]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv.app F') r).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun f => resFib g (geomPtAt y) Λ F ≫ f) e).trans (Category.assoc _ _ _).symm)))

end Tr

section Chain

end Chain

section Gen

end Gen

section BC

end BC

section P1

end P1

end RamanujanPetersson.EtCompact.SpNat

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

theorem pushStkIso_hom (F : EtSh Λ U) : (pushStkIso j u F).hom =
    (resTrIso j u Λ ((push j Λ).obj F)).inv ≫ ((geomPtAt u).stalkF Λ).map ((resAdj j Λ).counit.app F) := rfl

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.PushStk

end

end

-- ===== S4.Def_RP_EtCompact_P1Clo =====
section

/-!
# S4-EtCompact, E3 (O7b): sheaves on `P¹` with zero generic stalk are acyclic

* `chart_hF`, **`chart_H`**: for an affine chart `f : Spec A ⟶ P¹` (`A` of finite type over `k = k̄`, dimension `≤ 1`),
  `H^(n+1)(Spec A, f^* Z) = 0` when `Z_η̄ = 0` (`Cech.H_eq_zero_of_closed` + `StkTr.isZero_res`);
* **`P1.H_closed`**: `H^(m+1)(P¹, Z) = 0` when `Z` has zero stalk at the generic point (`m = 0`: `P1.H1_closed`;
  `m ≥ 1`: Mayer-Vietoris over the two `A¹` charts and `G_m`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

theorem chart_hF (A : Type) [CommRing A] [IsDomain A] [Ring.KrullDimLE 1 A]
    (f : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion f] (Z : EtSh Λ (P1 k))
    (hη : IsZero (Cech.Mx Z (P1.genPt k))) (y : Spec (CommRingCat.of A))
    (hy : ¬ IsClosed ({y} : Set (Spec (CommRingCat.of A)))) : IsZero (Cech.Mx ((res f Λ).obj Z) y) := by
  obtain rfl := R1Gen.eq_genPt y hy
  refine StkTr.isZero_res f Z _ ?_
  rw [map_genPt k A f]
  exact hη

end RamanujanPetersson.EtCompact.CurveHn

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

/-- The counit `j_! j^* j_* G ⟶ j_* G`. -/
abbrev cnt (G : EtSh Λ U) : (lsh j Λ).obj ((res j Λ).obj ((push j Λ).obj G)) ⟶ (push j Λ).obj G :=
  (lshAdj j Λ).counit.app ((push j Λ).obj G)

end RamanujanPetersson.EtCompact.BdSeq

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

theorem pushGenIso_hom (F : EtSh Λ Y) : (pushGenIso j u0 F).hom =
    (resTrIso j u0 Λ ((push j Λ).obj F)).inv ≫ ((geomPtAt u0).stalkF Λ).map ((resAdj j Λ).counit.app F) := rfl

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

end Cnj

section Pw

end Pw

section Base

open Polynomial

variable (k : Type) [Field k] [IsAlgClosed k]

theorem hk_of_over {t : Spec (CommRingCat.of k[X])} (ht : IsClosed ({t} : Set (Spec (CommRingCat.of k[X]))))
    {Q : Ideal (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)}
    (hQt : Q.comap (algebraMap k[X] (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) = t.asIdeal) :
    ∀ a : k[X], ∃ c : k, a - algebraMap k k[X] c ∈
      Q.comap (algebraMap k[X] (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) := by
  rw [hQt]
  exact res_const_of_closed k t ht

end Base

end RamanujanPetersson.AbsWild

end

end


