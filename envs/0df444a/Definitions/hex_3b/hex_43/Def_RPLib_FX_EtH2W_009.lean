-- Prove2me | Definitions.hex_3b.hex_43.Def_RPLib_FX_EtH2W_009
-- name    : RPLib_FX_EtH2W_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:19:59.722523+00:00
-- url     : https://prove2.me/theorems/3b439925-1773-5195-921d-9b97f0ab4f55
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 009
-- statement:
--   File 009 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Lsh`: S4-EtSheaves, part 12: extension by zero `j_!`
--   * `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
--   * `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
--   * `S4.Def_RP_EtSheaves_LiftSch`: S4-EtSheaves, part 18: base change along a closed immersion is cover dense
--   * `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
--   * `S4.Def_RP_EtCompact_CutMap`: S4-EtCompact, part 4: maps between cut sheaves
--   * `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
--   * `S4.Def_RP_EtCompact_A1`: S4-EtCompact, part 12: the affine line inside `P^1` (O6, explicit compactifications)
--   * `S4.Def_RP_EtCompact_P1Pts`: S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)
--   * `S4.Def_RP_EtCompact_Spread`: S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse
--   * `S4.Def_RP_EtCompact_A1Hc`: S4-EtCompact, part 29: `H^*_c(A^1, Λ)` inside `P^1` (O8a, file 3)
--   * `S4.Def_RP_EtCompact_P1Cover`: S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)
--   * `S4.Def_RP_EtCompact_MV`: S4-EtCompact: the Mayer-Vietoris sequence for a Zariski cover (O8c, file M1)
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
--   * `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
--   * `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_PPRes`: S4-EtCompact (b3d): the residue ring of `𝔓` over a closed point is the image of `A`
--   * `S4.Def_RP_AbsWild_Res`: S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`
--   * `S4.Def_RP_AbsWild_Loc`: S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`
--   * `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
--   * `S4.Def_RP_EtH2W_LocVan`: S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants
--   * `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
--   * `S4.Def_RP_EtPBC_A_O2E1`: S4-EtPBC-A, O2 C-plan S4a: rings of finite type and unramified over a Dedekind domain
--   * `S4.Def_RP_EtPBC_A_O2N1a`: S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`
--   * `S4.Def_RP_EtPBC_A_O2Km3`: S4-EtPBC-A, O2 M6 (O2Km3): an etale algebra over a PID splits into Dedekind domains
--   * `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
--   * `S4.Def_RP_EtH2W_Thm`: S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts
--   * `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
--   * `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_1d.hex_56.Def_RPLib_FX_EtH2W_008

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 009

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
* `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
* `S4.Def_RP_EtSheaves_LiftSch`: S4-EtSheaves, part 18: base change along a closed immersion is cover dense
* `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
* `S4.Def_RP_EtCompact_CutMap`: S4-EtCompact, part 4: maps between cut sheaves
* `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
* `S4.Def_RP_EtCompact_A1`: S4-EtCompact, part 12: the affine line inside `P^1` (O6, explicit compactifications)
* `S4.Def_RP_EtCompact_P1Pts`: S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)
* `S4.Def_RP_EtCompact_Spread`: S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse
* `S4.Def_RP_EtCompact_A1Hc`: S4-EtCompact, part 29: `H^*_c(A^1, Λ)` inside `P^1` (O8a, file 3)
* `S4.Def_RP_EtCompact_P1Cover`: S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)
* `S4.Def_RP_EtCompact_MV`: S4-EtCompact: the Mayer-Vietoris sequence for a Zariski cover (O8c, file M1)
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
* `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
* `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_PPRes`: S4-EtCompact (b3d): the residue ring of `𝔓` over a closed point is the image of `A`
* `S4.Def_RP_AbsWild_Res`: S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`
* `S4.Def_RP_AbsWild_Loc`: S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`
* `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
* `S4.Def_RP_EtH2W_LocVan`: S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants
* `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
* `S4.Def_RP_EtPBC_A_O2E1`: S4-EtPBC-A, O2 C-plan S4a: rings of finite type and unramified over a Dedekind domain
* `S4.Def_RP_EtPBC_A_O2N1a`: S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`
* `S4.Def_RP_EtPBC_A_O2Km3`: S4-EtPBC-A, O2 M6 (O2Km3): an etale algebra over a PID splits into Dedekind domains
* `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
* `S4.Def_RP_EtH2W_Thm`: S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts
* `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
* `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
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

variable (Λ : Type u) [CommRing Λ]

/-- **Stalks of `j_!` on `U`** (`j` mono, e.g. an open immersion): `(j_! G)_(t ≫ j) ≅ G_t`. -/
def lshStalkIso [Mono j] (t : GeomPt U) :
    lsh j Λ ⋙ (t.map j).stalkF Λ ≅ t.stalkF Λ :=
  ((conjugateIsoEquiv
      ((lshAdj j Λ).comp ((t.map j).point.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)))
      ((lshPt j t).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ))).symm (Iso.refl _)).symm ≪≫
    ptIsoSheafFiber Λ (lshPtIso j t)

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

instance (V : X.Etale) : Small.{u} (HomOver F G V) := by
  have h : IsGrothendieckAbelian.{u} (EtSh Λ V.left) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology V.left (ModuleCat.{u} Λ)
  have : LocallySmall.{u} (EtSh Λ V.left) := h.locallySmall
  exact (small_congr (homOverEquiv F G V)).2 (@LocallySmall.hom_small _ _ this _ _)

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

/-- `Hom(M_V, G|_V) ≃ Hom_Λ(M, G(V))`: precompose with the unit, evaluate at the terminal `V`. -/
def homConstEquiv (V : X.Etale) : HomOver (constSh Λ X M) G V ≃ₗ[Λ] (M ⟶ G.obj.obj (op V)) :=
  LinearEquiv.ofBijective
    { toFun := fun α => constUnit M V ≫ α.app (op (Over.mk (𝟙 V)))
      map_add' := fun α β => by
        simp only [NatTrans.app_add]
        exact Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun c α => by
        simp only [NatTrans.app_smul, RingHom.id_apply]
        exact Linear.comp_smul _ _ _ _ _ _ }
    (by
      have h := ((constantPresheafAdj (ModuleCat.{u} Λ) (Over.mkIdTerminal (X := V))).homEquiv
        M ((Over.forget V).op ⋙ G.obj)).bijective.comp (bijective_constUnitOver_comp M G V)
      have e : (fun α : HomOver (constSh Λ X M) G V => constUnit M V ≫ α.app (op (Over.mk (𝟙 V)))) =
          ((constantPresheafAdj (ModuleCat.{u} Λ) (Over.mkIdTerminal (X := V))).homEquiv
            M ((Over.forget V).op ⋙ G.obj)) ∘ (fun α => constUnitOver M V ≫ α) :=
        funext fun α => (homEquiv_constUnitOver M G V α).symm
      show Function.Bijective (fun α : HomOver (constSh Λ X M) G V =>
        constUnit M V ≫ α.app (op (Over.mk (𝟙 V))))
      rw [e]
      exact h)

theorem homConstEquiv_apply (V : X.Etale) (α : HomOver (constSh Λ X M) G V) :
    homConstEquiv M G V α = constUnit M V ≫ α.app (op (Over.mk (𝟙 V))) := rfl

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

end Local

section Global

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- **Pointwise cover density**: every point of an etale `Z`-scheme is hit by a map from the
base change of an etale `X`-scheme. -/
theorem exists_etPull_hit (W : Z.Etale) (w : W.left) :
    ∃ (V : X.Etale) (a : (etPull i).obj V ⟶ W) (v : ((etPull i).obj V).left), a.left v = w := by
  let 𝒰 := X.affineOpenCover
  set j := 𝒰.idx (i (W.hom w)) with hj
  obtain ⟨a0, ha0⟩ := 𝒰.covers (i (W.hom w))
  let e := 𝒰.f j
  obtain ⟨I, eR, hfst⟩ := IsClosedImmersion.Spec_iff.1
    (inferInstance : IsClosedImmersion (pullback.fst e i))
  have hfst' : pullback.fst e i =
      eR.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝒰.X j) (𝒰.X j ⧸ I))) := by
    rw [hfst, Ideal.Quotient.algebraMap_eq]
  obtain ⟨z0, hz0, hz0'⟩ := Scheme.Pullback.exists_preimage_pullback (f := e) (g := i) a0
    (W.hom w) ha0
  obtain ⟨w0, hw0, hw0'⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom)
    (g := pullback.snd e i) w z0 hz0'.symm
  let 𝒱 := (pullback W.hom (pullback.snd e i)).affineOpenCover
  set k := 𝒱.idx w0 with hk
  obtain ⟨q, hq⟩ := 𝒱.covers w0
  let b1 := 𝒱.f k
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (b1 ≫ pullback.snd _ _ ≫ eR.hom)
  let _ : Algebra (𝒰.X j ⧸ I) (𝒱.X k) := ψ.hom.toAlgebra
  have hEt : Etale (Spec.map ψ) := by rw [hψ]; infer_instance
  have : Algebra.Etale (𝒰.X j ⧸ I) (𝒱.X k) :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hEt)
  have hqe : q ∈ Algebra.etaleLocus (𝒰.X j ⧸ I) (𝒱.X k) := by
    rw [Algebra.etaleLocus_eq_univ_iff_etale.2 inferInstance]; trivial
  have : Algebra.IsEtaleAt (𝒰.X j ⧸ I) q.asIdeal := hqe
  obtain ⟨g, hg, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := 𝒰.X j ⧸ I) q.asIdeal
  obtain ⟨P, ⟨E⟩⟩ := exists_lift_standardEtale (A := 𝒰.X j)
    (R := 𝒰.X j ⧸ I) Ideal.Quotient.mk_surjective (Localization.Away g)
  let b0 := b1 ≫ pullback.fst W.hom (pullback.snd e i)
  have hb : b0 ≫ W.hom = Spec.map (CommRingCat.ofHom (algebraMap (𝒰.X j ⧸ I) (𝒱.X k))) ≫
      eR.inv ≫ pullback.snd e i := by
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap (𝒰.X j ⧸ I) (𝒱.X k))) = Spec.map ψ := rfl
    rw [h1, hψ]
    simp only [b0, Category.assoc, pullback.condition, Iso.hom_inv_id_assoc]
  obtain ⟨v, hv⟩ := liftMap_hit (A := 𝒰.X j) (B := 𝒱.X k) i e I eR hfst' P W b0 g E q hg
  refine ⟨liftEt e P, MorphismProperty.Over.homMk (liftMap (A := 𝒰.X j) (B := 𝒱.X k) i e I eR hfst' P W b0 g E)
    (liftMap_w (A := 𝒰.X j) (B := 𝒱.X k) i e I eR hfst' P W b0 hb g E), v, ?_⟩
  show liftMap (A := 𝒰.X j) (B := 𝒱.X k) i e I eR hfst' P W b0 g E v = w
  rw [hv]
  show (b1 ≫ pullback.fst W.hom (pullback.snd e i)) q = w
  rw [Scheme.Hom.comp_apply]
  exact (congrArg (pullback.fst W.hom (pullback.snd e i)) hq).trans hw0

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

/-- `j_!` is exact for an open immersion `j`. -/
theorem lsh_map_exact (S : ShortComplex (EtSh Λ U)) (hS : S.Exact) :
    (S.map (lsh j Λ)).Exact := by
  rw [exact_iff_stalk]
  intro x
  by_cases hx : (geomPtAt x).center ∈ Set.range j
  · obtain ⟨t, ht⟩ := exists_map_eq j (geomPtAt x) hx
    rw [← ht]
    exact exact_stalk_of_natIso Λ _ _ (lshStalkIso j Λ t) S hS
  · exact exact_stalk_of_isZero Λ _ (fun G => lsh_stalk_isZero j Λ (geomPtAt x) hx G) S

instance lsh_preservesHomology : (lsh j Λ).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (lsh_map_exact Λ j)

instance lsh_preservesFiniteLimits : PreservesFiniteLimits (lsh j Λ) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance lsh_preservesMonomorphisms : (lsh j Λ).PreservesMonomorphisms :=
  Functor.preservesMonomorphisms_of_map_exact _ (lsh_map_exact Λ j)

end Open

end RamanujanPetersson.EtCompact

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

section OpenLe

variable {W W' : X.Opens} (h : W' ≤ W)

/-- The inclusion `j_{W'!} G|_{W'} ⟶ j_{W!} G|_W` for opens `W' ≤ W`. -/
def openCutLe (G : EtSh Λ X) : openCut Λ W' G ⟶ openCut Λ W G :=
  Abelian.monoLift (openCutι Λ W G) (openCutι Λ W' G) (openCutι_comp_quotCutπ h G)

@[reassoc (attr := simp)]
theorem openCutLe_comp (G : EtSh Λ X) : openCutLe h G ≫ openCutι Λ W G = openCutι Λ W' G :=
  Abelian.monoLift_comp _ _ _

end OpenLe

section QuotLe

end QuotLe

section OpenMap

end OpenMap

end RamanujanPetersson.EtCompact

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

instance ext_preservesFiniteLimits : PreservesFiniteLimits (c.ext Λ) := inferInstance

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

/-- **`K[X₀, X₁]_(X₀) ≃+* K[t]`.** -/
def awayEquivPoly : Away (homogeneousSubmodule (Fin 2) K) (X 0 : MvPolynomial (Fin 2) K) ≃+* Polynomial K :=
  RingEquiv.ofBijective awayDehom ⟨awayDehom_injective, awayDehom_surjective⟩

instance isIso_ofHom_awayDehom : IsIso (CommRingCat.ofHom (awayDehom (K := K))) :=
  (RingEquiv.toCommRingCatIso (awayEquivPoly (K := K))).isIso_hom

instance isOpenImmersion_chartA1 : IsOpenImmersion (chartA1 K) := by
  unfold chartA1
  infer_instance

variable (K) in
/-- The chart lies over `Spec K`. -/
theorem chartA1_toSpecK : chartA1 K ≫ P1.toSpecK K = A1.toSpecK K := by
  rw [chartA1, P1.toSpecK, P1.chart0, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp, A1.toSpecK]
  congr 1
  ext c : 2
  change awayDehom (fromZeroRingHom _ _ (algebraMap K (homogeneousSubmodule (Fin 2) K 0) c)) = Polynomial.C c
  rw [awayDehom_fromZero]
  simp [dehom]

variable (K) in
/-- **The compactification `A^1_K ⊆ P^1_K → Spec K`** (closure `Z = P^1_K`, `i = 𝟙`). -/
def A1.cpt : Cpt (A1.toSpecK K) where
  P := P1 K
  Z := P1 K
  j := chartA1 K
  i := 𝟙 _
  fbar := P1.toSpecK K
  isOpenImmersion_j := inferInstance
  isClosedImmersion_i := inferInstance
  isProper_fbar := inferInstance
  comm := by rw [Category.id_comp]; exact chartA1_toSpecK K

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

/-! ### The chart `A^1_K ⊆ P^1_K` and its complement `{∞}` -/

theorem P1.opensRange_chartA1 :
    (chartA1 K).opensRange = Proj.basicOpen (homogeneousSubmodule (Fin 2) K) (X 0) :=
  (Scheme.Hom.opensRange_comp_of_isIso (Spec.map (CommRingCat.ofHom (awayDehom (K := K))))
    (P1.chart0 K)).trans (Proj.opensRange_awayι ..)

theorem P1.mem_range_chartA1_iff (x : P1 K) : x ∈ (chartA1 K).opensRange ↔ x ≠ P1.infPt K := by
  rw [P1.opensRange_chartA1, Proj.mem_basicOpen]
  constructor
  · rintro h rfl
    exact h (P1.X0_mem_infPt K)
  · intro h h0
    exact h (P1.eq_infPt_of_X0_mem K x h0)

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

/-- **A local lift of `1` gives a section of `g` over `V`.** -/
theorem exists_section {P : EtSh Λ X} (g : P ⟶ unitSh Λ X) (V : X.Etale) (s : P.obj.obj (op V))
    (hs : (g.hom.app (op V)).hom s = (constUnit (ModuleCat.of Λ Λ) V).hom 1) :
    ∃ β : (pull V.hom Λ).obj (unitSh Λ X) ⟶ (pull V.hom Λ).obj P, β ≫ (pull V.hom Λ).map g = 𝟙 _ := by
  obtain ⟨α, hαt⟩ : ∃ α, homConstEquiv (ModuleCat.of Λ Λ) P V α =
      ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ s) := ⟨_, LinearEquiv.apply_symm_apply _ _⟩
  have hα : α ≫ Functor.whiskerLeft (Over.forget V).op g.hom = 𝟙 _ := by
    apply (homConstEquiv (ModuleCat.of Λ Λ) (unitSh Λ X) V).injective
    rw [homConstEquiv_apply, homConstEquiv_apply]
    have h1 : homConstEquiv (ModuleCat.of Λ Λ) P V α ≫ g.hom.app (op V) = constUnit (ModuleCat.of Λ Λ) V := by
      rw [hαt]
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply,
        one_smul]
      exact hs
    rw [homConstEquiv_apply] at h1
    exact (Category.assoc _ _ _).symm.trans (h1.trans (Category.comp_id _).symm)
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : (res V.hom Λ).obj (unitSh Λ X) ⟶ (res V.hom Λ).obj P,
      β₀ ≫ (res V.hom Λ).map g = 𝟙 _ :=
    ⟨homOverEquiv (unitSh Λ X) P V α, Sheaf.hom_ext (NatTrans.ext (funext fun W =>
      congrArg (fun γ => NatTrans.app γ (op ((overOf V).obj W.unop))) hα))⟩
  refine ⟨(pullIsoRes V.hom Λ).hom.app (unitSh Λ X) ≫ β₀ ≫ (pullIsoRes V.hom Λ).inv.app P, ?_⟩
  rw [Category.assoc, Category.assoc, ← (pullIsoRes V.hom Λ).inv.naturality g, ← Category.assoc β₀, hβ₀,
    Category.id_comp, Iso.hom_inv_id_app]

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

@[reassoc (attr := simp)]
theorem lshToOpenCut_comp (G : EtSh Λ X) :
    lshToOpenCut j G ≫ openCutι Λ j.opensRange G = (lshAdj j Λ).counit.app G :=
  Abelian.monoLift_comp _ _ _

instance isIso_lshToOpenCut (G : EtSh Λ X) : IsIso (lshToOpenCut j G) := by
  rw [isIso_iff_stalk]
  intro x
  by_cases hx : x ∈ Set.range j
  · have h1 := isIso_stalk_openCutι j.opensRange G (geomPtAt x) (center_mem_opensRange j hx)
    obtain ⟨t, ht⟩ := exists_map_eq j (geomPtAt x) (mem_center_geomPtAt hx)
    have h2 : IsIso (((geomPtAt x).stalkF Λ).map ((lshAdj j Λ).counit.app G)) := by
      rw [← ht]
      exact isIso_stalk_counit j Λ t G
    have h3 : IsIso (((geomPtAt x).stalkF Λ).map (lshToOpenCut j G) ≫
        ((geomPtAt x).stalkF Λ).map (openCutι Λ j.opensRange G)) := by
      rw [← Functor.map_comp, lshToOpenCut_comp]
      exact h2
    exact IsIso.of_isIso_comp_right _ (((geomPtAt x).stalkF Λ).map (openCutι Λ j.opensRange G))
  · exact isIso_of_zero_zero _ (lsh_stalk_isZero j Λ _ (not_mem_center_geomPtAt hx) _)
      (isZero_stalk_openCut j.opensRange G _ (center_not_mem_opensRange j hx))

/-- **`j_! j^* G ≅ openCut (range j) G`** for an open immersion `j`. -/
def lshResIso (G : EtSh Λ X) : (lsh j Λ).obj ((res j Λ).obj G) ≅ openCut Λ j.opensRange G :=
  asIso (lshToOpenCut j G)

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

instance isIso_ofHom_awayDehom' : IsIso (CommRingCat.ofHom (awayDehom' (K := K))) :=
  (RingEquiv.toCommRingCatIso
    (RingEquiv.ofBijective awayDehom' ⟨awayDehom'_injective, awayDehom'_surjective⟩)).isIso_hom

instance isOpenImmersion_chartA1' : IsOpenImmersion (chartA1' K) := by
  unfold chartA1'
  infer_instance

end Chart1

section Cover

variable (K : Type u) [Field K]

theorem P1.opensRange_chartA1' :
    (chartA1' K).opensRange = Proj.basicOpen (homogeneousSubmodule (Fin 2) K) (X 1) :=
  (Scheme.Hom.opensRange_comp_of_isIso (Spec.map (CommRingCat.ofHom (awayDehom' (K := K)))) _).trans
    (Proj.opensRange_awayι ..)

instance P1.preconnected_inter :
    PreconnectedSpace ((chartA1 K).opensRange ⊓ (chartA1' K).opensRange).toScheme := by
  have h : _root_.IsPreconnected (((chartA1 K).opensRange ⊓ (chartA1' K).opensRange : (P1 K).Opens) : Set (P1 K)) :=
    ((IrreducibleSpace.isIrreducible_univ (P1 K)).isPreirreducible.open_subset
      ((chartA1 K).opensRange ⊓ (chartA1' K).opensRange).isOpen (Set.subset_univ _)).isPreconnected
  exact Subtype.preconnectedSpace h

end Cover

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_MV =====
section

/-!
# S4-EtCompact: the Mayer-Vietoris sequence for a Zariski cover (O8c, file M1)

* `mvS F U V`: the short complex `j_{U⊓V!}F ⟶ j_{U!}F ⊞ j_{V!}F ⟶ F`; **`mvS_shortExact`** when `U ∪ V = X`.
* `subsingleton_ext_biprod`, **`precomp_extClass_bijective`**: `Ext` out of a biproduct; the connecting map of the
  contravariant `Ext` sequence is bijective when the middle terms vanish.
* `cutExt j G n : Ext^n(j_{U!}Λ_U, G) ≃ H^n(U, G|_U)`, `cutH j n`, `cutHOpen W n`.
* **`P1.h2Equiv`**: `H^2(P^1, Λ) ≃ H^1(U ⊓ V, Λ)` for the two standard charts, when `H^1(A^1, Λ) = H^2(A^1, Λ) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe w v u

section ExtGen

end ExtGen

section MV

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- **The Mayer-Vietoris short complex** `j_{U⊓V!}F ⟶ j_{U!}F ⊞ j_{V!}F ⟶ F`. -/
abbrev mvS (F : EtSh Λ X) (U V : X.Opens) : ShortComplex (EtSh Λ X) :=
  ShortComplex.mk (biprod.lift (openCutLe (inf_le_left : U ⊓ V ≤ U) F)
      (-openCutLe (inf_le_right : U ⊓ V ≤ V) F))
    (biprod.desc (openCutι Λ U F) (openCutι Λ V F)) (by
      rw [biprod.lift_desc, Preadditive.neg_comp, openCutLe_comp, openCutLe_comp, add_neg_cancel])

end MV

section Cut

end Cut

section CutOpen

end CutOpen

section P1

end P1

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

end Pt

section Open

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

/-- **The Galois transport** `Gal(g y) → Gal(y)` along the open immersion `g`. -/
def galTr (σ : Gal (g y)) : Gal y :=
  AlgEquiv.ofRingEquiv (f := galTrR g y σ) (fun r => galTrR_fix g y σ r)

theorem galTr_apply (σ : Gal (g y)) (x : SeparableClosure (U.residueField y)) :
    galTr g y σ x = sepO g y (σ ((sepO g y).symm x)) := rfl

/-- `galTr` is a group homomorphism. -/
def galTrHom : Gal (g y) →* Gal y where
  toFun := galTr g y
  map_one' := AlgEquiv.ext fun x => (sepO g y).apply_symm_apply x
  map_mul' σ ρ := AlgEquiv.ext fun x =>
    congrArg (fun z => sepO g y (σ z)) ((sepO g y).symm_apply_apply (ρ ((sepO g y).symm x))).symm

theorem galTr_left (σ : Gal (g y)) :
    (eO g y).hom.left ≫ galSpec (g y) σ ≫ (eO g y).inv.left = galSpec y (galTr g y σ) := by
  change Spec.map (CommRingCat.ofHom (sepO g y : SeparableClosure (X.residueField (g y)) →+*
      SeparableClosure (U.residueField y))) ≫ galSpec (g y) σ ≫ Spec.map (CommRingCat.ofHom
      ((sepO g y).symm : SeparableClosure (U.residueField y) →+* SeparableClosure (X.residueField (g y)))) =
    galSpec y (galTr g y σ)
  rw [galSpec, galSpec, ← Spec.map_comp, ← Spec.map_comp]
  rfl

variable (Λ : Type u) [CommRing Λ]

/-- **Galois equivariance of `resTrIso`**: `galRep (g^* F) y (galTr σ)` corresponds to `galRep F (g y) σ`. -/
theorem stalkAut_resTr (F : EtSh Λ X) (σ : Gal (g y)) :
    ((geomPtAt y).stalkAut Λ (galSpec y (galTr g y σ)) (galSpec_comp y _)).app ((res g Λ).obj F) ≫
        (resTrIso g y Λ F).hom =
      (resTrIso g y Λ F).hom ≫ ((geomPtAt (g y)).stalkAut Λ (galSpec (g y) σ) (galSpec_comp (g y) σ)).app F := by
  have hτs : ((eO g y).hom.left ≫ galSpec (g y) σ ≫ (eO g y).inv.left) ≫ ((geomPtAt y).map g).pt =
      ((geomPtAt y).map g).pt := by
    rw [galTr_left]
    exact map_aut g (geomPtAt y) (galSpec_comp y _)
  have hP := stalkAut_ptIso Λ (eO g y) (galSpec (g y) σ) (galSpec_comp (g y) σ) hτs
  have hP' : (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv ≫
      (geomPtAt (g y)).stalkAut Λ (galSpec (g y) σ) (galSpec_comp (g y) σ) =
      ((geomPtAt y).map g).stalkAut Λ _ hτs ≫ (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv := by
    erw [Iso.inv_comp_eq, ← Category.assoc, ← hP, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hA := resFib_stalkAut g (geomPtAt y) Λ (galSpec_comp y (galTr g y σ)) F
  have hC := stalkAut_congr Λ ((geomPtAt y).map g) (map_aut g (geomPtAt y) (galSpec_comp y (galTr g y σ))) hτs
    (galTr_left g y σ).symm
  rw [resTrIso_hom]
  erw [← Category.assoc, hA, hC, Category.assoc, ← NatTrans.comp_app, ← hP', NatTrans.comp_app, Category.assoc]
  rfl

end Open

end RamanujanPetersson.EtCompact.GalTr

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

theorem galH_eS (σ : Gal (GenBr.genPt A)) : galH A σ ≫ (eS A).inv = (eS A).inv ≫ conjH A σ := by
  apply CategoryTheory.Over.OverMorphism.ext
  have h := conj_left A σ
  rw [← eS_inv_left A] at h
  exact h

/-- **Conjugation across `etaS`**: `σ` on `η̄` corresponds to `conj σ` on `genS`. -/
theorem autHom_etaS (σ : Gal (GenBr.genPt A)) :
    (geomPtAt (GenBr.genPt A)).autHom (galSpec (GenBr.genPt A) σ) (galSpec_comp (GenBr.genPt A) σ) ≫ etaS A =
      etaS A ≫ (genS A).autHom (Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) :
        (genS A).Ω →+* (genS A).Ω))) (tau_w (genS A) (genS_pt A) (conj A σ)) := by
  apply GrothendieckTopology.Point.hom_ext
  ext U a
  have h : ∀ a' : CategoryTheory.Over.mk (genS A).pt ⟶ (Scheme.Etale.forget (Spec (CommRingCat.of A))).obj U,
      galH A σ ≫ (eS A).inv ≫ a' = (eS A).inv ≫ conjH A σ ≫ a' := fun a' => by
    rw [← Category.assoc, galH_eS, Category.assoc]
  exact h a

end Conj

section Stab

variable (A : Type) [CommRing A] [IsDomain A] (t : Spec (CommRingCat.of A))

/-- The stabilizer of `PP A t` (decomposition group = inertia group: the residue field at `t` is `k`). -/
def stabPP : Subgroup ((genS A).Ω ≃ₐ[A] (genS A).Ω) where
  carrier := {σ | ∀ b, galB σ b ∈ PP A t ↔ b ∈ PP A t}
  mul_mem' {σ τ} hσ hτ := by
    have hσ' : ∀ b, galB σ b ∈ PP A t ↔ b ∈ PP A t := hσ
    have hτ' : ∀ b, galB τ b ∈ PP A t ↔ b ∈ PP A t := hτ
    intro b
    have e : galB (σ * τ) b = galB σ (galB τ b) := Subtype.ext rfl
    rw [e]
    exact (hσ' _).trans (hτ' b)
  one_mem' := by
    intro b
    have e : galB (1 : (genS A).Ω ≃ₐ[A] (genS A).Ω) b = b := Subtype.ext rfl
    rw [e]
  inv_mem' {σ} hσ := by
    have hσ' : ∀ b, galB σ b ∈ PP A t ↔ b ∈ PP A t := hσ
    intro b
    have e : galB σ (galB σ⁻¹ b) = b := Subtype.ext (σ.apply_symm_apply (b : (genS A).Ω))
    have h := hσ' (galB σ⁻¹ b)
    rw [e] at h
    exact h.symm

theorem mem_stabPP (σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) :
    σ ∈ stabPP A t ↔ ∀ b, galB σ b ∈ PP A t ↔ b ∈ PP A t := Iff.rfl

/-- **The inertia subgroup** of `Gal(Ω_η/κ(η))` at the closed point `t` (through `conjHom`). -/
def II : Subgroup (Gal (GenBr.genPt A)) := (stabPP A t).comap (conjHom A)

theorem mem_II (σ : Gal (GenBr.genPt A)) :
    σ ∈ II A t ↔ ∀ b, galB (conj A σ) b ∈ PP A t ↔ b ∈ PP A t := Iff.rfl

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

end Push

section Orbit

end Orbit

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

/-- On a chart with one generic prime, a section of `j_* G` with one vanishing generic germ is zero. -/
theorem restr_zero_of_uniq [Nonempty U] {Λ : Type} [CommRing Λ] {G : EtSh Λ U} (hG : IsLocConst Λ G)
    {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap A B) = ⊥ →
      P₂.asIdeal.comap (algebraMap A B) = ⊥ → P₁ = P₂)
    (b₀ : (geomPtAt (GenBr.genPt A)).point.fiber.obj (LT.specEt A B))
    (z : ((push j Λ).obj G).obj.obj (op (LT.specEt A B)))
    (hz : ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber (LT.specEt A B) b₀ ((push j Λ).obj G).obj).hom z = 0) :
    z = 0 := by
  obtain ⟨u0, hu0, hgen⟩ := exists_gen_open A j
  have key : ∀ x : Spec (CommRingCat.of A), x = GenBr.genPt A →
      ∀ b : (geomPtAt x).point.fiber.obj (LT.specEt A B),
        ((geomPtAt x).point.toPresheafFiber (LT.specEt A B) b ((push j Λ).obj G).obj).hom z = 0 := by
    rintro x rfl b
    exact germs_zero_of_uniq A ((push j Λ).obj G) huniq b₀ z hz b
  exact push_eq_zero j u0 hgen hG (LT.specEt A B) z (key _ hu0)

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_StkEq =====
section

/-!
# S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`

`k = k̄`, `A` a normal noetherian domain of finite type over `k`, `t` a closed point of `Spec A`, `j : U ⟶ Spec A` a
nonempty open, `G` lisse on `U`, `M = (j_* G)_η̄` the generic stalk with its `Gal(η)`-action, `II A t` the inertia
group at `t` (SpInv).

* `invII A t F`: the `II A t`-invariants of the generic stalk of `F`.
* `spInv`: the specialization map `F_t̄ → F_η̄` into the invariants (C2: `galRep_spEta`).
* **`stalkEquiv`** (b2): for `F = j_* G` it is a linear equivalence (C3 `spEta_injective`, C4 `fixed_mem_range`).
* `stalkEquiv_germ` (C5): on germs of sections it is the generic germ (`spEta_germ`); for a section over `Spec A`
  (i.e. `y ∈ H⁰(U, G)`) this is the inclusion `M^{π₁} ⊆ M^{II}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

/-- The `II A t`-invariants of the generic stalk. -/
def invII (F : EtSh Λ (Spec (CommRingCat.of A))) : Submodule Λ (stalk Λ F (GenBr.genPt A)) where
  carrier := {m | ∀ σ ∈ II A t, galRep Λ F (GenBr.genPt A) σ m = m}
  add_mem' {a b} ha hb σ hσ := by
    rw [map_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := map_zero _
  smul_mem' c a ha σ hσ := by
    rw [map_smul, ha σ hσ]

theorem mem_invII (F : EtSh Λ (Spec (CommRingCat.of A))) (m : stalk Λ F (GenBr.genPt A)) :
    m ∈ invII A t F ↔ ∀ σ ∈ II A t, galRep Λ F (GenBr.genPt A) σ m = m :=
  Iff.rfl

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

end Gen

section Chart

open RamanujanPetersson.EtCompact.RelFull

end Chart

section P1

open RamanujanPetersson.EtCompact.RelFull

variable (k : Type) [Field k]

/-- A chart `A¹ ⟶ P¹` whose image contains `s`. -/
def p1Chart (s : P1 k) : A1 k ⟶ P1 k := by
  classical exact if s ∈ (chartA1 k).opensRange then chartA1 k else chartA1' k

instance (s : P1 k) : IsOpenImmersion (p1Chart k s) := by
  unfold p1Chart
  split_ifs <;> infer_instance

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

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

/-- **`galTr` is an isomorphism of groups.** -/
def galTrEquiv : Gal (g y) ≃* Gal y where
  toFun := galTr g y
  invFun := galTrInv g y
  left_inv σ := AlgEquiv.ext fun x => by
    rw [galTrInv_apply, galTr_apply, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  right_inv τ := AlgEquiv.ext fun x => by
    rw [galTr_apply, galTrInv_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  map_mul' a b := (galTrHom g y).map_mul a b

end Equiv

section Chain

end Chain

section Gen

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_PPRes =====
section

/-!
# S4-EtCompact (b3d): the residue ring of `𝔓` over a closed point is the image of `A`

**`PP_res`**: for `k = k̄`, `t` a closed point of `Spec A` and `𝔓 = PP A t` the chosen prime of
`integralClosure A Ω` over `t`, every `b` is congruent mod `𝔓` to an element of `A`: `B/𝔓` is a domain integral
over `A/(𝔓 ∩ A) ≅ Ω_t`, which is algebraically closed (`isAlgClosed_Om`). This is the hypothesis `hres` of
`InGal.toPi1_mem_inertia` (decomposition group = inertia group).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

include k ht in
/-- **Every element of `B` is congruent mod `𝔓` to an element of `A`.** -/
theorem PP_res (b : integralClosure A (genS A).Ω) :
    ∃ a : A, b - algebraMap A (integralClosure A (genS A).Ω) a ∈ PP A t := by
  haveI := isAlgClosed_Om k A t ht
  have hp : (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω)) = RingHom.ker (chi t).hom :=
    (PP_ker A t).symm
  haveI hmax : ((PP A t).comap (algebraMap A (integralClosure A (genS A).Ω))).IsMaximal := by
    rw [hp]
    exact RingHom.ker_isMaximal_of_surjective _ (chi_surjective k A t ht)
  letI : Field (A ⧸ (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω))) := Ideal.Quotient.field _
  let e : A ⧸ (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω)) ≃+* Om t :=
    (Ideal.quotEquivOfEq hp).trans (RingHom.quotientKerEquivOfSurjective (chi_surjective k A t ht))
  haveI : IsAlgClosed (A ⧸ (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω))) :=
    IsAlgClosed.of_ringEquiv (Om t) _ e.symm
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := A ⧸ (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω)))
    (K := integralClosure A (genS A).Ω ⧸ PP A t)).2 (Ideal.Quotient.mk (PP A t) b)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq]
  have hm : algebraMap (A ⧸ (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω)))
      (integralClosure A (genS A).Ω ⧸ PP A t)
      (Ideal.Quotient.mk ((PP A t).comap (algebraMap A (integralClosure A (genS A).Ω))) a) =
      Ideal.Quotient.mk (PP A t) (algebraMap A (integralClosure A (genS A).Ω) a) := rfl
  exact ha.symm.trans hm

end RamanujanPetersson.EtCompact.GenPt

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

/-- **Trivial residue extension at level `L`**: every `s ∈ S_L` is congruent mod `Q_L` to an element of `A`. -/
theorem res_QL (L : FiniteGaloisIntermediateField K Ω) (s : integralClosure A L) :
    ∃ a : A, s - algebraMap A (integralClosure A L) a ∈ QL Q L := by
  obtain ⟨a, ha⟩ := res_Q k h0 hk (iota L s)
  refine ⟨a, ?_⟩
  rw [mem_QL, map_sub, AlgHom.commutes]
  exact ha

end ResQ

section GlobE'

end GlobE'

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Loc =====
section

/-!
# S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`

* `resLocData`: the inertia group of a height-one prime `Q` with the `Q`-adic valuation is `Swan.LocData`
  as soon as every element is congruent mod `Q` to an inertia-fixed one (no finiteness of the residue field:
  a copy of `Swan.inertiaLocData` with that hypothesis `hres`);
* `locData k h0 hk L`: the case `Q_L` of `S_L / A`, `res` from constants (`res_QL`);
* `W k h0 hk L := (G_1 of locData).map subtype ⊆ inertia Q_L ⊆ Gal(L/K)`, with `not_dvd_card_W` (`l ∤ |W|` for
  primes `l ≠ p = char K`) and `conj_mem_W` (`W` is normalised by the inertia group of `Q_L`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

section GenLoc

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain S] [Algebra R S] {G : Type*}
  [Group G] [MulSemiringAction G S] [IsGaloisGroup G R S]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (Q : HeightOneSpectrum S)
  (hres : ∀ b : S, ∃ a : S, (∀ σ ∈ Q.asIdeal.inertia G, σ • a = a) ∧ b - a ∈ Q.asIdeal)

theorem resLocData_v : (resLocData (R := R) hc Q hres).v = Swan.adicAdd Q := rfl

end GenLoc

section Spec

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (L : FiniteGaloisIntermediateField K Ω)

include h0 hk in
/-- **Local data at `Q_L`**: the inertia group of `Q_L` in `Gal(L/K)`, `v = adicAdd Q_L`, `res` from constants. -/
def locData : Swan.LocData ((QL Q L).inertia (L ≃ₐ[K] L)) L :=
  resLocData (R := A) (fun _ _ => rfl) (QLh h0 L) fun b => by
    obtain ⟨a, ha⟩ := res_QL k h0 hk L b
    exact ⟨algebraMap A (integralClosure A L) a, fun σ _ => smul_algebraMap_SL L σ a, ha⟩

theorem locData_v : (locData k h0 hk L).v = Swan.adicAdd (QLh h0 L) := rfl

/-- **Finite-level wild inertia** `W L Q = G_1 ⊆ inertia Q_L ⊆ Gal(L/K)`. -/
def W : Subgroup (L ≃ₐ[K] L) :=
  ((locData k h0 hk L).ramFn.lower 1).map ((QL Q L).inertia (L ≃ₐ[K] L)).subtype

theorem W_le_inertia : W k h0 hk L ≤ (QL Q L).inertia (L ≃ₐ[K] L) := by
  rintro _ ⟨σ, -, rfl⟩
  exact σ.2

theorem card_W : Nat.card (W k h0 hk L) = Nat.card ((locData k h0 hk L).ramFn.lower 1) :=
  Subgroup.card_map_of_injective (Subgroup.subtype_injective _)

/-- **`W L Q` is normalised by the inertia group of `Q_L`.** -/
theorem conj_mem_W {σ τ : L ≃ₐ[K] L} (hσ : σ ∈ (QL Q L).inertia (L ≃ₐ[K] L)) (hτ : τ ∈ W k h0 hk L) :
    σ⁻¹ * τ * σ ∈ W k h0 hk L := by
  obtain ⟨τ', hτ', rfl⟩ := hτ
  have hn : ((locData k h0 hk L).ramFn.lower 1).Normal := inferInstance
  refine ⟨(⟨σ, hσ⟩ : (QL Q L).inertia (L ≃ₐ[K] L))⁻¹ * τ' * (⟨σ, hσ⟩ : (QL Q L).inertia (L ≃ₐ[K] L)), ?_, ?_⟩
  · simpa using hn.conj_mem τ' hτ' (⟨σ, hσ⟩ : (QL Q L).inertia (L ≃ₐ[K] L))⁻¹
  · simp

end Spec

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

variable (Q : Ideal (integralClosure A Ω))

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

include h0 hk in
/-- Elementwise form of `mem_inertia_of_smul_eq`. -/
theorem mem_inertia_of_forall (L : FiniteGaloisIntermediateField K Ω) (σ : L ≃ₐ[K] L)
    (hσ : ∀ x : integralClosure A L, σ • x ∈ QL Q L ↔ x ∈ QL Q L) :
    σ ∈ (QL Q L).inertia (L ≃ₐ[K] L) := by
  intro s
  obtain ⟨a, ha⟩ := res_QL k h0 hk L s
  have h1 : σ • (s - algebraMap A (integralClosure A L) a) ∈ QL Q L := (hσ _).2 ha
  have e : σ • s - s = σ • (s - algebraMap A (integralClosure A L) a) -
      (s - algebraMap A (integralClosure A L) a) := by
    rw [smul_sub, smul_algebraMap_SL L σ a]; abel
  show σ • s - s ∈ QL Q L
  rw [e]
  exact sub_mem h1 ha

end Rst

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtH2W_LocVan =====
section

/-!
# S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants

`G` a profinite group, `ρ : G → End_Λ(M)`, `I ≤ G` a subgroup and `P ≤ I` a subgroup normalised by `I` which is
*pro-(unit in `Λ`)*: every open normal subgroup of `G` meets `P` in a subgroup whose index is a unit of `Λ`
(`ProUnit`; a pro-`p` group with `p` invertible in `Λ` is an example). Hypothesis W: `M^P = 0`.

* `exists_cobdry_on`: a cocycle vanishing on an open normal subgroup is a coboundary on `P` (averaging over the
  finite quotient `P/(P ∩ N)`, whose order is a unit of `Λ`);
* **`cobdry_of_wild`**: under W every locally constant cocycle is a coboundary on `I`
  (`c(πg) = c(g(g⁻¹πg))` puts `c(g) - (gm - m)` into `M^P = 0`);
* **`exists_fixed_lift_of_wild`**: an extension `0 → M → E → Λ → 0` of representations with open kernel on `E`
  has an `I`-fixed lift of `1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtCompact

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

variable {ρ}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **LOC-VAN.** Every locally constant cocycle is a coboundary on `I` when `P ⊴ I` is pro-(unit in `Λ`) and
`M^P = 0`. -/
theorem cobdry_of_wild {c : G → M} (hc : IsCocycle ρ c) (hcl : IsLocallyConstant c) (I P : Subgroup G)
    (hPn : ∀ g ∈ I, ∀ π ∈ P, g⁻¹ * π * g ∈ P) (hP : ProUnit Λ P)
    (hM : ∀ m : M, (∀ π ∈ P, ρ π m = m) → m = 0) : ∃ m : M, ∀ g ∈ I, c g = ρ g m - m := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := G)
    (hcl.isOpen_fiber 0) (show c 1 = 0 from hc.map_one)
  have hNn : N.toSubgroup.Normal := N.isNormal'
  obtain ⟨m, hm⟩ := exists_cobdry_on P N.toSubgroup (hP N.toSubgroup N.isOpen' hNn) hc
    (fun n hn => hN hn)
  refine ⟨m, fun g hg => ?_⟩
  have key : ∀ π ∈ P, ρ π (c g - (ρ g m - m)) = c g - (ρ g m - m) := by
    intro π hπ
    have h1 := hc π g
    have h2 := hc g (g⁻¹ * π * g)
    have he : g * (g⁻¹ * π * g) = π * g := by group
    rw [he, hm _ (hPn g hg π hπ)] at h2
    rw [hm π hπ] at h1
    have h5 : ρ g (ρ (g⁻¹ * π * g) m) = ρ π (ρ g m) := by
      rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply]
    rw [map_sub, h5] at h2
    have E : ρ π m - m + ρ π (c g) = c g + (ρ π (ρ g m) - ρ g m) := h1.symm.trans h2
    rw [map_sub, map_sub, ← sub_eq_zero]
    have : ρ π (c g) - (ρ π (ρ g m) - ρ π m) - (c g - (ρ g m - m)) =
        (ρ π m - m + ρ π (c g)) - (c g + (ρ π (ρ g m) - ρ g m)) := by abel
    rw [this, E, sub_self]
  exact sub_eq_zero.1 (hM _ key)

end RamanujanPetersson.EtH2W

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

variable {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

/-- `g : P ⟶ Λ_U` has an `II A t`-fixed generic lift of `1`. -/
def FixLift {P : EtSh Λ U} (g : P ⟶ unitSh Λ U) : Prop :=
  ∃ w' ∈ invII A t ((push j Λ).obj P),
    (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map g)).hom w' =
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ (GenBr.genPt A))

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

end Max

section Ded

end Ded

section Dom

end Dom

section Loc

variable (A B : Type*) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B] [Algebra.EssFiniteType A B]
  [Algebra.FormallyUnramified A B] [Module.Flat A B] [IsNoetherianRing B]

/-- **`B_q` is a domain** when `B` is flat and unramified over `A` and `q` lies over a maximal `(π)`, `π ≠ 0`. -/
theorem isDomain_atPrime (q : Ideal B) [q.IsPrime] (π : A) (hπ : q.under A = Ideal.span {π}) (hπ0 : π ≠ 0)
    (hp : (q.under A).IsMaximal) : IsDomain (Localization.AtPrime q) := by
  have ht := maximalIdeal_eq_span A B q π hπ hp
  have hfl : Module.Flat A (Localization.AtPrime q) := Module.Flat.trans A B (Localization.AtPrime q)
  have hreg : IsSMulRegular (Localization.AtPrime q) π :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hπ0)
  have hreg' : IsRegular (algebraMap B (Localization.AtPrime q) (algebraMap A B π)) := by
    rw [← IsScalarTower.algebraMap_apply]
    have hl : IsLeftRegular (algebraMap A (Localization.AtPrime q) π) := fun x y hxy => hreg (by
      show π • x = π • y
      rw [Algebra.smul_def, Algebra.smul_def]
      exact hxy)
    exact isLeftRegular_iff_isRegular.1 hl
  exact isDomain_of_span_regular _ ht hreg'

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

theorem eE_hom_left : (eE g y).hom.left = Spec.map (CommRingCat.ofHom ((sepE g y : SeparableClosure
    (X.residueField (g y)) →+* SeparableClosure (U.residueField y)))) := rfl

theorem eE_inv_left : (eE g y).inv.left = Spec.map (CommRingCat.ofHom (((sepE g y).symm : SeparableClosure
    (U.residueField y) →+* SeparableClosure (X.residueField (g y))))) := rfl

theorem sepE_algebraMap (r : X.residueField (g y)) :
    sepE g y (algebraMap _ (SeparableClosure (X.residueField (g y))) r) =
      algebraMap (U.residueField y) (SeparableClosure (U.residueField y)) ((g.residueFieldMap y).hom r) :=
  letI : Algebra (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    (g.residueFieldMap y ≫ CommRingCat.ofHom (algebraMap (U.residueField y)
      (SeparableClosure (U.residueField y)))).hom.toAlgebra
  haveI : IsSepClosure (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    ⟨inferInstance, sep_mapE g y⟩
  (IsSepClosure.equiv (X.residueField (g y)) (SeparableClosure (X.residueField (g y)))
    (SeparableClosure (U.residueField y))).commutes r

/-- `σ ∈ Gal(κ(y)^sep/κ(y))` transported to `κ(g y)^sep` along `sepE`. -/
def galTrER (σ : Gal y) : SeparableClosure (X.residueField (g y)) ≃+* SeparableClosure (X.residueField (g y)) :=
  (sepE g y).trans (σ.toRingEquiv.trans (sepE g y).symm)

theorem galTrER_apply (σ : Gal y) (x : SeparableClosure (X.residueField (g y))) :
    galTrER g y σ x = (sepE g y).symm (σ (sepE g y x)) := rfl

/-! ### `Λ_U ⟶ g^* Λ_X` -/

end RamanujanPetersson.EtCompact.GalTrE

end

end

-- ===== S4.Def_RP_EtPBC_A_O2Km3 =====
section

/-!
# S4-EtPBC-A, O2 M6 (O2Km3): an etale algebra over a PID splits into Dedekind domains

`C` a commutative ring whose localizations at maximal ideals are domains.
* `isReduced_of_loc`, `eq_of_le_max`: two minimal primes inside one maximal ideal agree;
* `isCoprime_minimalPrimes`, `iInf_minimalPrimes`;
* **`piEquiv h : C ≃+* Π p : minimalPrimes C, C ⧸ p`** (`piEquiv_apply` is `rfl`);
* **`isDomain_loc_of_etale`**: for `C` etale over a Jacobson PID `A` (not a field) every `C_m` is a domain;
* **`isDedekindDomain_quot`**: for a minimal prime `p` of such `C`, `C ⧸ p` is a Dedekind domain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtPBC.EtKum

open RamanujanPetersson.EtPBC.EtDed

section Dec

end Dec

section Et

variable (A : Type*) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [IsJacobsonRing A] (hA : ¬IsField A)
  (C : Type*) [CommRing C] [Algebra A C] [Algebra.Etale A C]

include hA in
/-- **Local rings of an etale algebra over a Jacobson PID are domains** (at maximal ideals). -/
theorem isDomain_loc_of_etale (m : Ideal C) (hm : m.IsMaximal) : IsDomain (Localization.AtPrime m) := by
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing A C
  letI : Field (C ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType A (C ⧸ m) := Algebra.FiniteType.trans (S := C) inferInstance inferInstance
  have : Module.Finite A (C ⧸ m) := finite_of_finite_type_of_isJacobsonRing A (C ⧸ m)
  have hcomap : ((⊥ : Ideal (C ⧸ m)).comap (algebraMap A (C ⧸ m))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal ⊥
  have heq : (⊥ : Ideal (C ⧸ m)).comap (algebraMap A (C ⧸ m)) = m.under A := by
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_bot, Ideal.under]
    rw [IsScalarTower.algebraMap_apply A C (C ⧸ m), Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
  rw [heq] at hcomap
  have hspan : m.under A = Ideal.span {Submodule.IsPrincipal.generator (m.under A)} :=
    (Ideal.span_singleton_generator (m.under A)).symm
  have hπ0 : Submodule.IsPrincipal.generator (m.under A) ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.2 rfl] at hspan
    rw [hspan] at hcomap
    exact hA (Ring.isField_iff_maximal_bot.2 hcomap)
  exact isDomain_atPrime A C m _ hspan hπ0 hcomap

end Et

end RamanujanPetersson.EtPBC.EtKum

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

/-- `Ω_A ≃+* Ω_B` behind `phi`. -/
def EE : (GenPt.genS A).Ω ≃+* (GenPt.genS B).Ω :=
  (GenPt.sepE A).symm.trans ((sepCongr (gM_genPt hAB)).symm.trans
    ((GalTrE.sepE (gM A B) (GenBr.genPt B)).trans (GenPt.sepE B)))

theorem EE_apply (x : (GenPt.genS A).Ω) : EE A B hAB x =
    GenPt.sepE B (GalTrE.sepE (gM A B) (GenBr.genPt B) ((sepCongr (gM_genPt hAB)).symm ((GenPt.sepE A).symm x))) :=
  rfl

theorem EE_symm_apply (x : (GenPt.genS B).Ω) : (EE A B hAB).symm x =
    GenPt.sepE A (sepCongr (gM_genPt hAB) ((GalTrE.sepE (gM A B) (GenBr.genPt B)).symm ((GenPt.sepE B).symm x))) :=
  rfl

theorem ofHom_EE : CommRingCat.ofHom (EE A B hAB : (GenPt.genS A).Ω →+* (GenPt.genS B).Ω) =
    CommRingCat.ofHom ((GenPt.sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))) ≫
    CommRingCat.ofHom ((sepCongr (gM_genPt hAB)).symm : SeparableClosure ((Spec (CommRingCat.of A)).residueField
      (GenBr.genPt A)) →+* SeparableClosure ((Spec (CommRingCat.of A)).residueField (gM A B (GenBr.genPt B)))) ≫
    CommRingCat.ofHom (GalTrE.sepE (gM A B) (GenBr.genPt B) :
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (gM A B (GenBr.genPt B))) →+*
        SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B))) ≫
    CommRingCat.ofHom (GenPt.sepE B : SeparableClosure ((Spec (CommRingCat.of B)).residueField
        (GenBr.genPt B)) →+* SeparableClosure (κ0 B)) := by
  ext x
  rfl

end Gen

end RamanujanPetersson.EtH2W.IPl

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

/-- Absolute wild inertia at `t`, chart form. -/
def WildAt (t : A1 k) {U : Scheme.{0}} (jI : U ⟶ A1 k) [IsOpenImmersion jI] (G' : EtSh Λ U) : Prop :=
  ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra k[X] B] [Algebra.Etale k[X] B] (v : Spec (CommRingCat.of B)),
    chMap k B v = t → ∃ Pw : Subgroup (Gal (GenBr.genPt B)),
      (∀ σ ∈ GenPt.II B v, ∀ π ∈ Pw, σ⁻¹ * π * σ ∈ Pw) ∧ ProUnit Λ Pw ∧
      ∀ m : stalk Λ ((push (pullback.fst (chMap k B) jI) Λ).obj
          ((res (pullback.snd (chMap k B) jI) Λ).obj G')) (GenBr.genPt B),
        (∀ π ∈ Pw, galRep Λ _ (GenBr.genPt B) π m = m) → m = 0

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

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

/-- `Sep κ(genPt A) ≃+* Sep κ(genPt B)` conjugating `phi`. -/
def TT : SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) ≃+*
    SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B)) :=
  (sepCongr (gM_genPt hAB)).symm.trans (GalTrE.sepE (gM A B) (GenBr.genPt B))

end RamanujanPetersson.EtH2W.IPro

end

end

-- ===== S4.Def_RP_EtH2W_WInf =====
section

/-!
# S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`

* `tInf k`, `jInf k`, `sInf k`: the point `∞` on the `∞`-chart `k[X]` (`X = 1/T`) and the overlap
  `U∞ = Spec k[X] ×_{P¹} A¹` with its two open immersions;
* **`WInf k G`** `:= WildBase (tInf k) (jInf k) ((res (sInf k) Λ).obj G)` (absolute wild inertia at `∞`);
* `WGen k G` (generic-stalk form, along `θ∞ = thetaP1 (chartA1 k) ∞`) and **`wInf_of_wGen`**;
* `WTame k F`: `Pw` acts trivially on the generic stalk of `F`;
* **`hc2_eq_zero_of_wInf`**: `H²_c(A¹, G) = 0` for `G` lisse with `WInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k]

/-- `jI : U∞ ⟶ Spec k[X]` (the `∞`-chart side of the overlap). -/
abbrev jInf : pullback (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) ⟶ A1 k :=
  pullback.fst (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)

end RamanujanPetersson.EtH2W

end

end


