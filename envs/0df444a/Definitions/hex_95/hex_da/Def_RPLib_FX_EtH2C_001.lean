-- Prove2me | Definitions.hex_95.hex_da.Def_RPLib_FX_EtH2C_001
-- name    : RPLib_FX_EtH2C_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:49:48.91437+00:00
-- url     : https://prove2.me/theorems/95da55e7-450f-548d-a025-e588145f6bc2
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 001
-- statement:
--   File 001 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Closed`: S4-EtSheaves, part 14: `i_*` vanishes off `Z`
--   * `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
--   * `S4.Def_RP_EtSheaves_ClosedFF`: S4-EtSheaves, part 15: the cut sequence `0 → j_! j^* F → F → i_* i^* F → 0`
--   * `S4.Def_RP_EtSheaves_CutSet`: S4-EtSheaves, part 21: `F_S` for a subset `S`
--   * `S4.Def_RP_EtCompact_CutMap`: S4-EtCompact, part 4: maps between cut sheaves
--   * `S4.Def_RP_EtCompact_Exc`: S4-EtCompact, part 5: the excision sequence (compact supports, subset model)
--   * `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
--   * `S4.Def_RP_EtCompact_CutFun`: S4-EtCompact, part 6: `F ↦ F_{W ∩ Vᶜ}` is exact; long exact sequence in the sheaf variable
--   * `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
--   * `S4.Def_RP_EtCompact_P1Pts`: S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)
--   * `S4.Def_RP_EtCompact_Pt`: S4-EtCompact, part 14: cohomology of a separably closed point (O6d / O7 in dimension 0)
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtCompact_KumEt`: S4-EtCompact, part 43: Kummer covers and local factorisation (curve core v4, algebra bricks LT/LF)
--   * `S4.Def_RP_EtCompact_Spread`: S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse
--   * `S4.Def_RP_EtCompact_GlobQ`: S4-EtCompact, part 54: the global Kummer section at a closed point (F7c of plan v5)
--   * `S4.Def_RP_EtSheaves_FVFull`: S4-EtSheaves, part O10e(iii): `V ↦ F_V` is fully faithful
--   * `S4.Def_RP_EtCompact_FVExact`: S4-EtCompact, O9b part 3: `F_V` over one Galois cover is exact
--   * `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
--   * `S4.Def_RP_EtCompact_A1Hc`: S4-EtCompact, part 29: `H^*_c(A^1, Λ)` inside `P^1` (O8a, file 3)
--   * `S4.Def_RP_EtCompact_MV`: S4-EtCompact: the Mayer-Vietoris sequence for a Zariski cover (O8c, file M1)
--   * `S4.Def_RP_EtCompact_Gm`: S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)
--   * `S4.Def_RP_EtPi1_Ram`: S4-EtPi1, O1: trivial inertia gives ramification index one, with no perfectness hypothesis
--   * `S4.Def_RP_EtPi1_Tr`: S4-EtPi1, O2: trivial inertia passes to intermediate fields and to larger base rings
--   * `S4.Def_RP_EtPi1_Ufd`: S4-EtPi1, O4: valuations at prime elements of a UFD, and `N`-th powers
--   * `S4.Def_RP_Swan_Slope1a`: S4-Swan (K2), part 28: slope-1 local structure (abstract part)
--   * `S4.Def_RP_AbsWild_Loc`: S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`
--   * `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
--   * `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
--   * `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
--   * `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_4b.hex_58.Def_RPLib_FX_EtH2W_010
import Definitions.hex_1a.hex_f7.Def_RPLib_FX_EtH2W_028

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 001

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Closed`: S4-EtSheaves, part 14: `i_*` vanishes off `Z`
* `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
* `S4.Def_RP_EtSheaves_ClosedFF`: S4-EtSheaves, part 15: the cut sequence `0 → j_! j^* F → F → i_* i^* F → 0`
* `S4.Def_RP_EtSheaves_CutSet`: S4-EtSheaves, part 21: `F_S` for a subset `S`
* `S4.Def_RP_EtCompact_CutMap`: S4-EtCompact, part 4: maps between cut sheaves
* `S4.Def_RP_EtCompact_Exc`: S4-EtCompact, part 5: the excision sequence (compact supports, subset model)
* `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
* `S4.Def_RP_EtCompact_CutFun`: S4-EtCompact, part 6: `F ↦ F_{W ∩ Vᶜ}` is exact; long exact sequence in the sheaf variable
* `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
* `S4.Def_RP_EtCompact_P1Pts`: S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)
* `S4.Def_RP_EtCompact_Pt`: S4-EtCompact, part 14: cohomology of a separably closed point (O6d / O7 in dimension 0)
* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtCompact_KumEt`: S4-EtCompact, part 43: Kummer covers and local factorisation (curve core v4, algebra bricks LT/LF)
* `S4.Def_RP_EtCompact_Spread`: S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse
* `S4.Def_RP_EtCompact_GlobQ`: S4-EtCompact, part 54: the global Kummer section at a closed point (F7c of plan v5)
* `S4.Def_RP_EtSheaves_FVFull`: S4-EtSheaves, part O10e(iii): `V ↦ F_V` is fully faithful
* `S4.Def_RP_EtCompact_FVExact`: S4-EtCompact, O9b part 3: `F_V` over one Galois cover is exact
* `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
* `S4.Def_RP_EtCompact_A1Hc`: S4-EtCompact, part 29: `H^*_c(A^1, Λ)` inside `P^1` (O8a, file 3)
* `S4.Def_RP_EtCompact_MV`: S4-EtCompact: the Mayer-Vietoris sequence for a Zariski cover (O8c, file M1)
* `S4.Def_RP_EtCompact_Gm`: S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)
* `S4.Def_RP_EtPi1_Ram`: S4-EtPi1, O1: trivial inertia gives ramification index one, with no perfectness hypothesis
* `S4.Def_RP_EtPi1_Tr`: S4-EtPi1, O2: trivial inertia passes to intermediate fields and to larger base rings
* `S4.Def_RP_EtPi1_Ufd`: S4-EtPi1, O4: valuations at prime elements of a UFD, and `N`-th powers
* `S4.Def_RP_Swan_Slope1a`: S4-Swan (K2), part 28: slope-1 local structure (abstract part)
* `S4.Def_RP_AbsWild_Loc`: S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`
* `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
* `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
* `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
* `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
-/

set_option autoImplicit false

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

/-- Every map `j_! G' ⟶ H` with `j^* H = 0` is zero. -/
theorem lsh_hom_eq_zero {G' : EtSh Λ U} {H : EtSh Λ X} (hH : IsZero ((res j Λ).obj H))
    (φ : (lsh j Λ).obj G' ⟶ H) : φ = 0 :=
  ((lshAdj j Λ).homEquiv _ _).injective (hH.eq_of_tgt _ _)

/-- **`j_! j^* F ⟶ F ⟶ i_* i^* F` is zero** when the images of `j` and `i` are disjoint. -/
theorem counit_comp_unit (h : Disjoint (Set.range j) (Set.range i)) (F : EtSh Λ X) :
    (lshAdj j Λ).counit.app F ≫ (pullAdj i Λ).unit.app F = 0 :=
  lsh_hom_eq_zero Λ j (isZero_res_push Λ i j h _) _

/-- The complex `j_! j^* F ⟶ F ⟶ i_* i^* F`. -/
@[simps]
def cutComplex (h : Disjoint (Set.range j) (Set.range i)) (F : EtSh Λ X) :
    ShortComplex (EtSh Λ X) :=
  ShortComplex.mk ((lshAdj j Λ).counit.app F) ((pullAdj i Λ).unit.app F) (counit_comp_unit Λ i j h F)

/-- The cut complex is exact on stalks over `U` (`j` mono): its left map is an iso there. -/
theorem cutComplex_stalk_exact [Mono j] (h : Disjoint (Set.range j) (Set.range i)) (F : EtSh Λ X)
    (t : GeomPt U) : ((cutComplex Λ i j h F).map ((t.map j).stalkF Λ)).Exact := by
  have hI : IsIso (((t.map j).stalkF Λ).map ((lshAdj j Λ).counit.app F)) := isIso_stalk_counit j Λ t F
  have hZ : HasZeroObject (ModuleCat.{u} Λ) := inferInstance
  exact (ShortComplex.exact_iff_epi (C := ModuleCat.{u} Λ) _
    ((push_stalk_isZero Λ i j h t _).eq_of_tgt _ _)).2 (@IsIso.epi_of_iso _ _ _ _ _ hI)

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_RepExt =====
section

/-!
# S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)

For `ρ : Representation Λ G M` and a 1-cocycle `c` (`IsCocycle ρ c`):
* `extRep ρ c hc` on `M × Λ`: `g • (m, a) = (ρ g m + a • c g, a)`; `M → M × Λ → Λ` is equivariant
  (`extRep_inl`, `extRep_snd`); `isOpen_ker_extRep`: open kernel if `ρ` has open kernel and `c` is locally constant;
* `exists_retraction_iff`: an equivariant retraction of `M → M × Λ` exists iff `c` is a coboundary;
* for an extension `0 → M →ⁱ E →ᵖ Λ → 0` of representations and `w ∈ E` with `p w = 1`: `extCocycle` is a cocycle
  (`isCocycle_extCocycle`), and `extIso : E ≃ₗ M × Λ` intertwines `ρE` with `extRep` (`extIso_equivariant`).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtCompact

section RepExt

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

variable {ρ}

variable (ρ) (c : G → M)

variable {c}

theorem isOpen_ker_extRep [TopologicalSpace G] [IsTopologicalGroup G] (hc : IsCocycle ρ c)
    (hρ : IsOpen (ρ.ker : Set G)) (hcl : IsLocallyConstant c) : IsOpen ((extRep ρ c hc).ker : Set G) := by
  have h0 : IsOpen (c ⁻¹' {0}) := hcl.isOpen_fiber 0
  have hsub : (ρ.ker : Set G) ∩ c ⁻¹' {0} ⊆ ((extRep ρ c hc).ker : Set G) := by
    rintro g ⟨hg, hg0⟩
    have hg' : ρ g = 1 := hg
    have hg0' : c g = 0 := hg0
    show extRep ρ c hc g = 1
    refine LinearMap.ext fun v => ?_
    rw [extRep_apply, hg', hg0', smul_zero, add_zero]
    rfl
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset ?_ hsub)
  exact Filter.inter_mem (hρ.mem_nhds (Subgroup.one_mem _)) (h0.mem_nhds (show c 1 ∈ ({0} : Set M) from hc.map_one))

end RepExt

section FromExt

end FromExt

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtSheaves_ClosedFF =====
section

/-!
# S4-EtSheaves, part 15: the cut sequence `0 → j_! j^* F → F → i_* i^* F → 0`

Any family of geometric points whose images cover `X` detects zero objects, exactness and
epimorphisms. If base change along `i : Z ⟶ X` is cover-dense and locally full on the small etale
site of `Z` (true for closed immersions, proved separately), then `i_*` is fully faithful, so the
counit `i^* i_* ⟶ 𝟭` is an isomorphism and the stalks of the unit `F ⟶ i_* i^* F` at points of `Z`
are isomorphisms. Checking on the points of `Z` and of the open complement `U` gives the short
exact sequence `0 → j_! j^* F → F → i_* i^* F → 0`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

section Family

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}} {ι : Type u} (s : ι → GeomPt X)
  (hs : ⋃ k, Set.range (s k).pt = Set.univ)

include hs

/-- Epimorphisms are detected on a covering family of geometric points. -/
theorem epi_of_family {F G : EtSh Λ X} (φ : F ⟶ G) (h : ∀ k, Epi (((s k).stalkF Λ).map φ)) :
    Epi φ := by
  have : ∀ i : (ObjectProperty.ofObj (fun k => (s k).point)).FullSubcategory,
      Epi ((i.obj.sheafFiber (A := ModuleCat.{u} Λ)).map φ) := by
    rintro ⟨Φ, hΦ⟩
    cases hΦ with
    | mk k => exact h k
  exact ((conservative_family s hs).jointlyReflectEpimorphisms (ModuleCat.{u} Λ)).epi φ

end Family

section Pts

end Pts

section CoverDense

variable (Λ : Type u) [CommRing Λ] {Z X : Scheme.{u}} (i : Z ⟶ X)
  [(etPull i).IsCoverDense Z.smallEtaleTopology] [(etPull i).IsLocallyFull Z.smallEtaleTopology]

/-- `i^*` of the unit `F ⟶ i_* i^* F` is an isomorphism. -/
theorem isIso_pull_unit (F : EtSh Λ X) : IsIso ((pull i Λ).map ((pullAdj i Λ).unit.app F)) := by
  have h : IsIso ((pull i Λ).map ((pullAdj i Λ).unit.app F) ≫
      (pullAdj i Λ).counit.app ((pull i Λ).obj F)) := by
    rw [(pullAdj i Λ).left_triangle_components F]
    exact IsIso.id _
  exact IsIso.of_isIso_comp_right _ ((pullAdj i Λ).counit.app ((pull i Λ).obj F))

/-- **Stalks of `F ⟶ i_* i^* F` at points of `Z` are isomorphisms.** -/
theorem isIso_stalk_unit (t : GeomPt Z) (F : EtSh Λ X) :
    IsIso (((t.map i).stalkF Λ).map ((pullAdj i Λ).unit.app F)) := by
  have := isIso_pull_unit Λ i F
  have : IsIso ((pull i Λ ⋙ t.stalkF Λ).map ((pullAdj i Λ).unit.app F)) :=
    Functor.map_isIso (t.stalkF Λ) ((pull i Λ).map ((pullAdj i Λ).unit.app F))
  exact (NatIso.isIso_map_iff (pullStalkIso i Λ t) _).1 this

variable [IsClosedImmersion i]

/-- The cut complex on stalks at the points of `cutPts`: exact, with an epimorphism on the right. -/
theorem cut_stalk (F : EtSh Λ X) (k : Z ⊕ (complOpens i).toScheme) :
    ((cutComplex Λ i (complOpens i).ι (disjoint_complOpens i) F).map
        ((cutPts i k).stalkF Λ)).Exact ∧
      Epi (((cutPts i k).stalkF Λ).map ((pullAdj i Λ).unit.app F)) := by
  have hZ : HasZeroObject (ModuleCat.{u} Λ) := inferInstance
  rcases k with z | y
  · have hI := isIso_stalk_unit Λ i (geomPtAt z) F
    have hc : ((geomPtAt z).map i).center ∉ Set.range (complOpens i).ι := by
      rw [range_complOpens_ι, Set.notMem_compl_iff]
      refine ⟨z, ?_⟩
      show i z = ((geomPtAt z).pt ≫ i) default
      rw [Scheme.Hom.comp_apply]
      exact (congrArg i (center_geomPtAt z)).symm
    have h0 := lsh_stalk_isZero (complOpens i).ι Λ ((geomPtAt z).map i) hc
      ((res (complOpens i).ι Λ).obj F)
    refine ⟨(ShortComplex.exact_iff_mono (C := ModuleCat.{u} Λ) _ (h0.eq_of_src _ _)).2
      (@IsIso.mono_of_iso _ _ _ _ _ hI), @IsIso.epi_of_iso _ _ _ _ _ hI⟩
  · refine ⟨cutComplex_stalk_exact Λ i (complOpens i).ι (disjoint_complOpens i) F (geomPtAt y), ?_⟩
    exact (push_stalk_isZero Λ i (complOpens i).ι (disjoint_complOpens i) (geomPtAt y) _).epi _

/-- **The cut sequence** `0 → j_! j^* F → F → i_* i^* F → 0` (`j` the open complement of `i`). -/
theorem cut_shortExact (F : EtSh Λ X) :
    (cutComplex Λ i (complOpens i).ι (disjoint_complOpens i) F).ShortExact :=
  ShortComplex.ShortExact.mk'
    (exact_of_family Λ (cutPts i) (cutPts_cover i) _ (fun k => (cut_stalk Λ i F k).1))
    (mono_lshAdj_counit (complOpens i).ι Λ F)
    (epi_of_family Λ (cutPts i) (cutPts_cover i) _ (fun k => (cut_stalk Λ i F k).2))

end CoverDense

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

theorem mem_cutOpen {S : Set X} (hS : IsLocallyClosed S) {x : X} (hx : x ∈ S) : x ∈ cutOpen S := by
  change x ∈ interior (coborder S)
  rw [(isLocallyClosed_iff_isOpen_coborder.1 hS).interior_eq]
  exact subset_coborder hx

theorem mem_of_mem_cutOpen {S : Set X} {x : X} (h : x ∈ cutOpen S) (hc : x ∈ closure S) : x ∈ S := by
  by_contra hn
  exact (interior_subset h : x ∈ coborder S) ⟨hc, hn⟩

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

/-- The stalk of `openCut W G` at a point of `W` where `G` has zero stalk vanishes. -/
theorem isZero_stalk_openCut_of (W : X.Opens) (G : EtSh Λ X) (s : GeomPt X) (hs : s.center ∈ W)
    (hG : IsZero ((s.stalkF Λ).obj G)) : IsZero ((s.stalkF Λ).obj (openCut Λ W G)) :=
  have := isIso_stalk_openCutι W G s hs
  hG.of_iso (asIso ((s.stalkF Λ).map (openCutι Λ W G)))

section OpenLe

variable {W W' : X.Opens} (h : W' ≤ W)

theorem isIso_stalk_openCutLe (G : EtSh Λ X) (s : GeomPt X) (hs : s.center ∈ W') :
    IsIso ((s.stalkF Λ).map (openCutLe h G)) := by
  have := isIso_stalk_openCutι W G s (h hs)
  have h2 := isIso_stalk_openCutι W' G s hs
  have : IsIso ((s.stalkF Λ).map (openCutLe h G) ≫ (s.stalkF Λ).map (openCutι Λ W G)) := by
    rw [← Functor.map_comp, openCutLe_comp]; exact h2
  exact IsIso.of_isIso_comp_right _ ((s.stalkF Λ).map (openCutι Λ W G))

end OpenLe

section QuotLe

variable {V V' : X.Opens} (h : V ≤ V')

/-- The quotient map `G / j_{V!} ⟶ G / j_{V'!}` for opens `V ≤ V'`. -/
def quotCutLe (G : EtSh Λ X) : quotCut Λ V G ⟶ quotCut Λ V' G :=
  cokernel.desc (openCutι Λ V G) (quotCutπ Λ V' G) (openCutι_comp_quotCutπ h G)

end QuotLe

section OpenMap

variable (W : X.Opens)

/-- Functoriality of `openCut W`. -/
def openCutMap {G G' : EtSh Λ X} (φ : G ⟶ G') : openCut Λ W G ⟶ openCut Λ W G' :=
  (lsh W.ι Λ).map ((res W.ι Λ).map φ)

@[reassoc (attr := simp)]
theorem openCutMap_comp {G G' : EtSh Λ X} (φ : G ⟶ G') :
    openCutMap W φ ≫ openCutι Λ W G' = openCutι Λ W G ≫ φ :=
  (lshAdj W.ι Λ).counit.naturality φ

theorem isIso_stalk_openCutMap {G G' : EtSh Λ X} (φ : G ⟶ G') (s : GeomPt X) (hs : s.center ∈ W)
    (hφ : IsIso ((s.stalkF Λ).map φ)) : IsIso ((s.stalkF Λ).map (openCutMap W φ)) := by
  have := isIso_stalk_openCutι W G s hs
  have h2 := isIso_stalk_openCutι W G' s hs
  have : IsIso ((s.stalkF Λ).map (openCutMap W φ) ≫ (s.stalkF Λ).map (openCutι Λ W G')) := by
    rw [← Functor.map_comp, openCutMap_comp, Functor.map_comp]; infer_instance
  exact IsIso.of_isIso_comp_right _ ((s.stalkF Λ).map (openCutι Λ W G'))

end OpenMap

variable (Λ) in
/-- `F` cut to `W ∩ Vᶜ`: `j_{W!}(F / j_{V!} F|_V)|_W`. -/
abbrev cutWV (W V : X.Opens) (F : EtSh Λ X) : EtSh Λ X := openCut Λ W (quotCut Λ V F)

theorem isZero_stalk_cutWV_of_not_mem {W V : X.Opens} (F : EtSh Λ X) (s : GeomPt X)
    (hs : s.center ∉ W) : IsZero ((s.stalkF Λ).obj (cutWV Λ W V F)) :=
  isZero_stalk_openCut W _ s hs

theorem isZero_stalk_cutWV_of_mem {W V : X.Opens} (F : EtSh Λ X) (s : GeomPt X)
    (hW : s.center ∈ W) (hV : s.center ∈ V) : IsZero ((s.stalkF Λ).obj (cutWV Λ W V F)) :=
  isZero_stalk_openCut_of W _ s hW (isZero_stalk_quotCut V F s hV)

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Exc =====
section

/-!
# S4-EtCompact, part 5: the excision sequence (compact supports, subset model)

On an ambient scheme `P` (the compactification), cohomology with compact supports of the
locally closed set `W ∩ Vᶜ` (`W, V` open) is `HcWV W V F n := H^n(P, cutWV W V F)`.
For opens `V ≤ V'` the set `S = W ∩ Vᶜ` splits into the relatively open `U = (W ⊓ V') ∩ Vᶜ`
and the relatively closed `Z = W ∩ V'ᶜ`, and
`0 ⟶ cutWV (W ⊓ V') V F ⟶ cutWV W V F ⟶ cutWV W V' F ⟶ 0`
is short exact (checked on stalks). Hence the **excision long exact sequence**
`… ⟶ H^n_c(U) ⟶ H^n_c(S) ⟶ H^n_c(Z) ⟶ H^(n+1)_c(U) ⟶ …` (E0Probe P2a).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

/-- Cohomology with compact supports of `W ∩ Vᶜ` computed on the ambient `X`. -/
abbrev HcWV (W V : X.Opens) (F : EtSh Λ X) (n : ℕ) : Type u := H Λ (cutWV Λ W V F) n

variable {Λ} (W : X.Opens) {V V' : X.Opens} (h : V ≤ V') (F : EtSh Λ X)

/-- The excision complex `cutWV (W ⊓ V') V F ⟶ cutWV W V F ⟶ cutWV W V' F`. -/
def excComplex : ShortComplex (EtSh Λ X) :=
  ShortComplex.mk (openCutLe (inf_le_left : W ⊓ V' ≤ W) (quotCut Λ V F))
    (openCutMap W (quotCutLe h F)) (by
      refine eq_zero_of_stalk _ (fun x => ?_)
      by_cases hx : x ∈ W ⊓ V'
      · have hW : x ∈ W := hx.1
        have hV' : x ∈ V' := hx.2
        exact (isZero_stalk_cutWV_of_mem F _ (mem_center_geomPtAt hW)
          (mem_center_geomPtAt hV')).eq_of_tgt _ _
      · exact (isZero_stalk_cutWV_of_not_mem F _ (not_mem_center_geomPtAt hx)).eq_of_src _ _)

theorem excComplex_f : (excComplex W h F).f = openCutLe (inf_le_left : W ⊓ V' ≤ W) (quotCut Λ V F) :=
  rfl

theorem excComplex_g : (excComplex W h F).g = openCutMap W (quotCutLe h F) :=
  rfl

theorem mono_excComplex_f : Mono (excComplex W h F).f := by
  rw [mono_iff_stalk]
  intro x
  by_cases hx : x ∈ W ⊓ V'
  · have : IsIso (((geomPtAt x).stalkF Λ).map (excComplex W h F).f) :=
      isIso_stalk_openCutLe (inf_le_left : W ⊓ V' ≤ W) (quotCut Λ V F) _ (mem_center_geomPtAt hx)
    exact IsIso.mono_of_iso _
  · exact (isZero_stalk_cutWV_of_not_mem F _ (not_mem_center_geomPtAt hx)).mono _

end RamanujanPetersson.EtCompact

end

end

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

/-- The locally closed set `W ∩ Vᶜ`. -/
def wvSet (W V : X.Opens) : Set X := (W : Set X) ∩ (V : Set X)ᶜ

theorem mem_wvSet {W V : X.Opens} {x : X} : x ∈ wvSet W V ↔ x ∈ W ∧ x ∉ V :=
  Iff.rfl

theorem isLocallyClosed_wvSet (W V : X.Opens) : IsLocallyClosed (wvSet W V) :=
  W.isOpen.isLocallyClosed.inter V.isOpen.isClosed_compl.isLocallyClosed

theorem wvSet_inf_sup (W V O : X.Opens) : wvSet (W ⊓ (V ⊔ O)) V = wvSet W V ∩ (O : Set X) := by
  ext x
  simp only [wvSet, Set.mem_inter_iff, Set.mem_compl_iff, SetLike.mem_coe, Opens.mem_inf,
    Opens.mem_sup]
  tauto

theorem wvSet_sup (W V O : X.Opens) : wvSet W (V ⊔ O) = wvSet W V \ (O : Set X) := by
  ext x
  simp only [wvSet, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, SetLike.mem_coe,
    Opens.mem_sup]
  tauto

/-- A locally closed `S` is cut out by `(cutOpen S, cutCompl S)`. -/
theorem wvSet_cut {S : Set X} (hS : IsLocallyClosed S) : wvSet (cutOpen S) (cutCompl S) = S := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact mem_of_mem_cutOpen h1 (by_contra fun hc => h2 hc)
  · intro hx
    exact ⟨mem_cutOpen hS hx, fun h => h (subset_closure hx)⟩

section Pres

variable (F : EtSh Λ X)

/-- Shrinking `W` to `W'` without changing `W ∩ Vᶜ`. -/
theorem isIso_cutWV_shrinkW {W W' : X.Opens} (V : X.Opens) (h : W' ≤ W)
    (hS : ∀ x, x ∈ W → x ∉ W' → x ∈ V) : IsIso (openCutLe h (quotCut Λ V F)) := by
  rw [isIso_iff_stalk]
  intro x
  by_cases hx' : x ∈ W'
  · exact isIso_stalk_openCutLe h (quotCut Λ V F) _ (mem_center_geomPtAt hx')
  · refine isIso_of_zero_zero _ (isZero_stalk_cutWV_of_not_mem F _ (not_mem_center_geomPtAt hx')) ?_
    by_cases hx : x ∈ W
    · exact isZero_stalk_cutWV_of_mem F _ (mem_center_geomPtAt hx)
        (mem_center_geomPtAt (hS x hx hx'))
    · exact isZero_stalk_cutWV_of_not_mem F _ (not_mem_center_geomPtAt hx)

variable {W₁ V₁ W₂ V₂ : X.Opens} (hS : wvSet W₁ V₁ = wvSet W₂ V₂)

include hS in
theorem wv_cond₁ : ∀ x, x ∈ W₁ → x ∉ W₁ ⊓ W₂ → x ∈ V₁ := fun x hx1 hx12 =>
  by_contra fun hv => hx12 ⟨hx1, (mem_wvSet.1 ((Set.ext_iff.1 hS x).1 ⟨hx1, hv⟩)).1⟩

include hS in
theorem wv_cond₂ : ∀ x, x ∈ W₁ ⊓ W₂ → x ∈ V₁ ⊔ V₂ → x ∈ V₁ := fun x hx hv =>
  by_contra fun hv1 => by
    rcases Opens.mem_sup.1 hv with h | h
    · exact hv1 h
    · exact (mem_wvSet.1 ((Set.ext_iff.1 hS x).1 ⟨hx.1, hv1⟩)).2 h

end Pres

section HcSet

variable (Λ) in
/-- **`H^n_c(S, F)`** for a locally closed `S` of the ambient `X` (the subset model). -/
abbrev HcSet (S : Set X) (F : EtSh Λ X) (n : ℕ) : Type u := H Λ (cut Λ S F) n

variable (F : EtSh Λ X)

theorem cut_eq_cutWV (S : Set X) : cut Λ S F = cutWV Λ (cutOpen S) (cutCompl S) F :=
  rfl

end HcSet

section SetExc

theorem exact_conj {A B C A' B' C' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] (e₁ : A' ≃+ A) (e₂ : B' ≃+ B)
    (e₃ : C' ≃+ C) {f : A →+ B} {g : B →+ C} (h : Function.Exact f g) :
    Function.Exact (fun x => e₂.symm (f (e₁ x))) (fun y => e₃.symm (g (e₂ y))) := by
  intro y
  constructor
  · intro hy
    have h0 : g (e₂ y) = 0 := by
      have := congrArg e₃ hy
      rwa [AddEquiv.apply_symm_apply, map_zero] at this
    obtain ⟨a, ha⟩ := (h (e₂ y)).1 h0
    refine ⟨e₁.symm a, ?_⟩
    show e₂.symm (f (e₁ (e₁.symm a))) = y
    rw [AddEquiv.apply_symm_apply, ha, AddEquiv.symm_apply_apply]
  · rintro ⟨x, rfl⟩
    show e₃.symm (g (e₂ (e₂.symm (f (e₁ x))))) = 0
    rw [AddEquiv.apply_symm_apply, h.apply_apply_eq_zero, map_zero]

variable (F : EtSh Λ X) {S : Set X} (hS : IsLocallyClosed S) (O : X.Opens)

include hS in
theorem wvSet_U : wvSet (cutOpen S ⊓ (cutCompl S ⊔ O)) (cutCompl S) = S ∩ (O : Set X) := by
  rw [wvSet_inf_sup, wvSet_cut hS]

include hS in
theorem wvSet_Z : wvSet (cutOpen S) (cutCompl S ⊔ O) = S \ (O : Set X) := by
  rw [wvSet_sup, wvSet_cut hS]

end SetExc

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_CutFun =====
section

/-!
# S4-EtCompact, part 6: `F ↦ F_{W ∩ Vᶜ}` is exact; long exact sequence in the sheaf variable

`quotFunctor V : F ↦ F / j_{V!} F|_V` and `cutWVFunctor W V = quotFunctor V ⋙ res ⋙ lsh` (whose
value at `F` is `cutWV W V F` by definition) are exact: `quotFunctor` is checked on stalks, the
other two factors are exact by `Def_RP_EtCompact_Exact`. Hence a short exact sequence
`0 → F' → F → F'' → 0` gives the long exact sequence
`… → H^n_c(S, F') → H^n_c(S, F) → H^n_c(S, F'') → H^(n+1)_c(S, F') → …`
(E0Probe amendment A7).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

section Quot

end Quot

instance lsh_isLeftAdjoint' {U Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] :
    (lsh j Λ).IsLeftAdjoint :=
  (lshAdj j Λ).isLeftAdjoint

instance lsh_preservesFiniteColimits' {U Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteColimits (lsh j Λ) :=
  inferInstance

section SheafLES

end SheafLES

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

instance ext_preservesFiniteColimits : PreservesFiniteColimits (c.ext Λ) := inferInstance

end Cpt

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

theorem P1.univ_diff_range_chartA1 :
    Set.univ \ ((chartA1 K).opensRange : Set (P1 K)) = {P1.infPt K} := by
  rw [← Set.compl_eq_univ_sdiff, P1.compl_range_chartA1]

/-- For algebraically closed `K`, `κ(∞) ≅ K`. -/
def P1.residueIsoInf [IsAlgClosed K] : (P1 K).residueField (P1.infPt K) ≅ CommRingCat.of K :=
  residueFieldIsoBase (P1.toSpecK K) (P1.infPt K) (P1.isClosed_infPt K)

instance P1.isAlgClosed_residue_infPt [IsAlgClosed K] :
    IsAlgClosed ((P1 K).residueField (P1.infPt K)) :=
  IsAlgClosed.of_ringEquiv K _ (P1.residueIsoInf K).symm.commRingCatIsoToRingEquiv

instance P1.isSepClosed_residue_infPt [IsAlgClosed K] :
    IsSepClosed ((P1 K).residueField (P1.infPt K)) :=
  inferInstance

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Pt =====
section

/-!
# S4-EtCompact, part 14: cohomology of a separably closed point (O6d / O7 in dimension 0)

For a scheme `X` with a point `x0` such that `Spec κ(x0) ⟶ X` is an isomorphism (`X` "is" `Spec κ(x0)`) and
`Gal(κ(x0)^sep/κ(x0))` trivial (e.g. `κ(x0)` separably closed: `gal_subsingleton`), the unit sheaf `Λ_X` is
projective (`unitSh_projective`, via the S4-EtSheaves Galois description `specField_homEquiv`), hence
**`H^n(X, F) = 0` for `n ≥ 1`** (`H_eq_zero_of_point`, `H_subsingleton_of_point`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] (Λ : Type u) [CommRing Λ]

/-- **`Λ_X` is projective** on a point with trivial Galois group. -/
theorem unitSh_projective [Subsingleton (Gal x0)] : Projective (unitSh Λ X) := by
  refine ⟨fun {F G} f e _ => ?_⟩
  let s := (geomPtAt x0).stalkF Λ
  let c := constStalkIso Λ (geomPtAt x0) (ModuleCat.of Λ Λ)
  let g0 : stalk Λ (unitSh Λ X) x0 := c.inv.hom (1 : Λ)
  have hepi : Epi (s.map e) := inferInstance
  obtain ⟨m', hm'⟩ := (ModuleCat.epi_iff_surjective (s.map e)).1 hepi ((s.map f).hom g0)
  let ℓ : stalk Λ (unitSh Λ X) x0 →ₗ[Λ] stalk Λ F x0 :=
    (LinearMap.toSpanSingleton Λ _ m').comp c.hom.hom
  have hℓ : ∀ σ : Gal x0, ℓ ∘ₗ galRep Λ (unitSh Λ X) x0 σ = galRep Λ F x0 σ ∘ₗ ℓ := by
    intro σ
    rw [Subsingleton.elim σ 1, map_one, map_one]
    exact LinearMap.ext fun v => by simp
  have key : ∀ r : Λ, c.hom.hom (c.inv.hom r) = r := fun r => by
    change (c.inv ≫ c.hom).hom r = r
    rw [Iso.inv_hom_id]
    rfl
  have key2 : ∀ v, c.inv.hom (c.hom.hom v) = v := fun v => by
    change (c.hom ≫ c.inv).hom v = v
    rw [Iso.hom_inv_id]
    rfl
  refine ⟨(specField_homEquiv x0 Λ (unitSh Λ X) F).symm ⟨ℓ, hℓ⟩, ?_⟩
  apply (specField_homEquiv x0 Λ (unitSh Λ X) G).injective
  apply Subtype.ext
  rw [specField_homEquiv_apply, specField_homEquiv_apply, Functor.map_comp, ModuleCat.hom_comp]
  have h1 : (s.map ((specField_homEquiv x0 Λ (unitSh Λ X) F).symm ⟨ℓ, hℓ⟩)).hom = ℓ := by
    rw [← specField_homEquiv_apply, Equiv.apply_symm_apply]
  rw [h1]
  apply LinearMap.ext
  intro v
  rw [← key2 v]
  have hv : c.inv.hom (c.hom.hom v) = c.hom.hom v • g0 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  have hg0 : ℓ g0 = m' := by
    change LinearMap.toSpanSingleton Λ _ m' (c.hom.hom (c.inv.hom 1)) = m'
    rw [key, LinearMap.toSpanSingleton_apply, one_smul]
  rw [LinearMap.comp_apply, hv, map_smul, map_smul, map_smul, hg0]
  exact congrArg _ hm'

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

section Closed

variable {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

theorem cutCompl_range : cutCompl (Set.range i) = complOpens i := by
  apply TopologicalSpace.Opens.ext
  show (closure (Set.range i))ᶜ = (Set.range i)ᶜ
  rw [i.isClosedEmbedding.isClosed_range.closure_eq]

end Closed

end General

section Point

end Point

section P1

variable (K : Type u) [Field K] [IsAlgClosed K] (Λ : Type u) [CommRing Λ]

omit [IsAlgClosed K] in
theorem P1.isLocallyClosed_univ : IsLocallyClosed (Set.univ : Set (P1 K)) :=
  isClosed_univ.isLocallyClosed

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_KumEt =====
section

/-!
# S4-EtCompact, part 43: Kummer covers and local factorisation (curve core v4, algebra bricks LT/LF)

* `kumPoly N u = X^N - C u`, `kumPair hN0 hN hu : StandardEtalePair B` (`g = 1`), `kumEquiv`:
  its ring is `B[T]/(T^N - u)`;
* **`etale_kum`**: `B[T]/(T^N - u)` is étale over `B` when `N` and `u` are units of `B`;
* **`comap_surjective_kum`**: its prime spectrum maps onto that of `B` (free of rank `N`, faithfully flat);
* `root_pow_kum`: `T^N = u`;
* **`exists_mul_eq_unit_mul_pow`** (LF): `B` a noetherian domain, formally unramified and essentially of finite
  type over `A`, `w` a prime of `B` over the principal prime `(π)` of `A`, `π ≠ 0` in `B`: every `a ≠ 0` of `B`
  satisfies `s * a = v * π^n` with `s, v ∉ w`.
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.KumEt

section Kummer

end Kummer

section LF

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsNoetherianRing B] [Algebra A B]
  [Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B]

/-- **Local factorisation (LF)**: at a prime `w` of `B` over the principal prime `(π)` of `A`, every `a ≠ 0`
is a unit times a power of `π` near `w`: `s * a = v * π^n` with `s, v ∉ w`. -/
theorem exists_mul_eq_unit_mul_pow (π : A) (w : Ideal B) [w.IsPrime]
    (hw : w.comap (algebraMap A B) = Ideal.span {π}) (hπ : algebraMap A B π ≠ 0) {a : B} (ha : a ≠ 0) :
    ∃ (n : ℕ) (v s : B), v ∉ w ∧ s ∉ w ∧ s * a = v * algebraMap A B π ^ n := by
  have : (Ideal.span {π}).IsPrime := hw ▸ Ideal.comap_isPrime (algebraMap A B) w
  have : w.LiesOver (Ideal.span {π}) := ⟨hw.symm⟩
  let _ := Localization.AtPrime.algebraOfLiesOver (Ideal.span {π}) w
  have : Algebra.IsUnramifiedAt A w := Algebra.FormallyUnramified.comp A B (Localization.AtPrime w)
  have hm := ((Algebra.isUnramifiedAt_iff_map_eq A (Ideal.span {π}) w).mp inferInstance).2
  rw [Ideal.map_span, Set.image_singleton] at hm
  have hinj : Function.Injective (algebraMap B (Localization.AtPrime w)) :=
    IsLocalization.injective (Localization.AtPrime w) (Ideal.primeCompl_le_nonZeroDivisors w)
  have hπ' : algebraMap A (Localization.AtPrime w) π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime w)]
    exact fun h => hπ (hinj (h.trans (map_zero _).symm))
  have hprinc : (IsLocalRing.maximalIdeal (Localization.AtPrime w)).IsPrincipal := ⟨⟨_, hm.symm⟩⟩
  have ha' : algebraMap B (Localization.AtPrime w) a ≠ 0 := fun h => ha (hinj (h.trans (map_zero _).symm))
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal (R := Localization.AtPrime w) hprinc
    (Ideal.span {algebraMap B (Localization.AtPrime w) a}) (by simpa using ha')
  rw [← hm, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at hn
  obtain ⟨c, hc⟩ := hn
  obtain ⟨⟨v, s⟩, hvs⟩ := IsLocalization.surj w.primeCompl (↑c⁻¹ : Localization.AtPrime w)
  refine ⟨n, v, s, ?_, s.2, ?_⟩
  · intro hv
    have hu : IsUnit (algebraMap B (Localization.AtPrime w) v) := by
      rw [← hvs]; exact c⁻¹.isUnit.mul (IsLocalization.map_units (Localization.AtPrime w) s)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime w) w v).mp hu hv
  · apply hinj
    have ha2 : algebraMap B (Localization.AtPrime w) a = algebraMap A (Localization.AtPrime w) π ^ n * ↑c⁻¹ := by
      rw [← hc, mul_assoc, Units.mul_inv, mul_one]
    rw [map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, ha2, ← hvs]
    ring

end LF

end RamanujanPetersson.EtCompact.KumEt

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

/-- **Lisse ⊞ lisse is lisse.** -/
theorem IsLisse.biprod' {F G : EtSh Λ X} (hF : IsLisse Λ F) (hG : IsLisse Λ G) : IsLisse Λ (F ⊞ G) := by
  intro x
  obtain ⟨U, u, hu, M, hM, ⟨e⟩⟩ := hF x
  obtain ⟨V, v, hv, N, hN, ⟨e'⟩⟩ := hG x
  obtain ⟨W, w, hw, a, b, ha, hb⟩ := exists_common_refinement U V u v (hv.trans hu.symm)
  have : PreservesBinaryBiproducts (pull W.hom Λ) := preservesBinaryBiproducts_of_preservesBiproducts _
  refine ⟨W, w, hw.trans hu, M ⊞ N, ?_, ⟨(pull W.hom Λ).mapBiprod F G ≪≫ biprod.mapIso
    ((pullCongr Λ ha).app F ≪≫ restrictLocalIso U M e a)
    ((pullCongr Λ hb).app G ≪≫ restrictLocalIso V N e' b) ≪≫
      ((constantSheaf W.left.smallEtaleTopology (ModuleCat.{u} Λ)).mapBiprod M N).symm⟩⟩
  exact Module.Finite.equiv (ModuleCat.biprodIsoProd M N).toLinearEquiv.symm

end RamanujanPetersson.EtCompact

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

end Alpha

section Main

variable {A} {Λ : Type} [CommRing Λ]
  {Ns I Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))} (ι : Ns ⟶ I) (p : I ⟶ Q)

/-- **The global Kummer section at `π`**. -/
theorem exists_globQ (hex : ∀ y, (((geomPtAt (x0 A)).stalkF Λ).map p).hom y = 0 →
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
        ∀ y : Spec (CommRingCat.of A), π ∉ y.asIdeal → y ∈ Supp.Good A (a ≫ c) := by
  have hι : Function.Injective (((geomPtAt (x0 A)).stalkF Λ).map ι).hom :=
    (ModuleCat.mono_iff_injective _).1 ((mono_iff_stalk Λ ι).1 inferInstance (x0 A))
  -- the root `ϖ`
  have : NeZero ((d : ℕ) : SeparableClosure (κ0 A)) := ⟨by
    rw [← map_natCast (algebraMap A (SeparableClosure (κ0 A)))]
    exact (hdA.map _).ne_zero⟩
  obtain ⟨ϖ, hϖ⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap A (SeparableClosure (κ0 A)) π) d
  have hπ0 : algebraMap A (SeparableClosure (κ0 A)) π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A (κ0 A) (SeparableClosure (κ0 A))]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective A (κ0 A))).2 hπ)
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
  -- local triviality over `A[1/π]`
  let B := Localization.Away π
  let u : Fin 1 → Bˣ := fun _ => (IsLocalization.Away.algebraMap_isUnit (S := B) π).unit
  have hkc : KC A ι p hζ B (Supp.sc (alpha A _ hy) ((etPull (gen A)).obj (specEt A B))) u (fun _ => r) := by
    intro a'
    refine ⟨m, ?_, fun _ => ϖ, fun _ => ?_, fun σ _ => ?_⟩
    · exact ((Supp.stalk_sc (alpha A _ hy) (x0 A) _ a').symm.trans (alpha_stalk A _ hy)).symm
    · show ϖ ^ d = phiB A a' ((IsLocalization.Away.algebraMap_isUnit (S := B) π).unit : B)
      rw [IsUnit.unit_spec, AlgHom.commutes, hϖ]
    · rw [Fin.sum_univ_one]
      exact Obs.obs_eq_of hι (hm σ).symm
  obtain ⟨V', F, hF, f, hf⟩ := LT.exists_lift hex hdA hζ hζG 1 B _ u (fun _ => r) hkc
  have hr := PrimeSpectrum.localization_away_comap_range B π
  obtain ⟨c₀, hc₀⟩ : y ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) := by
    rw [hr]
    exact hy'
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

end Main

end RamanujanPetersson.EtCompact.GlobQ

end

end

-- ===== S4.Def_RP_EtSheaves_FVFull =====
section

/-!
# S4-EtSheaves, part O10e(iii): `V ↦ F_V` is fully faithful

* `Spec A` is connected for a domain `A` (`preconnectedSpace_SX`).
* `FV_hom_ext`: maps `F_V ⟶ F_W` (finite `V`, `W`) agreeing on one stalk (read through `stalkFVAt`) are equal.
* For `C = coverOf L` (`L` finite Galois unramified over `A`), `galFV = resL ∘ genToPi1` at the generic point is onto
  `G = Gal(L/K)` (`galFV_gen_surjective`).
* `genMap φ : V → W`, the generic-stalk map of `φ : F_V ⟶ F_W`, is `G`-equivariant (`genMap_equivariant`).
* **`FV_full`**: every `φ : F_V ⟶ F_W` is `FVMap (genMap φ)`; `genMap_FVMap`; **`homEquiv`**:
  `(F_V ⟶ F_W) ≃ {f : V →ₗ W // f G-equivariant}`; `FVMap_id`, `FVMap_comp` (functoriality).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

open GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

/-- `Spec A` is connected for a domain `A`. -/
instance preconnectedSpace_SX (A : Type) [CommRing A] [IsDomain A] : PreconnectedSpace (SX A) :=
  inferInstance

section Ext

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]
  {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]
  (ρV : Representation Λ C.G V) (ρW : Representation Λ C.G W)

/-- **Maps `F_V ⟶ F_W` are determined by one stalk** (read through `stalkFVAt`). -/
theorem FV_hom_ext [Module.Finite Λ V] [Module.Finite Λ W] {φ ψ : FV C Λ ρV ⟶ FV C Λ ρW} (s : GeomPt (SX A))
    (l : Spec (CommRingCat.of s.Ω) ⟶ SY C) (hl : l ≫ pr C = s.pt)
    (h : ∀ w, (stalkFVAt Λ ρW s l hl).hom.hom (((s.stalkF Λ).map φ).hom w) =
      (stalkFVAt Λ ρW s l hl).hom.hom (((s.stalkF Λ).map ψ).hom w)) : φ = ψ :=
  stalk_faithful (isLisse_FV Λ ρV) (isLisse_FV Λ ρW).isLocConst s
    (ModuleCat.hom_ext (LinearMap.ext fun w =>
      (iso_hom_inv_apply Λ (stalkFVAt Λ ρW s l hl) _).symm.trans
        ((congrArg (stalkFVAt Λ ρW s l hl).inv.hom (h w)).trans
          (iso_hom_inv_apply Λ (stalkFVAt Λ ρW s l hl) _))))

/-- The map `V → W` induced by `φ : F_V ⟶ F_W` on the stalk at `s`, read through `stalkFVAt` at a lift `l`. -/
def fvStalkMap (s : GeomPt (SX A)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY C) (hl : l ≫ pr C = s.pt)
    (φ : FV C Λ ρV ⟶ FV C Λ ρW) : V →ₗ[Λ] W :=
  (stalkFVAt Λ ρW s l hl).hom.hom ∘ₗ ((s.stalkF Λ).map φ).hom ∘ₗ (stalkFVAt Λ ρV s l hl).inv.hom

theorem fvStalkMap_apply (s : GeomPt (SX A)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY C) (hl : l ≫ pr C = s.pt)
    (φ : FV C Λ ρV ⟶ FV C Λ ρW) (v : V) :
    fvStalkMap Λ ρV ρW s l hl φ v =
      (stalkFVAt Λ ρW s l hl).hom.hom (((s.stalkF Λ).map φ).hom ((stalkFVAt Λ ρV s l hl).inv.hom v)) :=
  (LinearMap.comp_apply _ _ v).trans
    (congrArg (stalkFVAt Λ ρW s l hl).hom.hom (LinearMap.comp_apply _ _ v))

/-- `FVMap` of the stalk map of `φ` is `φ` (any equivariance proof). -/
theorem FVMap_fvStalkMap [Module.Finite Λ V] [Module.Finite Λ W] (s : GeomPt (SX A))
    (l : Spec (CommRingCat.of s.Ω) ⟶ SY C) (hl : l ≫ pr C = s.pt) (φ : FV C Λ ρV ⟶ FV C Λ ρW)
    (h : ∀ g : C.G, fvStalkMap Λ ρV ρW s l hl φ ∘ₗ ρV g = ρW g ∘ₗ fvStalkMap Λ ρV ρW s l hl φ) :
    FVMap Λ ρV ρW (fvStalkMap Λ ρV ρW s l hl φ) h = φ :=
  FV_hom_ext Λ ρV ρW s l hl fun w =>
    (stalkFVAt_FVMap_hom Λ ρV ρW (fvStalkMap Λ ρV ρW s l hl φ) h s l hl w).trans <|
      (fvStalkMap_apply Λ ρV ρW s l hl φ ((stalkFVAt Λ ρV s l hl).hom.hom w)).trans <|
        congrArg (fun y => (stalkFVAt Λ ρW s l hl).hom.hom (((s.stalkF Λ).map φ).hom y))
          (iso_hom_inv_apply Λ (stalkFVAt Λ ρV s l hl) w)

/-- **The stalk map at `x̄` is `G`-equivariant when `galFV` is onto.** -/
theorem fvStalkMap_equivariant (x : SX A) (l : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ SY C)
    (hl : l ≫ pr C = (geomPtAt x).pt) (hs : Function.Surjective (galFV x l hl))
    (φ : FV C Λ ρV ⟶ FV C Λ ρW) (g : C.G) :
    fvStalkMap Λ ρV ρW (geomPtAt x) l hl φ ∘ₗ ρV g = ρW g ∘ₗ fvStalkMap Λ ρV ρW (geomPtAt x) l hl φ := by
  obtain ⟨σ, rfl⟩ := hs g
  refine LinearMap.ext fun v => ?_
  have h1 := galRep_FV Λ ρV x l hl σ v
  have h2 := LinearMap.congr_fun (galRep_natural Λ φ x σ) ((stalkFVAt Λ ρV (geomPtAt x) l hl).inv.hom v)
  have h2' := ((LinearMap.comp_apply _ _ _).symm.trans h2).trans (LinearMap.comp_apply _ _ _)
  have h3 := stalkFVAt_galRep Λ ρW x l hl σ
    ((((geomPtAt x).stalkF Λ).map φ).hom ((stalkFVAt Λ ρV (geomPtAt x) l hl).inv.hom v))
  exact (LinearMap.comp_apply _ _ v).trans <|
    (fvStalkMap_apply Λ ρV ρW (geomPtAt x) l hl φ _).trans <|
    (congrArg (fun u => (stalkFVAt Λ ρW (geomPtAt x) l hl).hom.hom ((((geomPtAt x).stalkF Λ).map φ).hom u))
      h1.symm).trans <|
    (congrArg (stalkFVAt Λ ρW (geomPtAt x) l hl).hom.hom h2').trans <|
    h3.trans <|
    (congrArg (ρW (galFV x l hl σ)) (fvStalkMap_apply Λ ρV ρW (geomPtAt x) l hl φ v).symm).trans
      (LinearMap.comp_apply _ _ v).symm

end Ext

section Full

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]
  (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)

/-- At the generic point, `galFV = resL ∘ genToPi1` is onto `G = Gal(L/K)`. -/
theorem galFV_gen_surjective :
    Function.Surjective (galFV (genPt A) (lGen A K L hL) (hlGen A K L hL)) := fun g => by
  obtain ⟨τ, rfl⟩ := resL_surjective A K L hL g
  obtain ⟨σ, rfl⟩ := genToPi1_surjective A K τ
  exact ⟨σ, galFV_gen A K L hL σ⟩

variable (Λ : Type) [CommRing Λ] {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]
  (ρV : Representation Λ (coverOf A K L hL).G V) (ρW : Representation Λ (coverOf A K L hL).G W)

/-- The map `V → W` induced by `φ : F_V ⟶ F_W` on generic stalks (`(F_V)_η̄ ≅ V` by `stalkFVAt`). -/
abbrev genMap (φ : FV (coverOf A K L hL) Λ ρV ⟶ FV (coverOf A K L hL) Λ ρW) : V →ₗ[Λ] W :=
  fvStalkMap Λ ρV ρW (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL) φ

theorem genMap_apply (φ : FV (coverOf A K L hL) Λ ρV ⟶ FV (coverOf A K L hL) Λ ρW) (v : V) :
    genMap A K L hL Λ ρV ρW φ v =
      (stalkFVAt Λ ρW (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL)).hom.hom
        ((((geomPtAt (genPt A)).stalkF Λ).map φ).hom
          ((stalkFVAt Λ ρV (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL)).inv.hom v)) :=
  (LinearMap.comp_apply _ _ v).trans
    (congrArg (stalkFVAt Λ ρW (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL)).hom.hom
      (LinearMap.comp_apply _ _ v))

/-- **The generic-stalk map of `φ : F_V ⟶ F_W` is `G`-equivariant.** -/
theorem genMap_equivariant (φ : FV (coverOf A K L hL) Λ ρV ⟶ FV (coverOf A K L hL) Λ ρW)
    (g : (coverOf A K L hL).G) :
    genMap A K L hL Λ ρV ρW φ ∘ₗ ρV g = ρW g ∘ₗ genMap A K L hL Λ ρV ρW φ :=
  fvStalkMap_equivariant Λ ρV ρW (genPt A) (lGen A K L hL) (hlGen A K L hL)
    (galFV_gen_surjective A K L hL) φ g

/-- **`V ↦ F_V` is full**: every `φ : F_V ⟶ F_W` is `FVMap` of its generic-stalk map. -/
theorem FV_full [Module.Finite Λ V] [Module.Finite Λ W]
    (φ : FV (coverOf A K L hL) Λ ρV ⟶ FV (coverOf A K L hL) Λ ρW) :
    FVMap Λ ρV ρW (genMap A K L hL Λ ρV ρW φ) (genMap_equivariant A K L hL Λ ρV ρW φ) = φ :=
  FVMap_fvStalkMap Λ ρV ρW (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL) φ
    (genMap_equivariant A K L hL Λ ρV ρW φ)

end Full

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtCompact_FVExact =====
section

/-!
# S4-EtCompact, O9b part 3: `F_V` over one Galois cover is exact

For a finite Galois cover `C` of `Spec A` and equivariant maps `V₁ →ᶠ V₂ →ᵍ V₃` of `C.G`-representations:
* `FVMap_comp_eq_zero`: `g ∘ f = 0` gives `F(f) ≫ F(g) = 0`;
* **`FV_shortExact`**: if `0 → V₁ → V₂ → V₃ → 0` is exact, then `0 → F_{V₁} → F_{V₂} → F_{V₃} → 0` is a short
  exact sequence of etale sheaves (checked on every stalk: each geometric point lifts to the cover, and there the
  stalk sequence is the `V`-sequence).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]
  {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module Λ V₁] [AddCommGroup V₂] [Module Λ V₂]
  [AddCommGroup V₃] [Module Λ V₃]
  (ρ₁ : Representation Λ C.G V₁) (ρ₂ : Representation Λ C.G V₂) (ρ₃ : Representation Λ C.G V₃)
  (f : V₁ →ₗ[Λ] V₂) (g : V₂ →ₗ[Λ] V₃) (hf : ∀ σ : C.G, f ∘ₗ ρ₁ σ = ρ₂ σ ∘ₗ f)
  (hg : ∀ σ : C.G, g ∘ₗ ρ₂ σ = ρ₃ σ ∘ₗ g)

variable (hinj : Function.Injective f) (hsurj : Function.Surjective g)
  (hex : LinearMap.range f = LinearMap.ker g)

include hex in
theorem comp_eq_zero_of_range_eq_ker : g ∘ₗ f = 0 := by
  refine LinearMap.ext fun v => ?_
  have : f v ∈ LinearMap.ker g := hex ▸ LinearMap.mem_range_self f v
  exact this

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_SheafExt =====
section

/-!
# S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`

* `isRepExt_stalk`: the stalk at `x̄` of a short exact `0 → G → P → Λ_X → 0` is an extension of Galois
  representations (`unitCoord : (Λ_X)_x̄ ≅ Λ`);
* `extMap` (algebra): the map of extensions over `u : M₁ → M₂` in the coordinates `extIso`, with
  `extMap_equivariant`, `extMap_i`, `extMap_w`;
* `Realizes c f g w`: `w` lifts `1` and `σ w - w = f (c σ)` at the generic stalk;
* **`extClass_comp_eq`**: if `S₁` realizes `c₁`, `S₂` realizes `c₂` (`S₂` lisse in the middle) and `u_η̄ ∘ c₁ = c₂`,
  then `[S₁] ∘ u = [S₂]` in `Ext¹(Λ_X, G₂)`;
* `exists_iso_of_stalk`: lisse sheaves with equivariantly isomorphic generic stalks are isomorphic, with the given
  stalk map.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

universe u

section Alg

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M₁ M₂ E₁ E₂ : Type*} [AddCommGroup M₁] [Module Λ M₁]
  [AddCommGroup M₂] [Module Λ M₂] [AddCommGroup E₁] [Module Λ E₁] [AddCommGroup E₂] [Module Λ E₂]
  {ρ₁ : Representation Λ G M₁} {ρ₂ : Representation Λ G M₂} {ρE₁ : Representation Λ G E₁}
  {ρE₂ : Representation Λ G E₂} {i₁ : M₁ →ₗ[Λ] E₁} {i₂ : M₂ →ₗ[Λ] E₂} {p₁ : E₁ →ₗ[Λ] Λ} {p₂ : E₂ →ₗ[Λ] Λ}

theorem extRep_prodMap {c₁ : G → M₁} {c₂ : G → M₂} (hc₁ : IsCocycle ρ₁ c₁) (hc₂ : IsCocycle ρ₂ c₂)
    (u : M₁ →ₗ[Λ] M₂) (hu : ∀ g, u ∘ₗ ρ₁ g = ρ₂ g ∘ₗ u) (huc : ∀ g, u (c₁ g) = c₂ g) (g : G) (v : M₁ × Λ) :
    LinearMap.prodMap u LinearMap.id (extRep ρ₁ c₁ hc₁ g v) =
      extRep ρ₂ c₂ hc₂ g (LinearMap.prodMap u LinearMap.id v) := by
  have h1 : u (ρ₁ g v.1) = ρ₂ g (u v.1) := LinearMap.congr_fun (hu g) v.1
  rw [extRep_apply, extRep_apply]
  refine Prod.ext ?_ rfl
  simp only [LinearMap.prodMap_apply, LinearMap.id_apply, map_add, map_smul, huc, h1]

variable (h₁ : IsRepExt ρ₁ ρE₁ i₁ p₁) (w₁ : E₁) (hw₁ : p₁ w₁ = 1) (h₂ : IsRepExt ρ₂ ρE₂ i₂ p₂) (w₂ : E₂)
  (hw₂ : p₂ w₂ = 1) (u : M₁ →ₗ[Λ] M₂)

theorem extIsoFun_self : extIsoFun h₁ w₁ hw₁ w₁ = (0, 1) := by
  refine Prod.ext (h₁.inj ?_) hw₁
  rw [i_extIsoFun_fst, hw₁, one_smul, sub_self]
  exact (map_zero i₁).symm

/-- The map of extensions `E₁ → E₂` over `u`, in the coordinates `extIso`. -/
def extMap : E₁ →ₗ[Λ] E₂ :=
  (extIso h₂ w₂ hw₂).symm.toLinearMap ∘ₗ LinearMap.prodMap u LinearMap.id ∘ₗ (extIso h₁ w₁ hw₁).toLinearMap

end Alg

section General

end General

section Spec

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

/-- The generic stalk map of a sheaf map on `Spec A`. -/
abbrev gs {F G : EtSh Λ (Spec (CommRingCat.of A))} (φ : F ⟶ G) :
    stalk Λ F (genPt A) →ₗ[Λ] stalk Λ G (genPt A) :=
  (((geomPtAt (genPt A)).stalkF Λ).map φ).hom

/-- `(P, f, g, w)` **realizes the `π₁`-cocycle `c`**: `g_η̄ w = 1` and `σ w - w = f_η̄ (c σ)`. -/
structure Realizes {G P : EtSh Λ (Spec (CommRingCat.of A))} (c : Pi1 A K → stalk Λ G (genPt A))
    (f : G ⟶ P) (g : P ⟶ unitSh Λ (Spec (CommRingCat.of A))) (w : stalk Λ P (genPt A)) : Prop where
  one : gs A g w = oneStalk Λ (genPt A)
  coc : ∀ σ : Gal (genPt A), galRep Λ P (genPt A) σ w - w = gs A f (c (genToPi1 A K σ))

omit [IsIntegrallyClosed A] in
theorem gs_comp_apply {F G P : EtSh Λ (Spec (CommRingCat.of A))} (φ : F ⟶ G) (ψ : G ⟶ P)
    (v : stalk Λ F (genPt A)) : gs A (φ ≫ ψ) v = gs A ψ (gs A φ v) := by
  show (((geomPtAt (genPt A)).stalkF Λ).map (φ ≫ ψ)).hom v = _
  rw [Functor.map_comp]
  rfl

omit [IsIntegrallyClosed A] in
theorem gs_sub_apply {F G : EtSh Λ (Spec (CommRingCat.of A))} (φ ψ : F ⟶ G) (v : stalk Λ F (genPt A)) :
    gs A (φ - ψ) v = gs A φ v - gs A ψ v := by
  show (((geomPtAt (genPt A)).stalkF Λ).map (φ - ψ)).hom v = _
  rw [Functor.map_sub]
  rfl

end Spec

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

end OpenIm

section OpenCut

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

theorem wvSet_bot (O : X.Opens) : wvSet O ⊥ = Set.univ ∩ (O : Set X) := by
  ext x
  rw [mem_wvSet, Set.univ_inter, SetLike.mem_coe]
  simp

end OpenCut

section A1

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ]

/-- `j^* Λ_{P^1} ≅ Λ_{A^1}` along the chart. -/
def A1.resUnitIso : (res (chartA1 K) Λ).obj (unitSh Λ (P1 K)) ≅ unitSh Λ (A1 K) :=
  ((pullIsoRes (chartA1 K) Λ).app _).symm ≪≫ pullConst Λ (chartA1 K) (ModuleCat.of Λ Λ)

end A1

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

variable {C : Type v} [Category.{w} C] [Abelian C] [HasExt.{u} C]

/-- **The connecting map `Ext^{n₀}(S.X₁, Y) ⟶ Ext^{n₁}(S.X₃, Y)` is bijective** when `Ext^{n₀}(S.X₂, Y)` and
`Ext^{n₁}(S.X₂, Y)` vanish. -/
theorem precomp_extClass_bijective {S : ShortComplex C} (hS : S.ShortExact) (Y : C) {n₀ n₁ : ℕ}
    (h : 1 + n₀ = n₁) (h₀ : Subsingleton (Ext S.X₂ Y n₀)) (h₁ : Subsingleton (Ext S.X₂ Y n₁)) :
    Function.Bijective (hS.extClass.precomp Y h) := by
  refine ⟨(injective_iff_map_eq_zero _).2 (fun x hx => ?_), fun x₃ => ?_⟩
  · have hx' : hS.extClass.comp x h = 0 := hx
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS Y x h hx'
    rw [← hx₂, Subsingleton.elim x₂ 0, Ext.comp_zero]
  · obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS Y x₃ (Subsingleton.elim _ _) h
    exact ⟨x₁, hx₁⟩

end ExtGen

section MV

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

-- ===== S4.Def_RP_EtCompact_Gm =====
section

/-!
# S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)

* `LX k = k[X]_X`: a domain, a principal ideal ring; `Algebra (LX k) k(X)` with `IsScalarTower` and
  `IsFractionRing`; **`LX.unit_eq`**: every unit of `k[X]_X` is `c X^m` in `k(X)`.
* `chartGm k : Spec k[X]_X ⟶ P^1_k` (open immersion), **`P1.opensRange_chartGm`**: its range is the overlap
  `range chartA1 ⊓ range chartA1'`.
* **`P1.h2EquivGm`**: `H^2(P^1, Λ) ≃ H^1(G_m, Λ)` when `H^1(A^1, Λ) = H^2(A^1, Λ) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Polynomial

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section LX

variable (k : Type u) [Field k]

theorem LX.isUnit_X : IsUnit (algebraMap k[X] (RatFunc k) X) :=
  isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 X_ne_zero)

instance LX.algebraRatFunc : Algebra (LX k) (RatFunc k) :=
  (Localization.awayLift (algebraMap k[X] (RatFunc k)) X (LX.isUnit_X k)).toAlgebra

theorem LX.algebraMap_algebraMap (p : k[X]) :
    algebraMap (LX k) (RatFunc k) (algebraMap k[X] (LX k) p) = algebraMap k[X] (RatFunc k) p :=
  IsLocalization.Away.lift_eq (hg := LX.isUnit_X k) (a := p)

instance LX.isScalarTower : IsScalarTower k[X] (LX k) (RatFunc k) :=
  IsScalarTower.of_algebraMap_eq (fun p => (LX.algebraMap_algebraMap k p).symm)

theorem LX.injective : Function.Injective (algebraMap k[X] (LX k)) :=
  IsLocalization.injective (LX k) (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)

/-- **Units of `k[X]_X`**: `u = c X^m` in `k(X)`, `c ≠ 0`. -/
theorem LX.unit_eq (u : (LX k)ˣ) :
    ∃ (c : k) (m : ℤ), c ≠ 0 ∧ algebraMap (LX k) (RatFunc k) u = RatFunc.C c * RatFunc.X ^ m := by
  obtain ⟨⟨p, ⟨_, s, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (X : k[X])) (u : LX k)
  obtain ⟨⟨q, ⟨_, t, rfl⟩⟩, hq⟩ := IsLocalization.surj (Submonoid.powers (X : k[X])) ((u⁻¹ : (LX k)ˣ) : LX k)
  simp only at hp hq
  have hpq : p * q = X ^ (s + t) := by
    apply LX.injective k
    rw [map_mul, ← hp, ← hq, pow_add, map_mul]
    calc (u : LX k) * algebraMap k[X] (LX k) (X ^ s) * ((↑u⁻¹ : LX k) * algebraMap k[X] (LX k) (X ^ t))
        = ((u : LX k) * ↑u⁻¹) * (algebraMap k[X] (LX k) (X ^ s) * algebraMap k[X] (LX k) (X ^ t)) := by ring
      _ = _ := by rw [Units.mul_inv, one_mul]
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow (prime_X (R := k)) (s + t)).1 (Dvd.intro q hpq)
  obtain ⟨w, hw⟩ := hi.symm
  obtain ⟨c, hc, hcw⟩ := Polynomial.isUnit_iff.1 w.isUnit
  have hpe : p = X ^ i * C c := by
    rw [hcw, hw]
  refine ⟨c, (i : ℤ) - s, hc.ne_zero, ?_⟩
  have h1 := congrArg (algebraMap (LX k) (RatFunc k)) hp
  rw [map_mul, LX.algebraMap_algebraMap, LX.algebraMap_algebraMap, hpe, map_mul, map_pow, map_pow,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C] at h1
  have hX0 : (RatFunc.X : RatFunc k) ^ s ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  rw [zpow_sub₀ RatFunc.X_ne_zero, zpow_natCast, zpow_natCast, ← mul_div_assoc, eq_div_iff hX0, h1]
  ring

end LX

section Chart

end Chart

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPi1_Ram =====
section

/-!
# S4-EtPi1, O1: trivial inertia gives ramification index one, with no perfectness hypothesis

Mathlib's `Ideal.card_inertia_eq_ramificationIdxIn` needs a perfect residue field at the base prime. The residue fields
of `F[x₁, …, xₙ]` at height-one primes are not perfect for `n ≥ 2`, so here:

* `card_stabilizer_le`: `|D_P| ≤ |I_P| · f(P|p)` for any Galois `R → S` (`S/R` finite): the decomposition group modulo
  inertia is `Aut(κ(P)/κ(p))` (`IsFractionRing.stabilizerQuotientInertiaEquiv`, no separability needed), and
  `|Aut| ≤ [κ(P) : κ(p)]` (`AlgEquiv.card_le`).
* `ramificationIdxIn_eq_one_of_inertia_eq_bot`: if `I_P = ⊥` then `e(p) = 1` (fundamental identity
  `#primes · e · f = |G|` and orbit-stabilizer `#primes · |D_P| = |G|` give `e f = |D_P| ≤ f`).
* `dvd_log_valuation_of_inertia`: over a Dedekind `R` with fraction field `K`, for `L/K` finite Galois whose inertia
  groups on `integralClosure R L` are all trivial: `α ∈ L`, `α ^ N = a ∈ K` ⟹ `N ∣ v(a)` at every place `v` of `R`.
-/

set_option autoImplicit false

open IsDedekindDomain

namespace RamanujanPetersson
namespace EtPi1

open scoped Pointwise

section Ram

variable {R S G : Type} [CommRing R] [CommRing S] [Algebra R S] [Group G]
  [MulSemiringAction G S] [IsGaloisGroup G R S] [Finite G]

attribute [local instance] Ideal.Quotient.field in
/-- `|D_P| ≤ |I_P| · f(P|p)`, with no separability hypothesis on the residue field extension. -/
theorem card_stabilizer_le [Module.Finite R S] (p : Ideal R) [p.IsPrime]
    (P : Ideal S) [P.LiesOver p] [P.IsPrime] :
    Nat.card (MulAction.stabilizer G P) ≤ Nat.card (P.inertia G) * P.inertiaDeg R := by
  let := Localization.AtPrime.algebraOfLiesOver p P
  have heq : (algebraMap (S ⧸ P) P.ResidueField).comp (algebraMap (R ⧸ p) (S ⧸ P)) =
      (algebraMap p.ResidueField P.ResidueField).comp (algebraMap (R ⧸ p) p.ResidueField) := by
    ext
    simp [← IsScalarTower.algebraMap_apply]
  let := ((algebraMap (S ⧸ P) P.ResidueField).comp (algebraMap (R ⧸ p) (S ⧸ P))).toAlgebra
  have : IsScalarTower (R ⧸ p) (S ⧸ P) P.ResidueField := .of_algebraMap_eq' rfl
  have : IsScalarTower (R ⧸ p) p.ResidueField P.ResidueField := .of_algebraMap_eq' heq
  have : Module.Finite p.ResidueField P.ResidueField := inferInstance
  have hidx : Subgroup.index _ = _ := Nat.card_congr
    (IsFractionRing.stabilizerQuotientInertiaEquiv G p P p.ResidueField P.ResidueField).toEquiv
  have hle : Nat.card Gal(P.ResidueField/p.ResidueField) ≤
      Module.finrank p.ResidueField P.ResidueField := by
    exact Nat.card_eq_fintype_card.trans_le (AlgEquiv.card_le (F := p.ResidueField) (K := P.ResidueField))
  have hst : Nat.card (MulAction.stabilizer G P) =
      Nat.card (P.inertia G) * Nat.card Gal(P.ResidueField/p.ResidueField) := by
    rw [← hidx, ← ((P.inertia G).subgroupOf (MulAction.stabilizer G P)).card_mul_index,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Ideal.inertia_le_stabilizer (M := G) P)).toEquiv,
      AddSubgroup.subgroupOf_inertia]
  rw [hst, Ideal.inertiaDeg_eq p P]
  exact Nat.mul_le_mul_left _ hle

end Ram

section Val

variable (R K L : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [Algebra R L] [IsScalarTower R K L]

/-- Every inertia group of `Gal(L/K)` acting on the integral closure of `R` in `L` is trivial. -/
def InertiaTrivial : Prop :=
  ∀ Q : Ideal (integralClosure R L), Q.IsPrime → Q.inertia (L ≃ₐ[K] L) = ⊥

include K in
omit [IsDedekindDomain R] [FiniteDimensional K L] [IsGalois K L] in
theorem algebraMap_integralClosure_injective :
    Function.Injective (algebraMap R (integralClosure R L)) := by
  intro a b h
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  exact hinj (by simpa using congrArg Subtype.val h)

theorem exists_heightOne_under {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra R B]
    [Module.IsTorsionFree R B] [Algebra.IsIntegral R B] (v : HeightOneSpectrum R) :
    ∃ w : HeightOneSpectrum B, w.under R = v := by
  obtain ⟨Q, -, hQ, hQv⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B) v.asIdeal ⊥ (by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1
      (Module.isTorsionFree_iff_algebraMap_injective.1 inferInstance)]
    exact bot_le)
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [← hQv, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1
      (Module.isTorsionFree_iff_algebraMap_injective.1 inferInstance)]
  exact ⟨⟨Q, hQ, hQ0⟩, HeightOneSpectrum.ext hQv⟩

end Val

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1_Tr =====
section

/-!
# S4-EtPi1, O2: trivial inertia passes to intermediate fields and to larger base rings

* `inertia_eq_bot_of_tower`: `K ⊆ K' ⊆ L`, `A → R'` with `A → R' → L` and `R' → K' → L` compatible: if every inertia
  group of `Gal(L/K)` on `integralClosure A L` is trivial, then every inertia group of `Gal(L/K')` on
  `integralClosure R' L` is trivial (an inertia element of `Gal(L/K')` restricts to an inertia element of `Gal(L/K)` at
  the prime `Q' ∩ integralClosure A L`).
* `inertia_eq_bot_of_unramSet`: the same for `L ∈ unramSet A K` (input of `dvd_log_valuation_of_inertia`, `EtPi1_Ram`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1

section Tower

variable {A K L : Type} [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L]
  {K' R' : Type} [Field K'] [CommRing R'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
  [Algebra A R'] [Algebra R' L] [IsScalarTower A R' L] [Algebra R' K'] [IsScalarTower R' K' L]

/-- The inclusion `integralClosure A L → integralClosure R' L`. -/
def closureIncl : integralClosure A L →+* integralClosure R' L where
  toFun x := ⟨(x : L), x.2.tower_top⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem closureIncl_coe (x : integralClosure A L) :
    ((closureIncl (A := A) (L := L) (R' := R') x : integralClosure R' L) : L) = x := rfl

end Tower

section UnramSet

end UnramSet

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1_Ufd =====
section

/-!
# S4-EtPi1, O4: valuations at prime elements of a UFD, and `N`-th powers

* `exists_associated_pow_of_dvd_multiplicity`: in a UFD, if `N ∣ multiplicity π f` for every prime `π`, then `f` is
  associated to an `N`-th power (`normalizedFactors f = N • t`).
* `exists_eq_unit_mul_pow`: for `a ≠ 0` in the fraction field `K` of a UFD `R`, if `N` divides
  `ord_π(den a) - ord_π(num a)` for every prime `π`, then `a = u · b ^ N` with `u ∈ Rˣ`, `b ∈ K` (the reduced fraction
  `num/den` has coprime parts, so `N` divides both orders).
* `isDedekindDomain_atPrime`: for `R` noetherian and `π ≠ 0` with `(π)` prime, `D = R_(π)` is a Dedekind domain (a
  noetherian local domain with principal maximal ideal, `tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain`).
* `place π D hπ`: the closed point of `Spec D` as a height-one prime; `log_intValuation_place`:
  `log v(f) = -ord_π(f)` for `f ∈ R`, and `log_valuation_place`: `log v(a) = ord_π(den a) - ord_π(num a)` for `a ∈ K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsLocalRing IsDedekindDomain

namespace RamanujanPetersson
namespace EtPi1

section Pow

variable {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

theorem num_ne_zero {a : K} (ha : a ≠ 0) : IsFractionRing.num R a ≠ 0 := by
  intro h
  apply ha
  rw [← IsFractionRing.mk'_num_den' R a, h, map_zero, zero_div]

theorem den_ne_zero (a : K) : (IsFractionRing.den R a : R) ≠ 0 :=
  nonZeroDivisors.ne_zero (IsFractionRing.den R a).2

end Pow

section DVR

variable {R : Type} [CommRing R] [IsDomain R] (π : R) [(Ideal.span {π}).IsPrime]
  (D : Type) [CommRing D] [Algebra R D] [IsLocalization.AtPrime D (Ideal.span {π})]

include π in
/-- **The local ring at a prime element of a noetherian domain is a DVR** (here: a Dedekind domain). -/
theorem isDedekindDomain_atPrime [IsNoetherianRing R] : IsDedekindDomain D := by
  have : IsDomain D := IsLocalization.isDomain_of_atPrime D (Ideal.span {π})
  have : IsLocalRing D := IsLocalization.AtPrime.isLocalRing D (Ideal.span {π})
  have : IsNoetherianRing D :=
    IsLocalization.isNoetherianRing (Ideal.span {π}).primeCompl D inferInstance
  have hmax : (maximalIdeal D).IsPrincipal := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {π}) D, Ideal.map_span,
      Set.image_singleton]
    exact ⟨⟨_, rfl⟩⟩
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := D)).out 4 2).1 hmax

variable [IsLocalRing D] [IsDedekindDomain D]

include π in
omit [IsLocalRing D] in
theorem algebraMap_atPrime_injective : Function.Injective (algebraMap R D) :=
  IsLocalization.injective D (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {π}))

theorem maximalIdeal_atPrime_eq : maximalIdeal D = Ideal.span {algebraMap R D π} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {π}) D, Ideal.map_span,
    Set.image_singleton]

/-- The closed point of `Spec R_(π)` as a height-one prime. -/
def place (hπ : π ≠ 0) : HeightOneSpectrum D where
  asIdeal := maximalIdeal D
  isPrime := (maximalIdeal.isMaximal D).isPrime
  ne_bot := by
    rw [maximalIdeal_atPrime_eq π D, Ne, Ideal.span_singleton_eq_bot]
    exact fun h => hπ (algebraMap_atPrime_injective π D (h.trans (map_zero _).symm))

end DVR

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_Slope1a =====
section

/-!
# S4-Swan (K2), part 28: slope-1 local structure (abstract part)

* `mem_of_map_eq_one`: a homomorphism `Φ : G → Fq` mapping `U` onto `Fq` and killing `W ≤ U` with `|U/W| ≤ q`
  has kernel on `U` exactly `W`; then every character of `U` trivial on `W` is `ψ' ∘ Φ` (`exists_addChar_eq`).
* `exists_eigen`: a representation on which `W` acts trivially has, for a primitive `ψ`, a common eigenvector of
  `U` with eigencharacter `ψ(a Φ(·))`, so `fixd (ρ ⊗ ψ(b Φ)) U ≠ ⊥` for some `b` (`exists_fixd_twist_ne_bot`).
* `RamFn.swan_lt_of_fixd`: all breaks `≤ 1` and `V^{G^1} ≠ 0` give `Sw(ρ) < dim V`.
* `LocData.card_lower_quot_le`: `|G_m / G_{m+1}| ≤ |T|` for a residue map `L → T`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Swan

noncomputable section

open Module

section Group

section Sect

end Sect

end Group

namespace RamFn

end RamFn

namespace LocData

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : LocData G L)

theorem natCast_le_toENat {n : ℕ} {w : WithTop ℤ} (h : (n : WithTop ℤ) ≤ w) : (n : ℕ∞) ≤ toENat w := by
  have := toENat_mono h
  rwa [← WithTop.coe_natCast, toENat_coe, Int.toNat_natCast] at this

end LocData

end

end Swan
end RamanujanPetersson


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

end GenLoc

section Spec

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (L : FiniteGaloisIntermediateField K Ω)

theorem mem_W_iff (σ : (QL Q L).inertia (L ≃ₐ[K] L)) :
    (σ : L ≃ₐ[K] L) ∈ W k h0 hk L ↔ σ ∈ (locData k h0 hk L).ramFn.lower 1 :=
  Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)

end Spec

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_PEl =====
section

/-!
# S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`

* `mem_lower_one_of_pow_eq_one` (generic `Swan.LocData G L` with `CharP L p`): if `σ ^ (p ^ a) = 1` then
  `σ ∈ G_1`. Proof: `σ ϖ = u ϖ` with `v u ≥ 0`; `σ` acts trivially on integral elements mod `𝔭` (`res`), so
  `v(σ^n ϖ - u^n ϖ) ≥ 2`; at `n = p^a` this gives `v((1 - u)^(p^a)) ≥ 1`, so `v(1 - u) ≥ 1` and
  `v(σ ϖ - ϖ) ≥ 2`.
* `mem_W_of_pow`: `σ ∈ inertia Q_L`, `σ ^ (p ^ a) = 1` ⇒ `σ ∈ W L Q`;
  `exists_pow_eq_one_of_mem_W`: every `τ ∈ W L Q` has `τ ^ (p ^ b) = 1` (`|W L Q|` is a power of `p`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section GenPEl

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : Swan.LocData G L)

/-- `G` acts trivially on integral elements modulo `𝔭`. -/
theorem one_le_v_smul_sub (σ : G) {x : L} (hx : 0 ≤ D.v x) : 1 ≤ D.v (σ • x - x) := by
  obtain ⟨a, ha, hxa⟩ := D.res x hx
  have e : σ • x - x = σ • (x - a) - (x - a) := by rw [smul_sub, ha σ]; ring
  rw [e]
  refine le_trans (le_min ?_ hxa) (D.v.map_sub _ _)
  rw [D.v_smul]
  exact hxa

/-- `u = σ ϖ / ϖ` is integral. -/
theorem v_unit_nonneg (σ : G) : 0 ≤ D.v (σ • D.ϖ * D.ϖ⁻¹) := by
  have h := D.nonneg_shift (x := σ • D.ϖ) (n := 1) (by rw [D.v_smul, D.v_ϖ, Nat.cast_one])
  rwa [pow_one] at h

end GenPEl

section Spec

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (L : FiniteGaloisIntermediateField K Ω) {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **`|W L Q|` is a power of `p`.** -/
theorem card_W_eq_pow : ∃ b : ℕ, Nat.card (W k h0 hk L) = p ^ b := by
  have hpos : Nat.card (W k h0 hk L) ≠ 0 := Nat.card_pos.ne'
  exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hpos fun {d} hd hdvd => by
    by_contra hne
    exact not_dvd_card_W k h0 hk L (p := p) hd hne hdvd⟩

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

theorem rst_surjective [Normal K Ω] (L : FiniteGaloisIntermediateField K Ω) :
    Function.Surjective (rst L) :=
  AlgEquiv.restrictNormalHom_surjective Ω

/-- The inclusion `S_L1 → S_L2` for `L1 ≤ L2`. -/
def inclS {L1 L2 : FiniteGaloisIntermediateField K Ω} (h : L1 ≤ L2) :
    integralClosure A L1 →ₐ[A] integralClosure A L2 :=
  ((IntermediateField.inclusion h).restrictScalars A).mapIntegralClosure

theorem iota_inclS {L1 L2 : FiniteGaloisIntermediateField K Ω} (h : L1 ≤ L2) (s : integralClosure A L1) :
    iota L2 (inclS h s) = iota L1 s := rfl

theorem rst_eq_of_le {L1 L2 : FiniteGaloisIntermediateField K Ω} (h : L1 ≤ L2) {σ σ' : Ω ≃ₐ[K] Ω}
    (he : rst L2 σ = rst L2 σ') : rst L1 σ = rst L1 σ' := by
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  rw [rst_coe, rst_coe]
  have := congrArg (fun g : L2 ≃ₐ[K] L2 => ((g ⟨(y : Ω), h y.2⟩ : L2) : Ω)) he
  simp only [rst_coe] at this
  exact this

variable (Q : Ideal (integralClosure A Ω))

/-- **Inertia at level `L`, read in `Ω`.** -/
theorem rst_mem_inertia_iff (L : FiniteGaloisIntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω) :
    rst L σ ∈ (QL Q L).inertia (L ≃ₐ[K] L) ↔ ∀ s : integralClosure A L, σ • iota L s - iota L s ∈ Q := by
  have e : ∀ s : integralClosure A L, (rst L σ • s - s ∈ QL Q L) ↔ σ • iota L s - iota L s ∈ Q :=
    fun s => by rw [mem_QL, map_sub, iota_rst_smul]
  exact ⟨fun hσ s => (e s).1 (hσ s), fun hσ s => (e s).2 (hσ s)⟩

end Rst

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Tow =====
section

/-!
# S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)

Here `Ω / K` is Galois (later `Ω = SeparableClosure K`).

* `fixH h12 ⊆ Gal(L2/K)`: the elements fixing `L1`; `mem_L1_of_fixH`: its fixed points in `L2` lie in `L1`
  (infinite Galois theory of `Ω / K`, `InfiniteGalois.fixedField_fixingSubgroup`);
* `exists_fixH_stab`: `fixH` acts transitively on the primes of `S_L2` over `Q_L1`
  (`Algebra.IsInvariant.exists_smul_of_under_eq` over the fixed subalgebra), in elementwise form;
* `exists_rst_inertia`: every `τ` in the inertia group of `Q_L1` is `rst L1 σ` with `rst L2 σ` in the inertia
  group of `Q_L2` (decomposition group = inertia group, `mem_inertia_of_forall`);
* **`exists_rst_W`**: every `τ ∈ W L1` is `rst L1 σ` with `rst L2 σ ∈ W L2` (the `p`-part of a lift, `PEl`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

/-- Transitivity on primes, phrased with fixed elements (finite `G`; Mathlib's
`Algebra.IsInvariant.exists_smul_of_under_eq` over the fixed subring). -/
theorem exists_smul_of_fixed {G B : Type*} [Group G] [Finite G] [CommRing B] [MulSemiringAction G B]
    (P P' : Ideal B) [P.IsPrime] [P'.IsPrime]
    (h : ∀ b : B, (∀ g : G, g • b = b) → (b ∈ P ↔ b ∈ P')) : ∃ g : G, P' = g • P := by
  have : Algebra.IsInvariant (FixedPoints.subring B G) B G := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq (FixedPoints.subring B G) B G P P' (by
    ext r
    exact h r r.2)

section Tow

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  {L1 L2 : FiniteGaloisIntermediateField K Ω} (h12 : L1 ≤ L2)

/-- `Gal(L2/L1)` inside `Gal(L2/K)`. -/
def fixH : Subgroup (L2 ≃ₐ[K] L2) where
  carrier := {g | ∀ y : L2, (y : Ω) ∈ L1.toIntermediateField → g y = y}
  mul_mem' {a b} ha hb y hy := by
    show a (b y) = y
    rw [hb y hy, ha y hy]
  one_mem' _ _ := rfl
  inv_mem' {a} ha y hy := by
    calc a⁻¹ y = a⁻¹ (a y) := by rw [ha y hy]
      _ = y := a.symm_apply_apply y

theorem mem_fixH {g : L2 ≃ₐ[K] L2} :
    g ∈ fixH (L1 := L1) (L2 := L2) ↔ ∀ y : L2, (y : Ω) ∈ L1.toIntermediateField → g y = y := Iff.rfl

include h12 in
/-- Fixed points of `fixH` in `L2` lie in `L1`. -/
theorem mem_L1_of_fixH {x : L2} (hx : ∀ g ∈ fixH (L1 := L1) (L2 := L2), g x = x) :
    (x : Ω) ∈ L1.toIntermediateField := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L1.toIntermediateField, IntermediateField.mem_fixedField_iff]
  intro f hf
  have hfH : rst L2 f ∈ fixH (L1 := L1) (L2 := L2) := fun y hy =>
    Subtype.ext (by rw [rst_coe]; exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf _ hy)
  calc f (x : Ω) = ((rst L2 f x : L2) : Ω) := (rst_coe L2 f x).symm
    _ = x := by rw [hx _ hfH]

include h12 in
/-- Elements of `Gal(Ω/K)` whose restriction to `L2` lies in `fixH` restrict to `1` on `L1`. -/
theorem rst_eq_one_of_fixH {σ : Ω ≃ₐ[K] Ω} (hσ : rst L2 σ ∈ fixH (L1 := L1) (L2 := L2)) :
    rst L1 σ = 1 := by
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  rw [rst_coe]
  have := congrArg Subtype.val (hσ ⟨(y : Ω), h12 y.2⟩ y.2)
  rw [rst_coe] at this
  exact this

end Tow

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Onto =====
section

/-!
# S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)

* `exists_pw0_rst`: every `τ ∈ W L` is `rst L σ` for some `σ ∈ Pw0` (finite-intersection property in the
  compact group `Gal(Ω/K)`; the closed sets `{σ | rst L' σ ∈ W L' ∧ rst L σ = τ}` are nonempty by
  `exists_rst_W` and decrease along `⊔` by `rst_mem_W_of_le`);
* `proUnit_pw0`: for `N` open normal, `N = ker (rst L)` for a finite Galois `L` (infinite Galois theory), so
  `(Pw0 : Pw0 ∩ N) = |rst L (Pw0)|` divides `|W L|`, which is prime to `l`; with `l ^ m = 0` in `Λ` it is a unit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Onto

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]

/-- Preimages under `rst L` are closed (`Gal(L/K)` is finite discrete, `rst L` is continuous). -/
theorem isClosed_rst_preimage (L : FiniteGaloisIntermediateField K Ω) (S : Set (L ≃ₐ[K] L)) :
    IsClosed ((rst L) ⁻¹' S) :=
  (isClosed_discrete S).preimage (InfiniteGalois.restrictNormalHom_continuous (L : IntermediateField K Ω))

end Onto

end RamanujanPetersson.AbsWild

end

end


