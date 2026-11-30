-- Prove2me | Definitions.hex_09.hex_ec.Def_RPLib_FX_EtPBCC3_009
-- name    : RPLib_FX_EtPBCC3_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T07:48:10.969129+00:00
-- url     : https://prove2.me/theorems/09ec27d9-0f84-5733-bc83-45f4675af414
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 009
-- statement:
--   File 009 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_CutSet`: S4-EtSheaves, part 21: `F_S` for a subset `S`
--   * `S4.Def_RP_EtSheaves_Closed`: S4-EtSheaves, part 14: `i_*` vanishes off `Z`
--   * `S4.Def_RP_EtSheaves_ClosedFF`: S4-EtSheaves, part 15: the cut sequence `0 → j_! j^* F → F → i_* i^* F → 0`
--   * `S4.Def_RP_EtSheaves_Cut`: S4-EtSheaves, part 19: `i_*` for closed immersions and the cut sequence
--   * `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
--   * `S4.Def_RP_EtCompact_CutFun`: S4-EtCompact, part 6: `F ↦ F_{W ∩ Vᶜ}` is exact; long exact sequence in the sheaf variable
--   * `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
--   * `S4.Def_RP_EtCompact_A1`: S4-EtCompact, part 12: the affine line inside `P^1` (O6, explicit compactifications)
--   * `S4.Def_RP_EtCompact_P1Pts`: S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtLin_Fun`: S4-EtLin, Fun: the named functors on étale sheaves are `Λ`-linear
--   * `S4.Def_RP_EtPBC_C1_IsoG`: S4-EtPBC-C1, part 4: the generic base change morphism is an isomorphism when `β` is one and `Lc`
--   * `S4.Def_RP_EtPBC_C2_HPullG`: S4-EtPBC-C2, part 5a: pull-back on `Ext` along an exact functor (generic)
--   * `S4.Def_RP_EtPBC_C2_FibBC`: S4-EtPBC-C2, part 6: fibre transport for base-changed compactifications (FIB-TR)
--   * `S4.Def_RP_EtPBC_C3_Tw`: S4-EtPBC-C3, part 1: the Tate twists `Λ(n)` (row TW; the single definition of the project)
--   * `S4.Def_RP_EtPBC_C2_HcTr`: S4-EtPBC-C2, part 5c: `H^n_c` along an isomorphism of compactification data (FIB-TR transport)
--   * `S4.Def_RP_EtPBC_C3_BcA`: S4-EtPBC-C3, part 6: proper base change for `Cpt.baseChange` (tower compactifications)
--   * `S4.Def_RP_EtPBC_C3_LinC`: S4-EtPBC-C3, part 3b: `H^2(P^1, Λ) ≃ₗ[Λ] Ext^1(j_!Λ_{U ∩ V}, Λ)` (Nonempty)
--   * `S4.Def_RP_EtPBC_C3_Tr`: S4-EtPBC-C3, part 5: `H^*_c(A^1_K, Λ(n))`, `Λ`-linearly in degree 2
--   * `S4.Def_RP_EtPBC_C3_Spk`: S4-EtPBC-C3, part 4a: fibres at a point with `s.pt` an isomorphism; sheaves on `Spec Ω` from stalks
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_e4.hex_20.Def_RPLib_FX_EtP1_39
import Definitions.hex_60.hex_5c.Def_RPLib_FX_EtPBCC3_005

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 009

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_CutSet`: S4-EtSheaves, part 21: `F_S` for a subset `S`
* `S4.Def_RP_EtSheaves_Closed`: S4-EtSheaves, part 14: `i_*` vanishes off `Z`
* `S4.Def_RP_EtSheaves_ClosedFF`: S4-EtSheaves, part 15: the cut sequence `0 → j_! j^* F → F → i_* i^* F → 0`
* `S4.Def_RP_EtSheaves_Cut`: S4-EtSheaves, part 19: `i_*` for closed immersions and the cut sequence
* `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
* `S4.Def_RP_EtCompact_CutFun`: S4-EtCompact, part 6: `F ↦ F_{W ∩ Vᶜ}` is exact; long exact sequence in the sheaf variable
* `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
* `S4.Def_RP_EtCompact_A1`: S4-EtCompact, part 12: the affine line inside `P^1` (O6, explicit compactifications)
* `S4.Def_RP_EtCompact_P1Pts`: S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)
* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtLin_Fun`: S4-EtLin, Fun: the named functors on étale sheaves are `Λ`-linear
* `S4.Def_RP_EtPBC_C1_IsoG`: S4-EtPBC-C1, part 4: the generic base change morphism is an isomorphism when `β` is one and `Lc`
* `S4.Def_RP_EtPBC_C2_HPullG`: S4-EtPBC-C2, part 5a: pull-back on `Ext` along an exact functor (generic)
* `S4.Def_RP_EtPBC_C2_FibBC`: S4-EtPBC-C2, part 6: fibre transport for base-changed compactifications (FIB-TR)
* `S4.Def_RP_EtPBC_C3_Tw`: S4-EtPBC-C3, part 1: the Tate twists `Λ(n)` (row TW; the single definition of the project)
* `S4.Def_RP_EtPBC_C2_HcTr`: S4-EtPBC-C2, part 5c: `H^n_c` along an isomorphism of compactification data (FIB-TR transport)
* `S4.Def_RP_EtPBC_C3_BcA`: S4-EtPBC-C3, part 6: proper base change for `Cpt.baseChange` (tower compactifications)
* `S4.Def_RP_EtPBC_C3_LinC`: S4-EtPBC-C3, part 3b: `H^2(P^1, Λ) ≃ₗ[Λ] Ext^1(j_!Λ_{U ∩ V}, Λ)` (Nonempty)
* `S4.Def_RP_EtPBC_C3_Tr`: S4-EtPBC-C3, part 5: `H^*_c(A^1_K, Λ(n))`, `Λ`-linearly in degree 2
* `S4.Def_RP_EtPBC_C3_Spk`: S4-EtPBC-C3, part 4a: fibres at a point with `s.pt` an isomorphism; sheaves on `Spec Ω` from stalks
-/

set_option autoImplicit false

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

/-- **Stalks of `F_S` off `S` vanish** (any `S`). -/
theorem isZero_stalk_cut (S : Set X) (F : EtSh Λ X) (s : GeomPt X) (hs : s.center ∉ S) :
    IsZero ((s.stalkF Λ).obj (cut Λ S F)) := by
  by_cases h : s.center ∈ cutOpen S
  · have hc : s.center ∈ cutCompl S := fun hcl => hs (mem_of_mem_cutOpen h hcl)
    exact (isZero_stalk_quotCut (cutCompl S) F s hc).of_iso
      (@asIso _ _ _ _ ((s.stalkF Λ).map (openCutι Λ (cutOpen S) (quotCut Λ (cutCompl S) F)))
        (isIso_stalk_openCutι (cutOpen S) (quotCut Λ (cutCompl S) F) s h))
  · exact isZero_stalk_openCut (cutOpen S) _ s h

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

end Family

section Pts

end Pts

section CoverDense

variable (Λ : Type u) [CommRing Λ] {Z X : Scheme.{u}} (i : Z ⟶ X)
  [(etPull i).IsCoverDense Z.smallEtaleTopology] [(etPull i).IsLocallyFull Z.smallEtaleTopology]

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

-- ===== S4.Def_RP_EtSheaves_Cut =====
section

/-!
# S4-EtSheaves, part 19: `i_*` for closed immersions and the cut sequence

For a closed immersion `i : Z ⟶ X`, base change `etPull i` is locally full (part 16) and cover
dense (part 18). Hence `i_*` is fully faithful, `i^* i_* ≅ 𝟭`, the stalks of `F ⟶ i_* i^* F` at
the points of `Z` are isomorphisms, and `0 → j_! j^* F → F → i_* i^* F → 0` is exact for the
open complement `j` of `i`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ] {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- **The cut sequence** `0 → j_! j^* F → F → i_* i^* F → 0` for a closed immersion `i` with
open complement `j`. -/
theorem cut_exact (F : EtSh Λ X) :
    (cutComplex Λ i (complOpens i).ι (disjoint_complOpens i) F).ShortExact :=
  cut_shortExact Λ i F

end RamanujanPetersson.EtSheaves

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

section Pres

end Pres

section HcSet

variable (F : EtSh Λ X)

/-- `H^n_c(S, F) ≃ H^n(X, cutWV W V F)` for any presentation `S = W ∩ Vᶜ`. -/
def hcSetEquiv {S : Set X} {W V : X.Opens} (h : wvSet W V = S) (n : ℕ) :
    HcSet Λ S F n ≃+ HcWV Λ W V F n :=
  Hiso Λ (cutIsoCutWV F h) n

end HcSet

section SetExc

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

variable (V : X.Opens)

variable (Λ) in
/-- The functor `F ↦ F / j_{V!} F|_V`. -/
def quotFunctor : EtSh Λ X ⥤ EtSh Λ X where
  obj F := quotCut Λ V F
  map φ := quotMap V φ
  map_id F := coequalizer.hom_ext (by
    rw [quotCutπ_comp_quotMap]; exact (Category.id_comp _).trans (Category.comp_id _).symm)
  map_comp φ ψ := coequalizer.hom_ext (by
    show quotCutπ Λ V _ ≫ quotMap V (φ ≫ ψ) = quotCutπ Λ V _ ≫ quotMap V φ ≫ quotMap V ψ
    rw [quotCutπ_comp_quotMap, quotCutπ_comp_quotMap_assoc, quotCutπ_comp_quotMap,
      Category.assoc])

theorem quotFunctor_map {F G : EtSh Λ X} (φ : F ⟶ G) : (quotFunctor Λ V).map φ = quotMap V φ :=
  rfl

instance quotFunctor_additive : (quotFunctor Λ V).Additive where
  map_add {F G φ ψ} := coequalizer.hom_ext (by
    show quotCutπ Λ V F ≫ quotMap V (φ + ψ) = quotCutπ Λ V F ≫ (quotMap V φ + quotMap V ψ)
    rw [quotCutπ_comp_quotMap, Preadditive.comp_add, quotCutπ_comp_quotMap,
      quotCutπ_comp_quotMap, Preadditive.add_comp])

end Quot

variable (Λ) in
/-- The exact functor `F ↦ cutWV W V F` (`F` cut to `W ∩ Vᶜ`). -/
abbrev cutWVFunctor (W V : X.Opens) : EtSh Λ X ⥤ EtSh Λ X :=
  quotFunctor Λ V ⋙ res W.ι Λ ⋙ lsh W.ι Λ

theorem cutWVFunctor_obj (W V : X.Opens) (F : EtSh Λ X) :
    (cutWVFunctor Λ W V).obj F = cutWV Λ W V F :=
  rfl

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

instance P1.isClosedImmersion_infPt :
    IsClosedImmersion ((P1 K).fromSpecResidueField (P1.infPt K)) :=
  isClosed_singleton_iff_isClosedImmersion.mp (P1.isClosed_infPt K)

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

/-- `H^n_c(univ, F) ≃+ H^n(X, F)`. -/
def hcUnivEquiv (F : EtSh Λ X) (n : ℕ) : HcSet Λ Set.univ F n ≃+ H Λ F n :=
  Hiso Λ (cutUnivIso F) n

section Closed

variable {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- **`cut (range i) F ≅ i_* i^* F`** for a closed immersion `i`. -/
def cutRangeIso (F : EtSh Λ X) : cut Λ (Set.range i) F ≅ (push i Λ).obj ((pull i Λ).obj F) :=
  haveI := (cut_exact Λ i F).epi_g
  cutClosedIso i.isClosedEmbedding.isClosed_range F ≪≫ eqToIso (congrArg (fun V => quotCut Λ V F) (cutCompl_range i)) ≪≫
    IsColimit.coconePointUniqueUpToIso
      (cokernelIsCokernel (cutComplex Λ i (complOpens i).ι (disjoint_complOpens i) F).f)
      (cut_exact Λ i F).exact.gIsCokernel

end Closed

end General

section Point

end Point

section P1

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtLin_Fun =====
section

/-!
# S4-EtLin, Fun: the named functors on étale sheaves are `Λ`-linear

`Functor.Linear Λ` for `push`, `res` (pushforwards along continuous functors), `pull`, `lsh` (left adjoints),
the stalk functors `stalkF`, `quotFunctor`, `cutWVFunctor`, `cutFunctor`, `Cpt.ext` and `Cpt.Rshriek`
(`R^n` of a linear functor, `EtLin.rightDerived_linear`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe w v u v' u' v'' u''

section Site

end Site

variable {Λ : Type u} [CommRing Λ]

instance quotFunctor_linear {X : Scheme.{u}} (V : X.Opens) : (quotFunctor Λ V).Linear Λ := by
  rw [Functor.linear_iff]
  intro F r
  refine coequalizer.hom_ext ?_
  change quotCutπ Λ V F ≫ quotMap V (r • 𝟙 F) = quotCutπ Λ V F ≫ (r • 𝟙 (quotCut Λ V F))
  rw [quotCutπ_comp_quotMap, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

instance cutWVFunctor_linear {X : Scheme.{u}} (W V : X.Opens) : (cutWVFunctor Λ W V).Linear Λ :=
  inferInstance

variable (Λ) in
/-- The cut functor `F ↦ F_S` (`(cutFunctor Λ S).obj F = cut Λ S F` by `rfl`). -/
abbrev cutFunctor {X : Scheme.{u}} (S : Set X) : EtSh Λ X ⥤ EtSh Λ X :=
  cutWVFunctor Λ (cutOpen S) (cutCompl S)

theorem cutFunctor_obj {X : Scheme.{u}} (S : Set X) (F : EtSh Λ X) : (cutFunctor Λ S).obj F = cut Λ S F :=
  rfl

instance cutFunctor_linear {X : Scheme.{u}} (S : Set X) : (cutFunctor Λ S).Linear Λ := inferInstance

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtPBC_C1_IsoG =====
section

/-!
# S4-EtPBC-C1, part 4: the generic base change morphism is an isomorphism when `β` is one and `Lc`
preserves injectives

Then `Lc I` is an injective resolution of `Lc X` (`EtCompact.injResMap`), the lift `Lc I ⟶ Lc I` is homotopic to
the identity (`descRHomotopy`), and `bcMorRes` is a composite of isomorphisms. **`isIso_bcMorGen`**.
-/

set_option autoImplicit false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {C' : Type u₃} [Category.{v₃} C'] [Abelian C'] {D' : Type u₄} [Category.{v₄} D'] [Abelian D']
  (R : C ⥤ D) [R.Additive] (R' : C' ⥤ D') [R'.Additive]
  (Lc : C ⥤ C') [Lc.Additive] [Lc.PreservesHomology] [Lc.PreservesMonomorphisms]
  (Ld : D ⥤ D') [Ld.Additive] [Ld.PreservesHomology]
  (β : R ⋙ Ld ⟶ Lc ⋙ R')

set_option backward.isDefEq.respectTransparency false in
/-- The lift `Lc I ⟶ Lc I` (into the injective resolution `injResMap Lc I`) is the identity on homology. -/
theorem homologyMap_liftLc_self [Lc.PreservesInjectiveObjects] {X : C} (I : InjectiveResolution X) (q : ℕ) :
    HomologicalComplex.homologyMap
      ((R'.mapHomologicalComplex _).map (liftLc Lc I (EtCompact.injResMap Lc I))) q = 𝟙 _ := by
  have h : ((ExRes.ofInj I).map Lc).a ≫ (liftLc Lc I (EtCompact.injResMap Lc I)).f 0 =
      ((ExRes.ofInj I).map Lc).a ≫
        HomologicalComplex.Hom.f (𝟙 ((Lc.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) 0 := by
    change Lc.map (I.ι.f 0) ≫ (liftLc Lc I (EtCompact.injResMap Lc I)).f 0 =
      Lc.map (I.ι.f 0) ≫
        HomologicalComplex.Hom.f (𝟙 ((Lc.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) 0
    exact (liftLc_f_zero Lc I _).trans ((injResMap_ι_f_zero Lc I).trans (Category.comp_id _).symm)
  rw [(R'.mapHomotopy (descRHomotopy (E := (ExRes.ofInj I).map Lc) _ _ h)).homologyMap_eq q]
  exact (congrArg (fun φ => HomologicalComplex.homologyMap φ q)
    (CategoryTheory.Functor.map_id (R'.mapHomologicalComplex (ComplexShape.up ℕ))
      ((Lc.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex))).trans
    (HomologicalComplex.homologyMap_id _ q)

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtPBC_C2_HPullG =====
section

/-! # S4-EtPBC-C2, part 5a: pull-back on `Ext` along an exact functor (generic)

For an exact functor `L : C ⥤ C'` of abelian categories and `u : A' ⟶ L A`:
* `extPullHom L u n : Ext^n(A, M) →+ Ext^n(A', L M)`, `x ↦ u^* L(x)` (from `Functor.mapExtAddHom`, `Ext.precomp`);
  `extPullHom_apply`, `extPullHom_bijective` (for `u` an isomorphism and `L` bijective on `Ext`),
  `extPullHom_natural` (in `M`);
* `extPullEquiv L u n hL : Ext^n(A, M) ≃+ Ext^n(A', L M)`, `extPullEquiv_apply`, `extPullEquiv_natural`;
* `hExtOf T h`: the `HasExt` instance of a type `T = Ext X Y n`.
All `HasExt` instances are implicit binders, so a concrete instantiation carries exactly the instance terms of
its concrete statement (kernel cost: `scratch/kb/kernel_tax_raw_hasext.md`).
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

universe u

section Gen
variable {C C' : Type*} [Category C] [Category C'] [Abelian C] [Abelian C']
  (L : C ⥤ C') [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

theorem extPullHom_apply {hC : HasExt.{u} C} {hC' : HasExt.{u} C'} {A M : C} {A' : C'} (u : A' ⟶ L.obj A)
    (n : ℕ) (x : Ext.{u} A M n) :
    extPullHom (hC := hC) (hC' := hC') L u n x = (Ext.mk₀ u).comp (x.mapExactFunctor L) (zero_add n) :=
  rfl

/-- Bijectivity of `extPullHom` from bijectivity of `L` on `Ext`; the hypothesis may carry other `HasExt`
instances `hC₂ hC₂'` (proof irrelevance absorbs the change here, generically, at no concrete kernel cost). -/
theorem extPullHom_bijective {hC : HasExt.{u} C} {hC' : HasExt.{u} C'} {hC₂ : HasExt.{u} C}
    {hC₂' : HasExt.{u} C'} {hC₃ : HasExt.{u} C} {A M : C} {A' : C'} (u : A' ⟶ L.obj A) [IsIso u] (n : ℕ)
    (hL : Function.Bijective (fun x : @Ext.{u} C _ _ hC₃ A M n =>
      @Ext.mapExactFunctor C _ _ C' _ _ L _ _ _ hC₂ hC₂' A M n x)) :
    Function.Bijective (extPullHom (hC := hC) (hC' := hC') L u n (M := M)) := by
  have h1 : Function.Bijective (fun y : Ext.{u} (L.obj A) (L.obj M) n => (Ext.mk₀ u).comp y (zero_add n)) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun z => (Ext.mk₀ (inv u)).comp z (zero_add n), ?_, ?_⟩
    · intro y
      change (Ext.mk₀ (inv u)).comp ((Ext.mk₀ u).comp y (zero_add n)) (zero_add n) = y
      rw [Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, Ext.mk₀_id_comp]
    · intro z
      change (Ext.mk₀ u).comp ((Ext.mk₀ (inv u)).comp z (zero_add n)) (zero_add n) = z
      rw [Ext.mk₀_comp_mk₀_assoc, IsIso.hom_inv_id, Ext.mk₀_id_comp]
  have h2 : ⇑(extPullHom (hC := hC) (hC' := hC') L u n (M := M)) =
      (fun y : Ext.{u} (L.obj A) (L.obj M) n => (Ext.mk₀ u).comp y (zero_add n)) ∘
        (fun x : Ext.{u} A M n => x.mapExactFunctor L) :=
    funext fun x => extPullHom_apply L u n x
  rw [h2]
  exact h1.comp hL

end Gen

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtPBC_C2_FibBC =====
section

/-! # S4-EtPBC-C2, part 6: fibre transport for base-changed compactifications (FIB-TR)

For `c₀ : Cpt f₀` over `B`, `gS : S ⟶ B` and a geometric point `s` of `S` with `s.pt ≫ gS` an isomorphism (a
`K`-rational point when `B = Spec K`), the fibre `fibCpt (c₀.baseChange gS) s` is isomorphic, as compactification
data, to `c₀` (`fibBCIso`, by pullback pasting); hence `H^n_c` of the fibre is `H^n_c` for `c₀`
(`hcTr (fibBCIso c₀ gS s)`, file C2_HcTr). Cases:
`A1.cptOver K gS` (fibres `A1.cpt K`, `fibA1Iso`) and `An.projCpt K n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1

universe u

section Gen

end Gen

section FibBC
variable {X₀ B S : Scheme.{u}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (gS : S ⟶ B) (s : GeomPt S)

theorem isPb_Zc : IsPullback (pullback.fst (c₀.i ≫ c₀.fbar) gS) (c₀.baseChange gS).i c₀.i
    (pullback.fst c₀.fbar gS) := by
  have e : (c₀.baseChange gS).i ≫ pullback.snd c₀.fbar gS = pullback.snd (c₀.i ≫ c₀.fbar) gS := by
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have p : pullback.fst (c₀.i ≫ c₀.fbar) gS ≫ c₀.i = (c₀.baseChange gS).i ≫ pullback.fst c₀.fbar gS := by
    exact (pullback.lift_fst _ _ _).symm
  exact IsPullback.of_bot (isPullback_congr_snd e.symm (IsPullback.of_hasPullback (c₀.i ≫ c₀.fbar) gS)) p
    (IsPullback.of_hasPullback c₀.fbar gS)

theorem isPb_Z : IsPullback (cptιZ (c₀.baseChange gS) s ≫ pullback.fst (c₀.i ≫ c₀.fbar) gS)
    (fibCpt (c₀.baseChange gS) s).i c₀.i (fibι (c₀.baseChange gS).fbar s ≫ pullback.fst c₀.fbar gS) :=
  (IsPullback.of_hasPullback (c₀.baseChange gS).i (fibι (c₀.baseChange gS).fbar s)).paste_horiz
    (isPb_Zc c₀ gS)

theorem isPb_Xc : IsPullback (pullback.fst f₀ gS) (c₀.baseChange gS).j c₀.j
    (pullback.fst (c₀.i ≫ c₀.fbar) gS) := by
  have e : (c₀.baseChange gS).j ≫ pullback.snd (c₀.i ≫ c₀.fbar) gS = pullback.snd f₀ gS := by
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have p : pullback.fst f₀ gS ≫ c₀.j = (c₀.baseChange gS).j ≫ pullback.fst (c₀.i ≫ c₀.fbar) gS := by
    exact (pullback.lift_fst _ _ _).symm
  exact IsPullback.of_bot (isPullback_congr_f c₀.comm' (isPullback_congr_snd e.symm
    (IsPullback.of_hasPullback f₀ gS))) p (IsPullback.of_hasPullback (c₀.i ≫ c₀.fbar) gS)

theorem isPb_X : IsPullback (cptιX (c₀.baseChange gS) s ≫ pullback.fst f₀ gS)
    (fibCpt (c₀.baseChange gS) s).j c₀.j (cptιZ (c₀.baseChange gS) s ≫ pullback.fst (c₀.i ≫ c₀.fbar) gS) :=
  (IsPullback.of_hasPullback (c₀.baseChange gS).j (cptιZ (c₀.baseChange gS) s)).paste_horiz
    (isPb_Xc c₀ gS)

variable [IsIso (s.pt ≫ gS)]

instance isIso_fibBC_P : IsIso (fibι (c₀.baseChange gS).fbar s ≫ pullback.fst c₀.fbar gS) :=
  (isPb_P c₀ gS s).isIso_fst_of_isIso

instance isIso_fibBC_Z : IsIso (cptιZ (c₀.baseChange gS) s ≫ pullback.fst (c₀.i ≫ c₀.fbar) gS) :=
  (isPb_Z c₀ gS s).isIso_fst_of_isIso

end FibBC

section A1

end A1

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtPBC_C3_Tw =====
section

/-!
# S4-EtPBC-C3, part 1: the Tate twists `Λ(n)` (row TW; the single definition of the project)

`K` a field, `N = l^m` with `N Λ = 0`. `T := μ_N(K) ⊗_ℤ Λ` (written `Λ ⊗[ℤ] μ_N(K)` so that `Λ` acts on the
left factor); `Λ(n)` is the constant sheaf with value `T^{⊗n}` (`n ≥ 0`) or `(T^{⊗(-n)})^∨` (`n < 0`).

* `twTEquiv hζ : T ≃ₗ[Λ] Λ` for a primitive `N`-th root of unity `ζ` (`λ ⊗ ζ^k ↦ kλ`); `T` is free of rank one;
* `twM n` (the value of `Λ(n)`), `twMTriv hζ n : twM n ≅ Λ`;
* **`tw K Λ N X n`** (`Λ(n)` on `X`), `twPull f n : f^* Λ(n) ≅ Λ(n)`, `twTriv hζ X n : Λ(n) ≅ Λ`,
  **`twTens X a b : Λ(a) ⊗ Λ(b) ≅ Λ(a + b)`** (through the trivialisations at a chosen root `zeta0`; this is the
  canonical isomorphism, since `twMTriv` at `ζ^u` is `u^(-n)` times `twMTriv` at `ζ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory MonoidalCategory TensorProduct AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves

universe u

section Mod

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ] (N : ℕ)

variable {K Λ N} [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hΛ : ((N : ℕ) : Λ) = 0)

/-- The discrete logarithm `μ_N(K) ≃+ ℤ/N` at `ζ`. -/
def dlog : MuA K N ≃+ ZMod N :=
  (MulEquiv.subgroupCongr (isPrimitiveRoot_zetaU hζ).zpowers_eq.symm).toAdditive.trans
    (isPrimitiveRoot_zetaU hζ).zmodEquivZPowers.symm

/-- `ζ` in `μ_N(K)`. -/
def zetaA : MuA K N := (dlog hζ).symm 1

/-- `ℤ/N → Λ` (`N Λ = 0`). -/
def castZ : ZMod N →+ Λ :=
  ZMod.lift N ⟨Int.castAddHom Λ, by simpa using hΛ⟩

theorem castZ_intCast (k : ℤ) : castZ hΛ (k : ZMod N) = (k : Λ) := by
  rw [castZ, ZMod.lift_coe]
  rfl

/-- The character `μ_N(K) → Λ`, `ζ^k ↦ k`. -/
def chi : MuA K N →+ Λ := (castZ hΛ).comp (dlog hζ).toAddMonoidHom

theorem chi_zetaA : chi hζ hΛ (zetaA hζ) = 1 := by
  rw [chi, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, zetaA, AddEquiv.apply_symm_apply,
    ← Int.cast_one, castZ_intCast, Int.cast_one]

/-- `λ ⊗ a ↦ λ χ(a)`, additively. -/
def fwdZ : TwT K Λ N →+ Λ :=
  (TensorProduct.lift ((LinearMap.mul ℤ Λ).compl₂ (chi hζ hΛ).toIntLinearMap)).toAddMonoidHom

/-- `Λ → T`, `λ ↦ λ ⊗ ζ`. -/
def bwd : Λ →ₗ[Λ] TwT K Λ N where
  toFun r := r ⊗ₜ zetaA hζ
  map_add' r s := TensorProduct.add_tmul r s _
  map_smul' s r := by rw [RingHom.id_apply, TensorProduct.smul_tmul']

variable (K Λ N) in
/-- **The value of `Λ(n)`**: `T^{⊗n}` for `n ≥ 0`, `(T^{⊗(-n)})^∨` for `n < 0`. -/
def twM : ℤ → ModuleCat.{u} Λ
  | Int.ofNat k => ModuleCat.of Λ (TensorPower Λ k (TwT K Λ N))
  | Int.negSucc k => ModuleCat.of Λ (Module.Dual Λ (TensorPower Λ (k + 1) (TwT K Λ N)))

end Mod

section Root

end Root

section Sh

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ] (N : ℕ)

/-- **`Λ(n)` on `X`**: the constant sheaf with value `twM n` (the only twist of the project). -/
abbrev tw (X : Scheme.{u}) (n : ℤ) : EtSh Λ X := constSh Λ X (twM K Λ N n)

/-- **`f^* Λ(n) ≅ Λ(n)`** for every morphism `f`. -/
def twPull {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℤ) : (pull f Λ).obj (tw K Λ N Y n) ≅ tw K Λ N X n :=
  pullConst Λ f (twM K Λ N n)

end Sh

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtPBC_C2_HcTr =====
section

/-! # S4-EtPBC-C2, part 5c: `H^n_c` along an isomorphism of compactification data (FIB-TR transport)

For `d : CptIso c₂ c₁` (C1): `hcTr d Λ F n : H^n_c(X₁, F) ≃+ H^n_c(X₂, eX^* F)` (`c.Hc Λ Set.univ`), built as
pull-back along `eP` followed by `cutTrIso d Λ F : eP^*(c₁.ext (cut univ F)) ≅ c₂.ext (cut univ (eX^* F))`.
With S4-EtPBC-C2's `fibBCIso c₀ gS s` this is `H^n_c` of the fibre of `c₀.baseChange gS` at a rational point.
The `HasExt` arguments are `H`'s own instance term (`H._proof_8`), so that the statement and the term carry one
instance per scheme (kernel cost: `scratch/kb/kernel_tax_raw_hasext.md`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

section Tr
variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁) (Λ : Type u) [CommRing Λ]

/-- `eP^*(c₁.ext (cut univ F)) ≅ c₂.ext (cut univ (eX^* F))`. -/
def cutTrIso (F : EtSh Λ X₁) :
    (pull d.eP.hom Λ).obj ((c₁.ext Λ).obj (cut Λ Set.univ F)) ≅
      (c₂.ext Λ).obj (cut Λ Set.univ ((pull d.eX.hom Λ).obj F)) :=
  extTrApp d Λ (cut Λ Set.univ F) ≪≫
    (c₂.ext Λ).mapIso ((pull d.eX.hom Λ).mapIso (cutUnivIso F) ≪≫ (cutUnivIso _).symm)

end Tr

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtPBC_C3_BcA =====
section

/-!
# S4-EtPBC-C3, part 6: proper base change for `Cpt.baseChange` (tower compactifications)

* `isPb_bcX`, **`bcItIso c g : CptIso (c.baseChange g) (itCpt c g)`**: the two base changes of a compactification
  (`Def_RP_EtCompact_BC` and the iterated one of `Def_RP_EtPBC_C1_Mor`) agree;
* **`bcIsoBC`**: `g^* R^q f_! F ≅ R^q (f')_! (g'^* F)` for `c.baseChange g` (tower `c`; `bcMorIso` then `cptTr`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray

universe u

section BcIt

variable {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B)

/-- `X ×_B B'` is the pullback of `c.j` along `Z' ⟶ Z` (through `(isPb_Zc c g).isoPullback`). -/
theorem isPb_bcX : IsPullback (pullback.fst f g) ((c.baseChange g).j ≫ (isPb_Zc c g).isoPullback.hom) c.j
    (itgZ c g) :=
  (isPb_Xc c g).of_iso (Iso.refl _) (Iso.refl _) (isPb_Zc c g).isoPullback (Iso.refl _)
    (by simp) (by simp) (by simp)
    ((Category.comp_id _).trans (IsPullback.isoPullback_hom_fst (isPb_Zc c g)).symm)

/-- **`c.baseChange g` and the iterated base change `itCpt c g` are isomorphic compactification data.** -/
def bcItIso : CptIso (c.baseChange g) (itCpt c g) where
  eX := (isPb_bcX c g).isoPullback
  eB := Iso.refl B'
  eZ := (isPb_Zc c g).isoPullback
  eP := Iso.refl _
  hj := (IsPullback.isoPullback_hom_snd (isPb_bcX c g)).symm
  hi := (Category.comp_id _).trans (IsPullback.isoPullback_hom_snd (isPb_Zc c g)).symm
  hf := (Category.comp_id _).trans (Category.id_comp _).symm

theorem bcItIso_eX_comp : (bcItIso c g).eX.hom ≫ itgX c g = pullback.fst f g :=
  IsPullback.isoPullback_hom_fst (isPb_bcX c g)

end BcIt

section Bc

end Bc

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtPBC_C3_LinC =====
section

/-!
# S4-EtPBC-C3, part 3b: `H^2(P^1, Λ) ≃ₗ[Λ] Ext^1(j_!Λ_{U ∩ V}, Λ)` (Nonempty)

`P1.h2EquivGm` made `Λ`-linear, first half: the Mayer-Vietoris boundary is `Ext.precompOfLinear`.
One `Nonempty` theorem per file: the kernel check of these linear chains is the cost
(`scratch/kb/kernel_tax_linear_chain_c3.md`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin

universe u

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ]

/-- **`H^2(P^1, Λ) ≃ₗ[Λ] Ext^1(j_!Λ_{U ∩ V}, Λ)`** when `H^1(A^1, Λ) = H^2(A^1, Λ) = 0` (the Mayer-Vietoris
boundary `Ext.precompOfLinear`, bijective). -/
theorem P1.nonempty_h2EquivExtL (h1 : Subsingleton (H Λ (unitSh Λ (A1 K)) 1))
    (h2 : Subsingleton (H Λ (unitSh Λ (A1 K)) 2)) :
    Nonempty (H Λ (unitSh Λ (P1 K)) 2 ≃ₗ[Λ] Abelian.Ext.{u}
      (openCut Λ ((chartA1 K).opensRange ⊓ (chartA1' K).opensRange) (unitSh Λ (P1 K))) (unitSh Λ (P1 K)) 1) :=
  haveI := h1
  haveI := h2
  ⟨(LinearEquiv.ofBijective ((mvS_shortExact (F := unitSh Λ (P1 K)) (P1.cover K)).extClass.precompOfLinear Λ
    (unitSh Λ (P1 K)) (show 1 + 1 = 2 from rfl))
    (precomp_extClass_bijective (mvS_shortExact (F := unitSh Λ (P1 K)) (P1.cover K))
    (unitSh Λ (P1 K)) (show 1 + 1 = 2 from rfl)
    (subsingleton_ext_biprod (cutH (chartA1 K) 1).toEquiv.subsingleton
      (cutH (chartA1' K) 1).toEquiv.subsingleton)
    (subsingleton_ext_biprod (cutH (chartA1 K) 2).toEquiv.subsingleton
      (cutH (chartA1' K) 2).toEquiv.subsingleton))).symm⟩

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtPBC_C3_Tr =====
section

/-!
# S4-EtPBC-C3, part 5: `H^*_c(A^1_K, Λ(n))`, `Λ`-linearly in degree 2

Context: `K` algebraically closed, `l` prime invertible in `K`, `l^m Λ = 0` (`hΛ : ∀ x, l^m • x = 0`, the
`S4-EtPBC-C2` form). The twists are `tw K Λ (l^m) X n` (`Def_RP_EtPBC_C3_Tw`).

* `lpow_cast`, `lpow_succ_cast`, `lpow_ne_zero`: `(l^m : Λ) = 0`, `(l^(m+1) : Λ) = 0`, `(l^m : K) ≠ 0`;
* `zetaL K l hl m`: the chosen primitive `l^m`-th root of unity (`zeta0`); `twTrivL : Λ(n) ≅ Λ` at `zetaL`;
* `A1.hcTwL`: `H^q_c(A^1, Λ(n)) ≃ₗ[Λ] H^q_c(A^1, Λ)`;
* **`A1.nonempty_hc2EquivL`**: `H^2_c(A^1_k, Λ) ≃ₗ[Λ] Λ` (the `Λ`-linear Kummer chain `LinB`, `LinB2`, `LinC`,
  `LinC2`, `LinG`); the named trace `tr` built from it is in `Def_RP_EtPBC_C3_TrL`;
* `A1.hc_unit_eq_zero`, `A1.hc_tw_eq_zero`: `H^q_c(A^1_K, Λ) = H^q_c(A^1_K, Λ(n)) = 0` for `q ≠ 2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin
  RamanujanPetersson.EtCompact.CurveHn

universe u

section Num

variable (l : ℕ) [Fact l.Prime] (m : ℕ)

instance neZero_lpow : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩

theorem lpow_cast {Λ : Type u} [CommRing Λ] (hΛ : ∀ x : Λ, (l ^ m) • x = 0) : ((l ^ m : ℕ) : Λ) = 0 := by
  have h := hΛ 1
  rwa [nsmul_eq_mul, mul_one] at h

theorem lpow_succ_cast {Λ : Type u} [CommRing Λ] (hΛ : ∀ x : Λ, (l ^ m) • x = 0) :
    ((l ^ (m + 1) : ℕ) : Λ) = 0 := by
  rw [pow_succ, Nat.cast_mul, lpow_cast l m hΛ, zero_mul]

theorem lpow_ne_zero {K : Type u} [Field K] (hl : (l : K) ≠ 0) : ((l ^ m : ℕ) : K) ≠ 0 := by
  rw [Nat.cast_pow]
  exact pow_ne_zero _ hl

end Num

section Triv

variable (K : Type u) [Field K] [IsAlgClosed K] (Λ : Type u) [CommRing Λ] (l : ℕ) [Fact l.Prime]
  (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- The chosen primitive `l^m`-th root of unity of `K` (`zeta0`). -/
abbrev zetaL : K := zeta0 K (l ^ m) (lpow_ne_zero l m hl)

theorem isPrimitiveRoot_zetaL : IsPrimitiveRoot (zetaL K l hl m) (l ^ m) :=
  isPrimitiveRoot_zeta0 K (l ^ m) (lpow_ne_zero l m hl)

end Triv

section Hc2

end Hc2

section Van

end Van

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtPBC_C3_Spk =====
section

/-!
# S4-EtPBC-C3, part 4a: fibres at a point with `s.pt` an isomorphism; sheaves on `Spec Ω` from stalks

* `isoFib c s : CptIso (fibCpt c s) c` when `s.pt` is an isomorphism (`K`-rational points);
* `extPullEquiv_smul` (generic): `extPullEquiv` is linear;
* **`isoUnitOfStalk`**: a sheaf on `Spec Ω` (`Ω` separably closed) with stalk `≃ₗ Λ` is `≅ Λ` (`ffSpec`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLin

universe u

section Fib

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B) [IsIso s.pt]

instance isIso_fibι_of_pt : IsIso (fibι c.fbar s) :=
  (IsPullback.of_hasPullback c.fbar s.pt).isIso_fst_of_isIso

instance isIso_cptιZ_of_pt : IsIso (cptιZ c s) :=
  (IsPullback.of_hasPullback c.i (fibι c.fbar s)).isIso_fst_of_isIso

instance isIso_cptιX_of_pt : IsIso (cptιX c s) :=
  (IsPullback.of_hasPullback c.j (cptιZ c s)).isIso_fst_of_isIso

/-- **The fibre at a point with `s.pt` an isomorphism is `c` itself.** -/
def isoFib : CptIso (fibCpt c s) c where
  eX := asIso (cptιX c s)
  eB := asIso s.pt
  eZ := asIso (cptιZ c s)
  eP := asIso (fibι c.fbar s)
  hj := pullback.condition.symm
  hi := pullback.condition.symm
  hf := pullback.condition.symm

end Fib

section Gen

end Gen

section SpecOmega

variable (Λ : Type u) [CommRing Λ] (Ω : Type u) [Field Ω] [IsSepClosed Ω]

/-- **A sheaf on `Spec Ω` whose stalk is `≃ₗ Λ` is `≅ Λ`** (`ffSpec`). -/
def isoUnitOfStalk (G : EtSh Λ (Spec (CommRingCat.of Ω)))
    (e : ToType (((geomPtAt (specPt Ω)).stalkF Λ).obj G) ≃ₗ[Λ] Λ) : G ≅ unitSh Λ (Spec (CommRingCat.of Ω)) :=
  (ffSpec Λ Ω).preimageIso (e.toModuleIso ≪≫ (constStalkIso Λ _ (ModuleCat.of Λ Λ)).symm)

end SpecOmega

end RamanujanPetersson.EtPBC.C3

end

end


