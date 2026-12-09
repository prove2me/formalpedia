-- Prove2me | Definitions.hex_7a.hex_f5.Def_RPLib_FX_EtH2C_009
-- name    : RPLib_FX_EtH2C_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:05:16.727882+00:00
-- url     : https://prove2.me/theorems/7af527be-bc85-56cc-b212-0fe747537321
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 009
-- statement:
--   File 009 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_CutMap`: S4-EtCompact, part 4: maps between cut sheaves
--   * `S4.Def_RP_EtCompact_Exc`: S4-EtCompact, part 5: the excision sequence (compact supports, subset model)
--   * `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
--   * `S4.Def_RP_EtCompact_A1Hc`: S4-EtCompact, part 29: `H^*_c(A^1, Λ)` inside `P^1` (O8a, file 3)
--   * `S4.Def_RP_EtCompact_GmKc`: S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)
--   * `S4.Def_RP_EtCompact_P1H3`: S4-EtCompact, E4 (O7b): `H^(n+3)(P¹, F) = 0` for every sheaf `F`
--   * `S4.Def_RP_EtArith_A_FrobNat`: S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`
--   * `S4.Def_RP_EtH2C_TrQ`: S4-EtH2-C FL (e), Galois part: stabilisers of primes over `t` are conjugate
--   * `S4.Def_RP_EtH2C_TrB`: S4-EtH2-C FL (e), chart part: `H¹` on an etale chart injects into `H¹(stab QA)` on the base
--   * `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
--   * `S4.Def_RP_EtH2C_InfG`: S4-EtH2-C phase T (InfG): generic tame vanishing of cocycles on the kernel of inflation
--   * `S4.Def_RP_EtH2C_InfS`: S4-EtH2-C phase T (InfS): tame vanishing for cocycles on a subgroup, and descent along a quotient
--   * `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_63.hex_e5.Def_RPLib_FX_EtH2C_005
import Definitions.hex_7f.hex_f5.Def_RPLib_FX_EtH2C_006

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 009

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_CutMap`: S4-EtCompact, part 4: maps between cut sheaves
* `S4.Def_RP_EtCompact_Exc`: S4-EtCompact, part 5: the excision sequence (compact supports, subset model)
* `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
* `S4.Def_RP_EtCompact_A1Hc`: S4-EtCompact, part 29: `H^*_c(A^1, Λ)` inside `P^1` (O8a, file 3)
* `S4.Def_RP_EtCompact_GmKc`: S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)
* `S4.Def_RP_EtCompact_P1H3`: S4-EtCompact, E4 (O7b): `H^(n+3)(P¹, F) = 0` for every sheaf `F`
* `S4.Def_RP_EtArith_A_FrobNat`: S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`
* `S4.Def_RP_EtH2C_TrQ`: S4-EtH2-C FL (e), Galois part: stabilisers of primes over `t` are conjugate
* `S4.Def_RP_EtH2C_TrB`: S4-EtH2-C FL (e), chart part: `H¹` on an etale chart injects into `H¹(stab QA)` on the base
* `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
* `S4.Def_RP_EtH2C_InfG`: S4-EtH2-C phase T (InfG): generic tame vanishing of cocycles on the kernel of inflation
* `S4.Def_RP_EtH2C_InfS`: S4-EtH2-C phase T (InfS): tame vanishing for cocycles on a subgroup, and descent along a quotient
* `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
-/

set_option autoImplicit false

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

end OpenLe

section QuotLe

variable {V V' : X.Opens} (h : V ≤ V')

@[reassoc (attr := simp)]
theorem quotCutπ_comp_quotCutLe (G : EtSh Λ X) : quotCutπ Λ V G ≫ quotCutLe h G = quotCutπ Λ V' G :=
  cokernel.π_desc _ _ _

theorem isIso_stalk_quotCutLe (G : EtSh Λ X) (s : GeomPt X) (hs : s.center ∉ V') :
    IsIso ((s.stalkF Λ).map (quotCutLe h G)) := by
  have := isIso_stalk_quotCutπ V G s (fun hv => hs (h hv))
  have h2 := isIso_stalk_quotCutπ V' G s hs
  have : IsIso ((s.stalkF Λ).map (quotCutπ Λ V G) ≫ (s.stalkF Λ).map (quotCutLe h G)) := by
    rw [← Functor.map_comp, quotCutπ_comp_quotCutLe]; exact h2
  exact IsIso.of_isIso_comp_left ((s.stalkF Λ).map (quotCutπ Λ V G)) _

end QuotLe

section OpenMap

end OpenMap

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

variable {Λ} (W : X.Opens) {V V' : X.Opens} (h : V ≤ V') (F : EtSh Λ X)

theorem epi_excComplex_g : Epi (excComplex W h F).g := by
  rw [epi_iff_stalk]
  intro x
  by_cases hW : x ∈ W
  · by_cases hV' : x ∈ V'
    · exact (isZero_stalk_cutWV_of_mem F _ (mem_center_geomPtAt hW)
        (mem_center_geomPtAt hV')).epi _
    · have : IsIso (((geomPtAt x).stalkF Λ).map (excComplex W h F).g) :=
        isIso_stalk_openCutMap W (quotCutLe h F) _ (mem_center_geomPtAt hW)
          (isIso_stalk_quotCutLe h F _ (not_mem_center_geomPtAt hV'))
      exact IsIso.epi_of_iso _
  · exact (isZero_stalk_cutWV_of_not_mem F _ (not_mem_center_geomPtAt hW)).epi _

theorem exact_excComplex : (excComplex W h F).Exact := by
  rw [exact_iff_stalk]
  intro x
  by_cases hW : x ∈ W
  · by_cases hV : x ∈ V
    · exact ShortComplex.exact_of_isZero_X₂ _
        (isZero_stalk_cutWV_of_mem F _ (mem_center_geomPtAt hW) (mem_center_geomPtAt hV))
    · by_cases hV' : x ∈ V'
      · have : IsIso (((geomPtAt x).stalkF Λ).map (excComplex W h F).f) :=
          isIso_stalk_openCutLe (inf_le_left : W ⊓ V' ≤ W) (quotCut Λ V F) _
            (mem_center_geomPtAt (show x ∈ W ⊓ V' from ⟨hW, hV'⟩))
        refine (ShortComplex.exact_iff_epi _ ((isZero_stalk_cutWV_of_mem F _
          (mem_center_geomPtAt hW) (mem_center_geomPtAt hV')).eq_of_tgt _ _)).2 ?_
        exact IsIso.epi_of_iso ((((geomPtAt x).stalkF Λ)).map (excComplex W h F).f)
      · have : IsIso (((geomPtAt x).stalkF Λ).map (excComplex W h F).g) :=
          isIso_stalk_openCutMap W (quotCutLe h F) _ (mem_center_geomPtAt hW)
            (isIso_stalk_quotCutLe h F _ (not_mem_center_geomPtAt hV'))
        refine (ShortComplex.exact_iff_mono _ ((isZero_stalk_cutWV_of_not_mem F _
          (not_mem_center_geomPtAt (fun hx : x ∈ W ⊓ V' => hV' hx.2))).eq_of_src _ _)).2 ?_
        exact IsIso.mono_of_iso ((((geomPtAt x).stalkF Λ)).map (excComplex W h F).g)
  · exact ShortComplex.exact_of_isZero_X₂ _
      (isZero_stalk_cutWV_of_not_mem F _ (not_mem_center_geomPtAt hW))

/-- **The excision short exact sequence** `0 → F_U → F_S → F_Z → 0`. -/
theorem excComplex_shortExact : (excComplex W h F).ShortExact :=
  ShortComplex.ShortExact.mk' (exact_excComplex W h F) (mono_excComplex_f W h F)
    (epi_excComplex_g W h F)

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

section Pres

variable (F : EtSh Λ X)

/-- Enlarging `V` to `V'` without changing `W ∩ Vᶜ`. -/
theorem isIso_cutWV_growV (W : X.Opens) {V V' : X.Opens} (h : V ≤ V')
    (hS : ∀ x, x ∈ W → x ∈ V' → x ∈ V) : IsIso (openCutMap W (quotCutLe h F)) := by
  rw [isIso_iff_stalk]
  intro x
  by_cases hW : x ∈ W
  · by_cases hV' : x ∈ V'
    · exact isIso_of_zero_zero _
        (isZero_stalk_cutWV_of_mem F _ (mem_center_geomPtAt hW) (mem_center_geomPtAt (hS x hW hV')))
        (isZero_stalk_cutWV_of_mem F _ (mem_center_geomPtAt hW) (mem_center_geomPtAt hV'))
    · exact isIso_stalk_openCutMap W (quotCutLe h F) _ (mem_center_geomPtAt hW)
        (isIso_stalk_quotCutLe h F _ (not_mem_center_geomPtAt hV'))
  · exact isIso_of_zero_zero _ (isZero_stalk_cutWV_of_not_mem F _ (not_mem_center_geomPtAt hW))
      (isZero_stalk_cutWV_of_not_mem F _ (not_mem_center_geomPtAt hW))

variable {W₁ V₁ W₂ V₂ : X.Opens} (hS : wvSet W₁ V₁ = wvSet W₂ V₂)

/-- **Presentation independence**: `W₁ ∩ V₁ᶜ = W₂ ∩ V₂ᶜ` gives `cutWV W₁ V₁ F ≅ cutWV W₂ V₂ F`. -/
def cutWVIso : cutWV Λ W₁ V₁ F ≅ cutWV Λ W₂ V₂ F :=
  (@asIso _ _ _ _ (openCutLe (inf_le_left : W₁ ⊓ W₂ ≤ W₁) (quotCut Λ V₁ F))
      (isIso_cutWV_shrinkW F V₁ _ (wv_cond₁ hS))).symm ≪≫
    @asIso _ _ _ _ (openCutMap (W₁ ⊓ W₂) (quotCutLe (le_sup_left : V₁ ≤ V₁ ⊔ V₂) F))
      (isIso_cutWV_growV F _ _ (wv_cond₂ hS)) ≪≫
    (@asIso _ _ _ _ (openCutMap (W₁ ⊓ W₂) (quotCutLe (le_sup_right : V₂ ≤ V₁ ⊔ V₂) F))
      (isIso_cutWV_growV F _ _ (by
        have h := wv_cond₂ hS.symm
        intro x hx hv
        exact h x ⟨hx.2, hx.1⟩ (Opens.mem_sup.2 ((Opens.mem_sup.1 hv).symm))))).symm ≪≫
    @asIso _ _ _ _ (openCutLe (inf_le_right : W₁ ⊓ W₂ ≤ W₂) (quotCut Λ V₂ F))
      (isIso_cutWV_shrinkW F V₂ _ (by
        have h := wv_cond₁ hS.symm
        intro x hx hx12
        exact h x hx (fun hx' => hx12 ⟨hx'.2, hx'.1⟩)))

end Pres

section HcSet

variable (F : EtSh Λ X)

/-- `cut S F ≅ cutWV W V F` for any presentation `S = W ∩ Vᶜ`. -/
def cutIsoCutWV {S : Set X} {W V : X.Opens} (h : wvSet W V = S) : cut Λ S F ≅ cutWV Λ W V F :=
  cutWVIso F ((wvSet_cut (S := S) (h ▸ isLocallyClosed_wvSet W V)).trans h.symm)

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

/-- `cut (univ ∩ O) F ≅ openCut O F` for an open `O`. -/
def cutOpenIso (O : X.Opens) (F : EtSh Λ X) : cut Λ (Set.univ ∩ (O : Set X)) F ≅ openCut Λ O F :=
  haveI := isIso_quotCutπ_of_forall (⊥ : X.Opens) F (fun x hx => by simp at hx)
  cutIsoCutWV F (wvSet_bot O) ≪≫ (lsh O.ι Λ).mapIso ((res O.ι Λ).mapIso (asIso (quotCutπ Λ ⊥ F)).symm)

end OpenCut

section A1

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ]

/-- The sheaf `i_* j_! (cut univ Λ_{A^1})` of the compactification is `cut (univ ∩ A^1) Λ_{P^1}`. -/
def A1.lshIso : (lsh (chartA1 K) Λ).obj (cut Λ Set.univ (unitSh Λ (A1 K))) ≅
    cut Λ (Set.univ ∩ ((chartA1 K).opensRange : Set (P1 K))) (unitSh Λ (P1 K)) :=
  (lsh (chartA1 K) Λ).mapIso (cutUnivIso _ ≪≫ (A1.resUnitIso K Λ).symm) ≪≫
    lshResIso (chartA1 K) _ ≪≫ (cutOpenIso _ _).symm

end A1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_GmKc =====
section

/-!
# S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)

`R = k[X]_X`, `K = k(X)`, `E = K_U = maxUnram R K`, `Γ = π₁(G_m)`, `N = lⁿ` invertible in `k`, `k` algebraically
closed, `γ ^ N = X`.

* `LX.exists_kchar_eq_one`: some `σ₁` has `kchar γ σ₁ = 1` (else `γ ^ l^(n-1) ∈ K` and `X` is an `l`-th power).
* `LX.hom_eq_kchar_smul`: every locally constant homomorphism `c : Γ → V` (`N • V = 0`) is
  `c σ = (kchar γ σ).val • c σ₁`.
* `LX.h1LinEquiv`: `H¹_cont(Γ, M) ≃ M` (trivial action, `N • M = 0`), evaluation at `σ₁`.
* **`Gm.nonempty_h1Equiv`**: `H^1(G_m, Λ) ≃+ Λ` for `lⁿ • Λ = 0`.
-/

set_option autoImplicit false

open Polynomial AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr Kummer EtPi1

section Gen

end Gen

section Kc

end Kc

section H1Gen

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {N : ℕ} [NeZero N]
  {M : Type} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ (Pi1 (LX k) (RatFunc k)) M)

omit [IsAlgClosed k] in
theorem LX.h1Lin_mk (hρ : ∀ g, ρ g = LinearMap.id) (σ₁ : (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))))
    (z : CurveCoh.Z1 ρ ⊤) : LX.h1Lin ρ hρ σ₁ (CurveCoh.H1.mk ρ ⊤ z) = z.1 σ₁ := rfl

end H1Gen

section GmH1

end GmH1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1H3 =====
section

/-!
# S4-EtCompact, E4 (O7b): `H^(n+3)(P¹, F) = 0` for every sheaf `F`

`j = chartA1 : A¹ ⟶ P¹`, `g = gen k[X]` the generic point of `A¹`.
* `P1.H_of_lsh`: `0 → j_! j^* F → F → Q → 0` with `Q` point-supported (E3) reduces to `j_! j^* F`;
* `P1.lsh_H`: `j_! Y ≅ j_! j^* j_* Y ↪ j_* Y` in `H^(n+3)` (the cokernel is point-supported);
* `P1.isZero_R1_gen`, `P1.isZero_R1_qt`, **`P1.H_push_eq_zero`**: `H^(n+3)(P¹, (g ≫ j)_* N) = 0` (Leray-lite);
* **`P1.H_add_three_eq_zero_all`**: dévissage along `j_!` of the unit `G ⟶ g_* g^* G` (kernel and cokernel vanish at
  the generic point, so they are acyclic by E3).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

section H3

open RamanujanPetersson.CdOne RamanujanPetersson.Tsen RamanujanPetersson.EtCompact.GenFrac

variable (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

/-- **`H^(n+3)(P¹, (g ≫ j)_* N) = 0`** (Leray-lite: `H²(η, -) = 0`, `R²= 0`, `R¹` point-supported). -/
theorem P1.H_push_eq_zero (N : EtSh Λ (Spec ((Spec (CommRingCat.of k[X])).residueField (GenBr.genPt k[X]))))
    (n : ℕ) (e : H Λ ((push (gen k[X] ≫ chartA1 k) Λ).obj N) (n + 3)) : e = 0 :=
  H_push_eq_zero_of_R1 (fun M e => H_genPt_eq_zero k l hl m hΛ 0 M e) (P1.isZero_R1_qt k l hl m hΛ) n N
    (fun e => P1.H_closed k _ (P1.isZero_R1_gen k N) n e) e

end H3

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtArith_A_FrobNat =====
section

/-!
# S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`

* `hcMapU c a n : H^n_c(X, F) →+ H^n_c(X, G)` for a sheaf map `a : F ⟶ G` (`S = univ`);
* `hcIso_natural`: `hcIso` (S4-EtPBC-B) commutes with `hcMapU`.
(Part 6b, `Def_RP_EtArith_A_FrobNatB`: `hcTr_natural`, `arithHc_natural`, `frobHc_natural`.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

section ExtAlg

end ExtAlg

variable {Λ : Type u} [CommRing Λ]

section Map

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

theorem hcMapU_apply {F G : EtSh Λ X} (a : F ⟶ G) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapU Λ c a n x = x.comp (Ext.mk₀ ((c.ext Λ).map ((cutUnivIso F).hom ≫ a ≫ (cutUnivIso G).inv)))
      (add_zero n) := rfl

end Map

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtH2C_TrQ =====
section

/-!
# S4-EtH2-C FL (e), Galois part: stabilisers of primes over `t` are conjugate

`A` a domain, `Ω = Ω_A`, `B = integralClosure A Ω`.
* `stabQ A Q ≤ Gal(η̄)`: the stabiliser of a prime `Q` of `B` (`mem_stabQ`; `II_eq_stabQ`: `II A t = stabQ A (PP A t)`);
* `isClosed_stabQ`;
* `isInvariant_Ω`: `B^{Gal(Ω/κ₀)} = A` for `A` integrally closed;
* **`exists_conj`**: two primes of `B` over the same prime of `A` are conjugate (profinite transitivity);
* `conjE`: `π ↦ g π g⁻¹ : stabQ A Q ≃* stabQ A P` when `conjK g • Q = P`, with continuous inverse.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.SpecLift

variable (A : Type) [CommRing A] [IsDomain A]

theorem mem_stabQ (Q : Ideal (integralClosure A (GenPt.genS A).Ω)) (π : Gal (GenBr.genPt A)) :
    π ∈ stabQ A Q ↔ ∀ y, galB (GenPt.conj A π) y ∈ Q ↔ y ∈ Q := by
  simp only [AbsWild.galB_conj_eq_smul]
  rw [mem_stabQ_smul]
  constructor
  · intro h y
    conv_lhs => rw [← h]
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
  · intro h
    ext y
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← h, smul_inv_smul]

theorem II_eq_stabQ (t : Spec (CommRingCat.of A)) : GenPt.II A t = stabQ A (GenPt.PP A t) := by
  ext σ
  rw [GenPt.mem_II, mem_stabQ]

/-- **`stabQ A Q` is closed.** -/
theorem isClosed_stabQ (Q : Ideal (integralClosure A (GenPt.genS A).Ω)) :
    IsClosed (stabQ A Q : Set (Gal (GenBr.genPt A))) := by
  have hII : (stabQ A Q : Set (Gal (GenBr.genPt A))) =
      ⋂ b, {σ | galB (GenPt.conj A σ) b ∈ Q ↔ b ∈ Q} := by
    ext σ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    exact mem_stabQ A Q σ
  rw [hII]
  refine isClosed_iInter fun b => ?_
  let z := (GenPt.sepE A).symm (b : (GenPt.genS A).Ω)
  let H := (IntermediateField.adjoin (GenBr.genField A) ({z} : Set (SeparableClosure (GenBr.genField A)))).fixingSubgroup
  have : FiniteDimensional (GenBr.genField A)
      (IntermediateField.adjoin (GenBr.genField A) ({z} : Set (SeparableClosure (GenBr.genField A)))) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have hO : IsOpen (H : Set (Gal (GenBr.genPt A))) := IntermediateField.fixingSubgroup_isOpen _
  have hfix : ∀ σ τ : Gal (GenBr.genPt A), τ ∈ H → galB (GenPt.conj A (σ * τ)) b = galB (GenPt.conj A σ) b := by
    intro σ τ hτ
    apply Subtype.ext
    rw [galB_coe, galB_coe, GenPt.conj_apply, GenPt.conj_apply, AlgEquiv.mul_apply]
    have hz : τ z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ z
      (IntermediateField.mem_adjoin_simple_self _ z)
    exact congrArg (fun w => GenPt.sepE A (σ w)) hz
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨σ • (H : Set (Gal (GenBr.genPt A))), ?_, hO.smul σ, ⟨1, H.one_mem, by show σ * 1 = σ; exact mul_one σ⟩⟩
  rintro _ ⟨τ, hτ, rfl⟩
  intro h
  apply hσ
  have h' : galB (GenPt.conj A (σ * τ)) b ∈ Q ↔ b ∈ Q := h
  rwa [hfix σ τ hτ] at h'

variable {A}

/-- `π ↦ g π g⁻¹ : stabQ A Q ≃* stabQ A P` when `conjK g • Q = P`. -/
def conjE {P Q : Ideal (integralClosure A (GenPt.genS A).Ω)} (g : Gal (GenBr.genPt A))
    (hg : AbsWild.conjK A g • Q = P) : stabQ A Q ≃* stabQ A P where
  toFun π := ⟨g * π * g⁻¹, by
    rw [mem_stabQ_smul, map_mul, map_mul, mul_smul, mul_smul, map_inv, ← hg, inv_smul_smul,
      (mem_stabQ_smul A Q π).1 π.2]⟩
  invFun τ := ⟨g⁻¹ * τ * g, by
    rw [mem_stabQ_smul, map_mul, map_mul, mul_smul, mul_smul, map_inv, hg, (mem_stabQ_smul A P τ).1 τ.2, ← hg,
      inv_smul_smul]⟩
  left_inv π := Subtype.ext (by simp [mul_assoc])
  right_inv τ := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

theorem conjE_apply {P Q : Ideal (integralClosure A (GenPt.genS A).Ω)} (g : Gal (GenBr.genPt A))
    (hg : AbsWild.conjK A g • Q = P) (π : stabQ A Q) : (conjE g hg π : Gal (GenBr.genPt A)) = g * π * g⁻¹ :=
  rfl

theorem continuous_conjE_symm {P Q : Ideal (integralClosure A (GenPt.genS A).Ω)} (g : Gal (GenBr.genPt A))
    (hg : AbsWild.conjK A g • Q = P) : Continuous (conjE g hg).symm :=
  continuous_induced_rng.2 ((continuous_const.mul continuous_subtype_val).mul continuous_const)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_TrB =====
section

/-!
# S4-EtH2-C FL (e), chart part: `H¹` on an etale chart injects into `H¹(stab QA)` on the base

`B` etale over `A` (domains, `A → B` injective), `v` a point of `Spec B` with trivial residue extension.
* `continuous_phi`: `phi : Gal(η̄_B) →* Gal(η̄_A)` is continuous;
* `GamB := (stabQ A QA).comap phi ⊇ II B v` (`II_le_GamB`), `phiE : GamB ≃* stabQ A QA`, continuous inverse;
* **`exists_inj_chart`**: `H¹(GamB, (j_B* G'_B)_η̄) ↪ H¹(stabQ A QA, (j* G')_η̄)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.EtH2W.IPl RamanujanPetersson.CurveCoh

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

/-- `phi⁻¹(stab QA)`. -/
abbrev GamB (v : Spec (CommRingCat.of B)) : Subgroup (Gal (GenBr.genPt B)) :=
  (stabQ A (IStab.QA A B hAB v)).comap (phi A B hAB)

theorem II_le_GamB (v : Spec (CommRingCat.of B)) : GenPt.II B v ≤ GamB A B hAB v := fun σ hσ =>
  (mem_stabQ A _ _).2 (IStab.phi_mem_stab A B hAB v σ hσ)

/-- `phi : GamB ≃* stab QA`. -/
def phiE [Algebra.Etale A B] (v : Spec (CommRingCat.of B))
    (hPP : ∀ b : integralClosure B (GenPt.genS B).Ω, ∃ c : B,
      b - algebraMap B (integralClosure B (GenPt.genS B).Ω) c ∈ GenPt.PP B v)
    (hresB : ∀ c : B, ∃ a : A, c - algebraMap A B a ∈ v.asIdeal) :
    GamB A B hAB v ≃* stabQ A (IStab.QA A B hAB v) :=
  MulEquiv.ofBijective (((phi A B hAB).comp (GamB A B hAB v).subtype).codRestrict _ fun σ => σ.2)
    ⟨fun a b h => Subtype.ext (phi_injective A B hAB (congrArg Subtype.val h)), fun τ => by
      obtain ⟨σ, hσ⟩ := IStab.exists_phi_of_stab A B hAB v hPP hresB τ ((mem_stabQ A _ _).1 τ.2)
      have hm : σ ∈ GamB A B hAB v := by
        show phi A B hAB σ ∈ stabQ A (IStab.QA A B hAB v)
        rw [hσ]
        exact τ.2
      exact ⟨⟨σ, hm⟩, Subtype.ext hσ⟩⟩

theorem phiE_apply [Algebra.Etale A B] (v : Spec (CommRingCat.of B))
    (hPP : ∀ b : integralClosure B (GenPt.genS B).Ω, ∃ c : B,
      b - algebraMap B (integralClosure B (GenPt.genS B).Ω) c ∈ GenPt.PP B v)
    (hresB : ∀ c : B, ∃ a : A, c - algebraMap A B a ∈ v.asIdeal) (σ : GamB A B hAB v) :
    (phiE A B hAB v hPP hresB σ : Gal (GenBr.genPt A)) = phi A B hAB σ := rfl

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_InfC1 =====
section

/-!
# S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`

`∞`-chart, `Q := PP k[X] t∞`, finite Galois levels `L` of `Ω / κ0`:
* `fL L = rst_L ∘ conjK` and `fL_mem_inertia` (`II` lands in the inertia group of `Q_L`);
* `phiL L : II →* inertia(Q_L)`, `KL L := ker(II → inertia(Q_L) ⧸ G_1)`, **`isCyclic_KL`** (`II ⧸ KL L` cyclic),
  `mem_KL_iff`, **`KL_mono`** (`L₁ ≤ L₂ → KL L₂ ≤ KL L₁`);
* `pw_le_II`, `exists_pw_of_mem_W` (wild decomposition) and **`exists_level`** (open `V` contains `ker fL` for some `L`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W Polynomial

variable (k : Type) [Field k] [IsAlgClosed k]

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem pw_le_II : AbsWild.Pw k[X] k (h0I k) (hkI k) ≤ GenPt.II k[X] (tInf k) := fun π hπ =>
  (GenPt.mem_II k[X] (tInf k) π).2 fun y => AbsWild.pw_stab k[X] k (h0I k) (hkI k) hπ y

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_InfG =====
section

/-!
# S4-EtH2-C phase T (InfG): generic tame vanishing of cocycles on the kernel of inflation

* `cocycle_pow_of_triv`: `c (n ^ u) = u • c n` when `ρ n = 1`;
* **`cocycle_eq_zero_of_tame`**: `G` profinite, `c` a locally constant cocycle, `ρ` with open kernel, `P` pro-(unit in
  `Λ`). If `ρ n = 1` and for every open normal `V` some `n ^ u` (`u` a unit of `Λ`) lies in `V · P`, then `c n = 0`;
* **`tame_pow_mem`**: finite-level tame step. `I ⧸ K` cyclic, `χ : I ↠ ℤ/N` trivial on `K ≤ φ⁻¹ W`, `χ n = 1` and
  `|H| ∣ N u` give `φ (n ^ u) ∈ W`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W

section Coc

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  {ρ : Representation Λ G M}

/-- On an element acting trivially a cocycle is additive in powers. -/
theorem cocycle_pow_of_triv {c : G → M} (hc : IsCocycle ρ c) {n : G} (hn : ρ n = 1) (u : ℕ) :
    c (n ^ u) = u • c n := by
  rw [cocycle_pow ρ c hc n u, hn]
  simp

end Coc

section Fin

/-- **Finite-level tame step.** -/
theorem tame_pow_mem {I H : Type*} [Group I] [Group H] [Finite H] (φ : I →* H) (W : Subgroup H) [W.Normal]
    (K : Subgroup I) [K.Normal] [IsCyclic (I ⧸ K)] (hKW : K ≤ W.comap φ) {N : ℕ} [NeZero N]
    (χ : I →* Multiplicative (ZMod N)) (hχ : Function.Surjective χ) (hK : K ≤ χ.ker) {n : I} (hn : χ n = 1)
    {u : ℕ} (hu : Nat.card H ∣ N * u) : φ (n ^ u) ∈ W := by
  obtain ⟨y, w, hw, rfl⟩ := exists_pow_mul_mem K χ hχ hK hn
  have hw' : ((φ w : H) : H ⧸ W) = 1 := (QuotientGroup.eq_one_iff _).2 (hKW hw)
  obtain ⟨t, ht⟩ := hu
  have key : ((φ ((y ^ N * w) ^ u) : H) : H ⧸ W) = 1 := by
    rw [map_pow, map_mul, map_pow, QuotientGroup.mk_pow, QuotientGroup.mk_mul, hw', mul_one,
      QuotientGroup.mk_pow, ← pow_mul, ht, pow_mul, ← QuotientGroup.mk_pow, pow_card_eq_one',
      QuotientGroup.mk_one, one_pow]
  exact (QuotientGroup.eq_one_iff _).1 key

end Fin

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_InfS =====
section

/-!
# S4-EtH2-C phase T (InfS): tame vanishing for cocycles on a subgroup, and descent along a quotient

* **`z1_eq_zero_of_tame`**: `G` profinite, `c ∈ Z1 ρ I` (locally constant cocycle on the subgroup `I`), `ρ` with open
  kernel, `P ≤ I` pro-(unit in `Λ`). If `ρ n = 1` and every open normal `V` contains `n ^ u · π⁻¹` for a unit `u` and
  `π ∈ P`, then `c n = 0`.
* **`exists_desc`**: `I ≤ G` closed (`G` compact), `ψ : G →* H` continuous (`H` T2), `c : I → M` locally constant and
  constant on the fibres of `ψ`: it descends to a locally constant `c̄` on `I.map ψ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

section Van

variable {Λ : Type} [CommRing Λ] {G : Type} [Group G] {M : Type} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M) [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **Tame vanishing on a subgroup.** -/
theorem z1_eq_zero_of_tame (I : Subgroup G) {c : I → M} (hc : c ∈ Z1 ρ I) (hρ : IsOpen (ρ.ker : Set G))
    (P : Subgroup G) (hPI : P ≤ I) (hP : ProUnit Λ P) {n : I} (hn : ρ n = 1)
    (hT : ∀ V : Subgroup G, IsOpen (V : Set G) → V.Normal →
      ∃ u : ℕ, IsUnit (u : Λ) ∧ ∃ v ∈ V, ∃ π ∈ P, (n : G) ^ u = v * π) : c n = 0 := by
  obtain ⟨hcl, hcc⟩ := hc
  have hcoc : IsCocycle (ρ.comp I.subtype) c := hcc
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 (hcl.isOpen_fiber 0)
  have h1U : (1 : G) ∈ U := by
    have h : (1 : I) ∈ (Subtype.val ⁻¹' U : Set I) := by
      rw [hUe]
      exact hcoc.map_one
    exact h
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hU.inter hρ)
    (⟨h1U, ρ.ker.one_mem⟩ : (1 : G) ∈ U ∩ (ρ.ker : Set G))
  have hVn : V.toSubgroup.Normal := V.isNormal'
  have hcV : ∀ x : I, (x : G) ∈ V → c x = 0 := fun x hx => by
    have h : x ∈ (Subtype.val ⁻¹' U : Set I) := (hV hx).1
    rw [hUe] at h
    exact h
  have hρV : ∀ x : G, x ∈ V → ρ x = 1 := fun x hx => (hV hx).2
  obtain ⟨u, hu, v, hv, π, hπ, he⟩ := hT V.toSubgroup V.isOpen' hVn
  have hπI : π ∈ I := hPI hπ
  have hve : v = (n : G) ^ u * π⁻¹ := by rw [he, mul_inv_cancel_right]
  have hvI : v ∈ I := by
    rw [hve]
    exact I.mul_mem (I.pow_mem n.2 u) (I.inv_mem hπI)
  have hρv : ρ v = 1 := hρV v hv
  have hρvi : ρ v⁻¹ = 1 := hρV v⁻¹ (V.toSubgroup.inv_mem hv)
  have hρπ : ρ π = 1 := by
    have hπe : π = v⁻¹ * (n : G) ^ u := by rw [he, inv_mul_cancel_left]
    rw [hπe, map_mul, hρvi, map_pow, hn, one_pow, one_mul]
  -- `c π = 0`: `π ^ e ∈ V` for the (unit) index `e = [P : P ∩ V]`
  have hπe : π ^ (V.toSubgroup.subgroupOf P).index ∈ V := by
    have h := Subgroup.pow_index_mem (V.toSubgroup.subgroupOf P) (⟨π, hπ⟩ : P)
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow] at h
    exact h
  have hcπ : c ⟨π, hπI⟩ = 0 := by
    have h1 : c (⟨π, hπI⟩ ^ (V.toSubgroup.subgroupOf P).index) = 0 :=
      hcV _ (by rw [Subgroup.coe_pow]; exact hπe)
    rw [cocycle_pow_of_triv hcoc (show (ρ.comp I.subtype) ⟨π, hπI⟩ = 1 from hρπ)] at h1
    have h2 : (((V.toSubgroup.subgroupOf P).index : ℕ) : Λ) • c ⟨π, hπI⟩ =
        (((V.toSubgroup.subgroupOf P).index : ℕ) : Λ) • 0 := by
      rw [Nat.cast_smul_eq_nsmul, h1, smul_zero]
    exact (hP V.toSubgroup V.isOpen' hVn).smul_left_cancel.1 h2
  have hnu : n ^ u = (⟨v, hvI⟩ : I) * ⟨π, hπI⟩ := Subtype.ext (by rw [Subgroup.coe_pow, he]; rfl)
  have h3 : c (n ^ u) = 0 := by
    rw [hnu, hcoc, hcV ⟨v, hvI⟩ hv, hcπ, map_zero, add_zero]
  have h4 : (u : Λ) • c n = (u : Λ) • 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← cocycle_pow_of_triv hcoc (show (ρ.comp I.subtype) n = 1 from hn) u, h3,
      smul_zero]
  exact hu.smul_left_cancel.1 h4

end Van

section Desc

end Desc

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_H2KTr =====
section

/-!
# S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups

* `z1Pull`: pull back locally constant cocycles along a continuous hom of subgroups compatible with the actions;
* for `φ : G' →* G`, `e : Γ' ≃ₜ* Γ` with `e g = φ g`, and inertia families on the same index set with
  `g ∈ I' s ↔ φ g ∈ I s` on `Γ'`: `iotS`, `kapS` (`Γ ⊓ I s ⇄ Γ' ⊓ I' s`), `piTr` and
  **`h2KTr : H2K (ρ ∘ φ) Γ' I' ≃ₗ H2K ρ Γ I`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx RamanujanPetersson.EtPi1Geo

section Pull

end Pull

section Tr

variable {k : Type} [CommRing k] {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (φ : G' →* G)
  {Γ : Subgroup G} {Γ' : Subgroup G'} (e : Γ' ≃ₜ* Γ) (he : ∀ g : Γ', ((e g : Γ) : G) = φ g)
  {S : Type} (I : S → Subgroup G) (I' : S → Subgroup G')
  (hI : ∀ (s : S) (g : Γ'), (g : G') ∈ I' s ↔ φ g ∈ I s)

/-- `Γ' ⊓ I' s → Γ ⊓ I s`, `g ↦ e g`. -/
def kapS (φ : G' →* G) (e : Γ' ≃ₜ* Γ) (he : ∀ g : Γ', ((e g : Γ) : G) = φ g) (I : S → Subgroup G)
    (I' : S → Subgroup G') (hI : ∀ (s : S) (g : Γ'), (g : G') ∈ I' s ↔ φ g ∈ I s) (s : S) :
    (Γ' ⊓ I' s : Subgroup G') →* (Γ ⊓ I s : Subgroup G) where
  toFun g := ⟨(e ⟨g, (Subgroup.mem_inf.1 g.2).1⟩ : Γ), Subgroup.mem_inf.2 ⟨(e _).2,
    by rw [he]; exact (hI s _).1 (Subgroup.mem_inf.1 g.2).2⟩⟩
  map_one' := Subtype.ext (by exact congrArg (fun x : Γ => (x : G)) (map_one e))
  map_mul' a b := Subtype.ext (by exact (congrArg (fun x : Γ => (x : G))
    (map_mul e ⟨a, (Subgroup.mem_inf.1 a.2).1⟩ ⟨b, (Subgroup.mem_inf.1 b.2).1⟩)))

theorem coe_iotS (s : S) (g : (Γ ⊓ I s : Subgroup G)) :
    ((iotS φ e he I I' hI s g : (Γ' ⊓ I' s : Subgroup G')) : G') =
      ((e.symm ⟨g, (Subgroup.mem_inf.1 g.2).1⟩ : Γ') : G') := rfl

theorem coe_kapS (s : S) (g : (Γ' ⊓ I' s : Subgroup G')) :
    ((kapS φ e he I I' hI s g : (Γ ⊓ I s : Subgroup G)) : G) =
      ((e ⟨g, (Subgroup.mem_inf.1 g.2).1⟩ : Γ) : G) := rfl

theorem continuous_kapS (s : S) : Continuous (kapS φ e he I I' hI s) :=
  (continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

theorem rho_iotS (s : S) (g : (Γ ⊓ I s : Subgroup G)) :
    (ρ.comp φ) (iotS φ e he I I' hI s g : (Γ' ⊓ I' s : Subgroup G')) = ρ g := by
  rw [MonoidHom.comp_apply, coe_iotS, ← he, ContinuousMulEquiv.apply_symm_apply]

theorem rho_kapS (s : S) (g : (Γ' ⊓ I' s : Subgroup G')) :
    ρ (kapS φ e he I I' hI s g : (Γ ⊓ I s : Subgroup G)) = (ρ.comp φ) g := by
  rw [MonoidHom.comp_apply, coe_kapS, he]

/-- The cocycle transport on the boundary terms. -/
def piTr : ((s : S) → Z1 (ρ.comp φ) (Γ' ⊓ I' s)) ≃ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s)) :=
  LinearEquiv.piCongrRight fun s => LinearEquiv.ofLinearMap
    (z1Pull ρ (ρ.comp φ) (iotS φ e he I I' hI s) (continuous_iotS φ e he I I' hI s) (rho_iotS ρ φ e he I I' hI s))
    (z1Pull (ρ.comp φ) ρ (kapS φ e he I I' hI s) (continuous_kapS φ e he I I' hI s) (rho_kapS ρ φ e he I I' hI s))
    (LinearMap.ext fun c => Subtype.ext (funext fun g => congrArg (c : (Γ ⊓ I s : Subgroup G) → M)
      (Subtype.ext (by exact (congrArg (fun x : Γ => (x : G))
        (e.apply_symm_apply ⟨(g : G), (Subgroup.mem_inf.1 g.2).1⟩))))))
    (LinearMap.ext fun c => Subtype.ext (funext fun g => congrArg (c : (Γ' ⊓ I' s : Subgroup G') → M)
      (Subtype.ext (by exact (congrArg (fun x : Γ' => (x : G'))
        (e.symm_apply_apply ⟨(g : G'), (Subgroup.mem_inf.1 g.2).1⟩))))))

end Tr

end RamanujanPetersson.EtH2C

end

end


