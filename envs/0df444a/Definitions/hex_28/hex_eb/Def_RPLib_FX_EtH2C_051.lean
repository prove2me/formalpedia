-- Prove2me | Definitions.hex_28.hex_eb.Def_RPLib_FX_EtH2C_051
-- name    : RPLib_FX_EtH2C_051
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:43:29.446182+00:00
-- url     : https://prove2.me/theorems/28eb79fd-ac87-5119-ba77-9a9fbe0a2cd5
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 051
-- statement:
--   File 051 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtCompact_ParSuf`: S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_b3.hex_cf.Def_RPLib_FX_EtH2C_044
import Definitions.hex_b7.hex_8c.Def_RPLib_FX_EtH2C_046

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 051

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtCompact_ParSuf`: S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary
-/

set_option autoImplicit false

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

section Closed

end Closed

end General

section Point

end Point

section P1

variable (K : Type u) [Field K] [IsAlgClosed K] (Λ : Type u) [CommRing Λ]

/-- **`H^m_c(A^1 ⊆ P^1, F) ≅ H^m(P^1, cut univ F)` for `m ≥ 2`** (excision at `∞`). -/
theorem P1.extO_bijective (F : EtSh Λ (P1 K)) (n : ℕ) :
    Function.Bijective (extO F (P1.isLocallyClosed_univ K) (chartA1 K).opensRange (n + 2)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨b, rfl⟩ := (bdSet_extO_exact F (P1.isLocallyClosed_univ K) (chartA1 K).opensRange (n + 1) a).mp ha
    rw [P1.hc_diff_eq_zero K Λ F n b, map_zero]
  · intro a
    exact (extO_resC_exact F (P1.isLocallyClosed_univ K) (chartA1 K).opensRange (n + 2) a).mp
      (P1.hc_diff_eq_zero K Λ F (n + 1) _)

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_ParSuf =====
section

/-!
# S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary

* `map_shortExact_of_epi` (generic): a right adjoint keeps a short exact sequence short exact once the last map
  stays epi;
* `epi_push_stalk_range`: over `j u`, `j_* φ` is epi on stalks when `φ` is epi at `u` (`pushStkIso_natural`);
* `epi_push_stalk_bdry`: at a boundary point `s`, `(j_* g)_s̄` is epi once an `I_s`-fixed vector maps to `1`
  (`stalkEquivInert'`, `spHom'_natural`, every element of `(Λ_U)_η̄` is a multiple of `1`);
* **`epi_push`**: `j_* g` is epi when `g` is epi and every boundary point has an inertia-fixed lift of `1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.ParSuf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.SpPr

section Adj

end Adj

section Range

end Range

section Bdry

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

include hs in
/-- At a boundary point, `j_* g` is epi on stalks once some inertia-fixed vector maps to `1`. -/
theorem epi_push_stalk_bdry {E : EtSh Λ (Spec (CommRingCat.of A))} (hE : IsLisse Λ E)
    (g : E ⟶ unitSh Λ (Spec (CommRingCat.of A))) (w' : stalk Λ E (GenBr.genPt A))
    (hw' : w' ∈ invH (EssSurj.fibRep A K E hE) (Inert.inertP1 K j s))
    (h1 : (((geomPtAt (GenBr.genPt A)).stalkF Λ).map g).hom w' = oneStalk Λ (GenBr.genPt A)) :
    Epi (((geomPtAt s).stalkF Λ).map ((push j Λ).map g)) := by
  rw [ModuleCat.epi_iff_surjective]
  intro a
  obtain ⟨r, hr⟩ := FixLift.unitSh_stalk_span (Λ := Λ) (GenBr.genPt A)
    ((spHom' j s hs (unitSh Λ (Spec (CommRingCat.of A)))).hom a)
  obtain ⟨y, hy⟩ : ∃ y : stalk Λ ((push j Λ).obj E) s, (spHom' j s hs E).hom y = r • w' :=
    ⟨_, (stalkEquivInert'_val j s hs K E hE _).symm.trans
      (congrArg Subtype.val ((stalkEquivInert' j s hs K E hE).apply_symm_apply ⟨r • w', (invH _ _).smul_mem r hw'⟩))⟩
  refine ⟨y, (stalkEquivInert' j s hs K (unitSh Λ (Spec (CommRingCat.of A)))
    (isLisse_unitSh (Λ := Λ) (X := Spec (CommRingCat.of A)))).injective
    (Subtype.ext (((stalkEquivInert'_val j s hs K _ _ _).trans ?_).trans (stalkEquivInert'_val j s hs K _ _ _).symm))⟩
  exact (congrArg (fun ψ => ModuleCat.Hom.hom ψ y) (spHom'_natural j s hs g)).trans
    ((congrArg (((geomPtAt (GenBr.genPt A)).stalkF Λ).map g).hom hy).trans
      ((LinearMap.map_smul _ r w').trans ((congrArg (r • ·) h1).trans hr.symm)))

end Bdry

end RamanujanPetersson.EtCompact.ParSuf

end

end


