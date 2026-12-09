-- Prove2me | Definitions.hex_22.hex_c5.Def_RPLib_FX_EtFinite_004
-- name    : RPLib_FX_EtFinite_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T04:00:14.732911+00:00
-- url     : https://prove2.me/theorems/22c55977-76bc-5578-875e-a38f1d60eba6
-- title:
--   Lisse criteria for étale sheaves on affine space and curves, library file 004
-- statement:
--   File 004 of the library for lisse criteria of étale sheaves on affine space and curves: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
--   * `S4.Def_RP_EtFinite_PtHc`: S4-EtFinite, part PtHc: `H^0_c(U, G) = 0` kills point sections (R27 items (2) PUNCT-CURVE, (4) LISSE-CURVE)
--   * `S4.Def_RP_EtFinite_Slice`: S4-EtFinite, part Slice: R27 (3) SLICE-SURF and (4) LISSE-SURF
--
--   **Formalization note.** One file of a library formalizing lisse criteria for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): stalks at geometric points (`geomPtAt`, `stalkF`), the vanishing of $H^0_c$ for a compactification (`HcZero c G`, $H^0_c = \operatorname{Ext}^0(\Lambda_P, i_* j_! G)$), sheaves without nonzero sections of nowhere dense support (`NoThinSec`), purity and étale-local irreducibility of smooth schemes over a field, and the criterion `isLisse_of_lines`: on $\mathbb{A}^n_K$ ($K$ algebraically closed, $\Lambda$ finite) a sheaf with $H^0_c(\mathbb{A}^1_K, \varphi^* G) = 0$ on every parametrised line $\varphi(t) = z + t d$ ($d \neq 0$) whose closed stalks are free and finite of one cardinality is lisse (`IsLisse`). It builds on the étale sheaf, compact support and proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé IX (locally constant and constructible étale sheaves), Lecture Notes in Math. 305, Springer (1973); SGA 1, Exposé X, Théorème 3.1 (purity of the branch locus); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_20.hex_78.Def_RPLib_FX_EtFinite_003

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 004

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
* `S4.Def_RP_EtFinite_PtHc`: S4-EtFinite, part PtHc: `H^0_c(U, G) = 0` kills point sections (R27 items (2) PUNCT-CURVE, (4) LISSE-CURVE)
* `S4.Def_RP_EtFinite_Slice`: S4-EtFinite, part Slice: R27 (3) SLICE-SURF and (4) LISSE-SURF
-/

set_option autoImplicit false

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

/-- **Exactness at `H^n(X, j_* G)`** (elementwise): `toQ y = 0 → y ∈ range f`. -/
theorem bd_exact₂ (G : EtSh Λ U) (n : ℕ) (y : H Λ ((push j Λ).obj G) n) (hy : toQ j G n y = 0) :
    ∃ x : H Λ (bdSC j G).X₁ n, Hmap Λ (bdSC j G).f n x = y :=
  Abelian.Ext.covariant_sequence_exact₂ _ (bd_shortExact j G) y hy

/-- `toQ ∘ cmp = 0`. -/
theorem toQ_cmp (G : EtSh Λ U) (n : ℕ) (x : H Λ ((lsh j Λ).obj G) n) : toQ j G n (cmp j G n x) = 0 := by
  rw [cmp_apply, toQ, Hmap_apply, Hmap_apply, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀, (bdSC j G).zero, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

/-- **Exactness at `H^n(X, j_* G)`** in terms of `j_! G`: `range cmp = ker toQ`. -/
theorem cmp_exact (G : EtSh Λ U) (n : ℕ) : Function.Exact (cmp j G n) (toQ j G n) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := bd_exact₂ j G n y hy
    exact ⟨(Hiso Λ (lshIso j G) n).symm x, by rw [cmp_apply, AddEquiv.apply_symm_apply, hx]⟩
  · rintro ⟨x, rfl⟩
    exact toQ_cmp j G n x

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtFinite_PtHc =====
section

/-!
# S4-EtFinite, part PtHc: `H^0_c(U, G) = 0` kills point sections (R27 items (2) PUNCT-CURVE, (4) LISSE-CURVE)

* **`noPtSec_of_hc`**: for any compactification `c` of `f : X ⟶ B` over a Jacobson base, `HcZero c G`
  gives `NoPtSec G` (boundary sequence `0 → j_! G → j_* G → Q → 0`, `H^0_c = H^0(Z, j_! G)`);
* **`noThinSec_of_hc`** (PUNCT-CURVE): for `U` with an open immersion `j : U ⟶ P¹` over `k = k̄`,
  `HcZero c G` gives `NoThinSec G`;
* **`isLisse_of_hc`** (LISSE-CURVE): free finite closed stalks of one cardinality plus `HcZero c G` give
  `IsLisse Λ G`.

For `U ⊆ A¹` (via `ι : U ⟶ A1 k`) take `j := ι ≫ chartA1 k` and `c := EtPD2A.openCpt (A1.cpt k) ι`;
for `U = A¹` take `j := chartA1 k` and `c := A1.cpt k`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact
open RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.Supp RamanujanPetersson.EtCompact.PtSec
open RamanujanPetersson.EtCompact.CurveHn

noncomputable section

namespace RamanujanPetersson.EtFinite

section General

universe u

variable {Λ : Type u} [CommRing Λ]

/-- **`H^0_c(X, G) = 0` gives `NoPtSec G`** for any compactification over a Jacobson base. -/
theorem noPtSec_of_hc {X B : Scheme.{u}} {f : X ⟶ B} [JacobsonSpace B] (c : Cpt f) (G : EtSh Λ X)
    (h : HcZero c G) : NoPtSec G := by
  have : JacobsonSpace c.Z := LocallyOfFiniteType.jacobsonSpace (c.i ≫ c.fbar)
  intro x hx s hs
  have hφ := comp_bdQ_eq_zero c.j G x
    (Scheme.Hom.closePoints_subset_preimage_closedPoints c.j hx) s hs
  have hQ : toQ c.j G 0 (Abelian.Ext.mk₀ ((resAdj c.j Λ).homEquiv _ _
      ((resUnitIsoOf (Λ := Λ) c.j).hom ≫ ofSec s))) = 0 := by
    rw [Hmap_apply, Abelian.Ext.mk₀_comp_mk₀, hφ, Abelian.Ext.mk₀_zero]
  obtain ⟨y, hy⟩ := (cmp_exact c.j G 0 _).1 hQ
  have hy0 : y = 0 := by
    have : Subsingleton (c.Hc Λ Set.univ G 0) := h
    have e : c.Hc Λ Set.univ G 0 ≃+ H Λ ((lsh c.j Λ).obj G) 0 :=
      (closedH Λ c.i _ 0).trans (Hiso Λ ((lsh c.j Λ).mapIso (cutUnivIso G)) 0)
    exact e.symm.injective (Subsingleton.elim _ _)
  rw [hy0, map_zero] at hy
  have h4 := (Abelian.Ext.mk₀_eq_zero_iff _).1 hy.symm
  have h5 : (resUnitIsoOf (Λ := Λ) c.j).hom ≫ ofSec s = 0 :=
    ((resAdj c.j Λ).homAddEquiv _ _).injective (h4.trans (map_zero _).symm)
  have h6 : ofSec s = 0 := (cancel_epi (resUnitIsoOf (Λ := Λ) c.j).hom).1 (h5.trans comp_zero.symm)
  rw [← sc_ofSec s, h6, sc_zero]

end General

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {U : Scheme.{0}}

/-- **PUNCT-CURVE**: for `U` with an open immersion `j : U ⟶ P¹` over `k = k̄`, any compactification `c`
of `U` over a Jacobson base and `G` on `U`, `H^0_c(U, G) = 0` gives `NoThinSec G`. -/
theorem noThinSec_of_hc (j : U ⟶ P1 k) [IsOpenImmersion j] {B : Scheme.{0}} {f : U ⟶ B}
    [JacobsonSpace B] (c : Cpt f) (G : EtSh Λ U) (h : HcZero c G) : NoThinSec G := by
  have : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
  have hinj : Function.Injective j := j.isOpenEmbedding.injective
  have hcl : ∀ y : U, j y ≠ P1.genPt k → IsClosed ({y} : Set U) := fun y hy => by
    have h1 := (P1.isClosed_of_ne_genPt k (j y) hy).preimage j.continuous
    have h2 : (j ⁻¹' {j y} : Set U) = {y} :=
      Set.ext fun z => ⟨fun hz => hinj hz, fun hz => by rw [Set.mem_singleton_iff.1 hz]; rfl⟩
    rwa [h2] at h1
  refine noThinSec_of_noPtSec (etLocIrr_of_isOpenImmersion_P1 j) (fun y hy y' hy' => ?_)
    (fun y hy => ?_) G (noPtSec_of_hc c G h)
  · have hjy : j y = P1.genPt k := by
      by_contra hne
      exact hy (hcl y hne)
    have hjy' : j y' = P1.genPt k := by
      by_contra hne
      have h3 := specializes_iff_mem_closure.1 (hy'.map j.continuous)
      rw [(P1.isClosed_of_ne_genPt k (j y') hne).closure_eq, Set.mem_singleton_iff] at h3
      exact hne (h3.symm.trans hjy)
    exact hinj (hjy'.trans hjy.symm)
  · have := EtPBC.isAlgClosed_residue_of_closed (j ≫ P1.toSpecK k) y hy
    exact gal_subsingleton y

end P1

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_Slice =====
section

/-!
# S4-EtFinite, part Slice: R27 (3) SLICE-SURF and (4) LISSE-SURF

**`noThinSec_of_lines`**: over `K = K̄`, a sheaf `G` on `A^n_K = Spec K[X_0, …, X_(n-1)]` (`n > 0`; `n = 2` is
SLICE-SURF) with `H^0_c(A¹, φ^* G) = 0` on every parametrised line `φ(t) = z + t • d` (`d ≠ 0`) has no
nonzero section with nowhere dense support.

Proof: a thin support has a closed point `v` over `z ∈ K^n`; on an affine neighbourhood it lies over a
hypersurface `V(f)` (`exists_hyp`); a line through `z` with `f ∘ line ≠ 0` (`exists_dir`) meets that support in a
thin set, so the pulled-back section dies (`noThinSec_of_hc`), hence `v` is not in the support
(`not_mem_supp_of_pbSec`).

**`isLisse_of_lines`** (LISSE-SURF for `n = 2`): the same line hypothesis plus free finite closed stalks of one
cardinality give `IsLisse` (`ePure_of_noThinSec`, `etLocIrr_mvPolynomial`, `isLisse_of_pure`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

noncomputable section

namespace RamanujanPetersson.EtFinite

variable {K : Type} [Field K] [IsAlgClosed K] {Λ : Type} [CommRing Λ] {n : ℕ}

/-- **SLICE** (R27 (3) SLICE-SURF for `n = 2`): `H^0_c(A¹, φ^* G) = 0` on every parametrised line gives
`NoThinSec G` on `A^n_K`. -/
theorem noThinSec_of_lines (hn : 0 < n) (G : EtSh Λ (AnP K n))
    (h : ∀ z d : Fin n → K, d ≠ 0 → HcZero (A1.cpt K) ((pull (line K n z d) Λ).obj G)) :
    NoThinSec G := by
  intro V w hthin
  have : Etale V.hom := V.prop
  have : JacobsonSpace V.left := LocallyOfFiniteType.jacobsonSpace (V.hom ≫ AnP.toSpecK K n)
  refine Cech.eq_zero_of_germs G w fun y a => Cech.germ_eq_zero_of_not_mem_supp G w y a fun hva => ?_
  obtain ⟨v, hv, hvc⟩ := nonempty_inter_closedPoints ⟨_, hva⟩ (Cech.isClosed_supp G w).isLocallyClosed
  have hxc : IsClosed ({V.hom v} : Set (AnP K n)) :=
    EtPBC.isClosed_hom_of_isClosed (AnP.toSpecK K n) V hvc
  obtain ⟨z, hz⟩ := exists_eval_of_isClosed (V.hom v) hxc
  obtain ⟨U, hU, hvU, -⟩ := exists_isAffineOpen_mem_and_subset (x := v) (U := ⊤) trivial
  let W := Cech.opn V U
  let ι := Cech.opnι V U
  let w' := (G.obj.map ι.op).hom w
  obtain ⟨v', hv'⟩ : v ∈ Set.range ι.left := by
    show v ∈ Set.range U.ι
    rw [Scheme.Opens.range_ι]
    exact hvU
  have hv's : v' ∈ Cech.supp G w' := mem_supp_map G ι w v' (by rw [hv']; exact hv)
  have hWv : W.hom v' = V.hom v := by
    rw [← hv']
    rfl
  have hthin' : interior (Cech.supp G w') = ∅ := by
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hO : IsOpen (ι.left '' interior (Cech.supp G w')) :=
      U.ι.isOpenEmbedding.isOpenMap _ isOpen_interior
    have hsub : ι.left '' interior (Cech.supp G w') ⊆ Cech.supp G w := by
      rintro _ ⟨q, hq, rfl⟩
      exact mem_supp_of_map G ι w q (interior_subset hq)
    have h1 := interior_maximal hsub hO ⟨p, hp, rfl⟩
    rw [hthin] at h1
    exact h1
  have : Etale W.hom := W.prop
  have : IsAffine W.left := hU
  have : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian (W.hom ≫ AnP.toSpecK K n)
  have : IsNoetherian W.left := {}
  obtain ⟨f, hf0, hf⟩ := exists_hyp (etLocIrr_mvPolynomial K n) G w' hthin'
  obtain ⟨d, hd, hfd⟩ := exists_dir hn z hf0
  let φ := line K n z d
  have hNT : NoThinSec ((pull φ Λ).obj G) := noThinSec_of_hc (chartA1 K) (A1.cpt K) _ (h z d hd)
  have hpb : pbSec φ w' = 0 := by
    refine hNT _ _ ?_
    by_contra hne
    obtain ⟨q0, hq0⟩ := Set.nonempty_iff_ne_empty.2 hne
    have : Etale ((etPull φ).obj W).hom := ((etPull φ).obj W).prop
    have hO := ((etPull φ).obj W).hom.isOpenMap _ (isOpen_interior (s := Cech.supp _ (pbSec φ w')))
    let η : A1 K := (⊥ : PrimeSpectrum (Polynomial K))
    have hη : η ∈ ((etPull φ).obj W).hom '' interior (Cech.supp _ (pbSec φ w')) :=
      Specializes.mem_open ((PrimeSpectrum.le_iff_specializes _ _).1 bot_le) hO ⟨q0, hq0, rfl⟩
    obtain ⟨q, hq, hqη⟩ := hη
    have hp := supp_pbSec_subset φ G w' q (interior_subset hq)
    have hf' := hf _ hp
    have hcond : W.hom (pullback.fst W.hom φ q) = φ (pullback.snd W.hom φ q) := by
      show (pullback.fst W.hom φ ≫ W.hom) q = (pullback.snd W.hom φ ≫ φ) q
      rw [pullback.condition]
    have hsnd : pullback.snd W.hom φ q = η := hqη
    rw [hcond, hsnd, mem_line_of_bot_iff z d η rfl] at hf'
    exact hfd hf'
  have hφ0 : φ (A1o K) = W.hom v' := by
    refine PrimeSpectrum.ext (Ideal.ext fun g => ?_)
    rw [mem_line_A1o_iff, hWv, hz]
  exact not_mem_supp_of_pbSec (A1.toSpecK K) (AnP.toSpecK K n) φ (line_toSpecK z d) G w' hpb (A1o K)
    isClosed_A1o (by rw [hφ0, hWv]; exact hxc) v' hφ0.symm hv's

/-- **LISSE-SURF** (R27 (4), `n = 2`): on `A^n_K` (`n > 0`), a sheaf with `H^0_c(A¹, φ^* G) = 0` on every
parametrised line whose closed stalks are free and finite of one cardinality `N` is lisse. -/
theorem isLisse_of_lines [Finite Λ] (hn : 0 < n) (G : EtSh Λ (AnP K n))
    (h : ∀ z d : Fin n → K, d ≠ 0 → HcZero (A1.cpt K) ((pull (line K n z d) Λ).obj G)) (N : ℕ)
    (hfree : ∀ y : AnP K n, IsClosed ({y} : Set (AnP K n)) →
      Module.Free Λ (((geomPtAt y).stalkF Λ).obj G) ∧ Module.Finite Λ (((geomPtAt y).stalkF Λ).obj G))
    (hc : ∀ y : AnP K n, IsClosed ({y} : Set (AnP K n)) → Nat.card (((geomPtAt y).stalkF Λ).obj G) = N) :
    IsLisse Λ G :=
  isLisse_of_pure (AnP.toSpecK K n) G
    (ePure_of_noThinSec G (noThinSec_of_lines hn G h) (etLocIrr_mvPolynomial K n)) N hfree hc

end RamanujanPetersson.EtFinite

end

end


