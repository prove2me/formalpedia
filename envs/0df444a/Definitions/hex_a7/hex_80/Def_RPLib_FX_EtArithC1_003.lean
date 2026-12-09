-- Prove2me | Definitions.hex_a7.hex_80.Def_RPLib_FX_EtArithC1_003
-- name    : RPLib_FX_EtArithC1_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:11:37.578427+00:00
-- url     : https://prove2.me/theorems/a780fc25-4a84-5b41-b018-2dc8f5912743
-- title:
--   Degree-0 compactly supported cohomology of lisse sheaves on punctured lines, library file 003
-- statement:
--   File 003 of the library for degree-0 compactly supported cohomology of lisse sheaves on punctured lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
--   * `S4.Def_RP_EtCompact_PPRes`: S4-EtCompact (b3d): the residue ring of `𝔓` over a closed point is the image of `A`
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--   * `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_EtCompact_BdHc`: S4-EtCompact, E6d (O9c-1/2): compact supports on opens of `P¹` and the boundary stalks
--   * `S4.Def_RP_EtCompact_RelBd`: S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2
--   * `S4.Def_RP_EtCompact_RelVb`: S4-EtCompact, O9c assembly A7b (RelVb): specialization of global sections
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_EtPi1Punct_ChG`: S4-EtPi1Punct (b): the chart base map `iotaP1` from a commutative square; `U = A¹ ∖ V(G)` at finite points
--   * `S4.Def_RP_EtPi1Punct_InstG`: S4-EtPi1Punct (a): the hypotheses of `cmp` for `A' = k[T]_g`, `AK = K[T]_g`, `F = Fg k g`
--   * `S4.Def_RP_EtPi1Punct_HypA`: S4-EtPi1Punct (b): the punctures of `U = A¹_K ∖ V(g)` and their charts
--   * `S4.Def_RP_EtPi1Punct_BdU`: S4-EtPi1Punct (c): the boundary of `jA K G` is `S = {∞} ∪ Z(g)`
--
--   **Formalization note.** One file of a library formalizing compactly supported étale cohomology of sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) on open subschemes $U$ of the projective line $\mathbb P^1_k$ over an algebraically closed field: the compactification `P1.cptOf j` ($U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$), $H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G)$, the comparison of $H^0_c$ with $H^0(\mathbb P^1_k, j_* G)$ and the boundary map to the points of $\mathbb P^1_k \setminus U$, and the description of $H^0$ of a lisse sheaf through the étale fundamental group, leading to `hc_zero_A1` ($H^0_c(\mathbb A^1_k, G) = 0$) and `hc_zero_U` ($H^0_c(U, G) = 0$ for $U = \mathbb A^1_K \setminus Z(g)$) for lisse $G$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_b5.hex_e5.Def_RPLib_FX_EtArithB1_005
import Definitions.hex_4b.hex_d6.Def_RPLib_FX_EtArithP_005

/-!
# Degree-0 compactly supported cohomology of lisse sheaves on the affine line and on punctured lines, library file 003

Declarations of the formalization of H^0_c(U, G) = 0 for lisse étale sheaves G of Λ-modules on U = A^1
and on U = A^1 minus the zeros of a polynomial over an algebraically closed field, computed with the
compactification U ⊆ P^1 → Spec k: comparison of H^0_c with H^0(P^1, j_* G), the boundary map to the points
at infinity and the fundamental-group description of H^0 of a lisse sheaf (hc_zero_A1, hc_zero_U), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
* `S4.Def_RP_EtCompact_PPRes`: S4-EtCompact (b3d): the residue ring of `𝔓` over a closed point is the image of `A`
* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
* `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_EtCompact_BdHc`: S4-EtCompact, E6d (O9c-1/2): compact supports on opens of `P¹` and the boundary stalks
* `S4.Def_RP_EtCompact_RelBd`: S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2
* `S4.Def_RP_EtCompact_RelVb`: S4-EtCompact, O9c assembly A7b (RelVb): specialization of global sections
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_EtPi1Punct_ChG`: S4-EtPi1Punct (b): the chart base map `iotaP1` from a commutative square; `U = A¹ ∖ V(G)` at finite points
* `S4.Def_RP_EtPi1Punct_InstG`: S4-EtPi1Punct (a): the hypotheses of `cmp` for `A' = k[T]_g`, `AK = K[T]_g`, `F = Fg k g`
* `S4.Def_RP_EtPi1Punct_HypA`: S4-EtPi1Punct (b): the punctures of `U = A¹_K ∖ V(g)` and their charts
* `S4.Def_RP_EtPi1Punct_BdU`: S4-EtPi1Punct (c): the boundary of `jA K G` is `S = {∞} ∪ Z(g)`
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

/-- The counit `j_! j^* j_* G ⟶ j_* G`. -/
abbrev cnt (G : EtSh Λ U) : (lsh j Λ).obj ((res j Λ).obj ((push j Λ).obj G)) ⟶ (push j Λ).obj G :=
  (lshAdj j Λ).counit.app ((push j Λ).obj G)

/-- The boundary sheaf `Q = coker (j_! G ⟶ j_* G)`. -/
abbrev bdQ (G : EtSh Λ U) : EtSh Λ X := cokernel (cnt j G)

/-- The boundary short complex `j_! j^* j_* G ⟶ j_* G ⟶ Q`. -/
abbrev bdSC (G : EtSh Λ U) : ShortComplex (EtSh Λ X) := Cech.cokSC (cnt j G)

/-- `j_! G ≅ j_! j^* j_* G`. -/
def lshIso (G : EtSh Λ U) : (lsh j Λ).obj G ≅ (lsh j Λ).obj ((res j Λ).obj ((push j Λ).obj G)) :=
  (lsh j Λ).mapIso ((asIso (resAdj j Λ).counit).app G).symm

/-- The comparison `H^n(X, j_! G) → H^n(X, j_* G)`. -/
def cmp (G : EtSh Λ U) (n : ℕ) : H Λ ((lsh j Λ).obj G) n →+ H Λ ((push j Λ).obj G) n :=
  (Hmap Λ (bdSC j G).f n).comp (Hiso Λ (lshIso j G) n).toAddMonoidHom

/-- The map `H^n(X, j_* G) → H^n(X, Q)`. -/
abbrev toQ (G : EtSh Λ U) (n : ℕ) : H Λ ((push j Λ).obj G) n →+ H Λ (bdQ j G) n := Hmap Λ (bdSC j G).g n

end RamanujanPetersson.EtCompact.BdSeq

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

section Pt

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

/-- Transport of stalks along an equality of points is natural. -/
theorem eqToHom_stalk_natural {F F' : EtSh Λ X} (φ : F ⟶ F') {x y : X} (h : x = y) :
    eqToHom (congrArg (stalk Λ F) h) ≫ ((geomPtAt y).stalkF Λ).map φ =
      ((geomPtAt x).stalkF Λ).map φ ≫ eqToHom (congrArg (stalk Λ F') h) := by
  subst h
  simp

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

end BC

section P1

end P1

end RamanujanPetersson.EtCompact.SpNat

end

end

-- ===== S4.Def_RP_EtCompact_SpPr =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`

`SpNat.spHom` restricts along the chart with `StkTr.resStkIso` (built from `pullIsoRes`, a `leftAdjointUniq`, with no
germ formula). **`spHom' j s hs G`** does that step with `GalTr.resTrIso` (germ formulas in `GGerm`) instead:
* `thetaIso j s G` (an automorphism-type iso of `(j_* G)_s̄`) and **`spHom'_eq : spHom' G = θ.hom ≫ spHom G`**;
* `paste5`, **`spHom'_natural`**;
* **`stalkEquivInert' K j s G hG hs : (j_* G)_s̄ ≃ₗ M^{I_s}`** with `stalkEquivInert'_val` (underlying map `spHom'`);
* `eqToHom_gg` (transport of global germs along an equality of points).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpPr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpNat RamanujanPetersson.EtCompact.GGerm

section Gen

/-- Pasting five commutative squares. -/
theorem paste5 {C : Type*} [Category C] {x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : C} {e : x0 ⟶ x1} {b : x1 ⟶ x2}
    {c : x2 ⟶ x3} {a : x3 ⟶ x4} {g : x4 ⟶ x5} {e' : y0 ⟶ y1} {b' : y1 ⟶ y2} {c' : y2 ⟶ y3} {a' : y3 ⟶ y4}
    {g' : y4 ⟶ y5} {m0 : x0 ⟶ y0} {m1 : x1 ⟶ y1} {m2 : x2 ⟶ y2} {m3 : x3 ⟶ y3} {m4 : x4 ⟶ y4} {m5 : x5 ⟶ y5}
    (h1 : m0 ≫ e' = e ≫ m1) (h2 : m1 ≫ b' = b ≫ m2) (h3 : m2 ≫ c' = c ≫ m3) (h4 : m3 ≫ a' = a ≫ m4)
    (h5 : m4 ≫ g' = g ≫ m5) :
    m0 ≫ e' ≫ b' ≫ c' ≫ a' ≫ g' = (e ≫ b ≫ c ≫ a ≫ g) ≫ m5 := by
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h5]

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- Transport of global germs along an equality of points. -/
theorem eqToHom_gg (P : EtSh Λ X) {x y : X} (h : x = y) (z : P.obj.obj (op (etId X))) :
    (eqToHom (congrArg (stalk Λ P) h)).hom (gg (geomPtAt x) P z) = gg (geomPtAt y) P z := by
  subst h
  rfl

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.SpPr

end

end

-- ===== S4.Def_RP_EtCompact_FixLift =====
section

/-!
# S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point

* `eq_smul_one_of_iso`, `unitSh_stalk_span` (every element of `(Λ_X)_x̄` is `r • 1`), `resUnit_stalk_span`
  (every element of `(j^* Λ)_η̄` is `r • γ` with `γ = resTrIso⁻¹ (1_{j η̄})`);
* **`exists_fixed_lift`**: for an epi `g : E ⟶ Λ_{P¹}` with `j^* E` lisse and any `ψ : j^* Λ_{P¹} ≅ Λ_U`, some
  `w ∈ (j^* E)_η̄` is fixed by the inertia `I_s` of a closed point `s` and maps to `1` under `(j^* g ≫ ψ)_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.FixLift

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr RamanujanPetersson.EtCompact.SpOne

section Span

variable {Λ : Type u} [CommRing Λ]

theorem eq_smul_one_of_iso {M : ModuleCat.{u} Λ} (e : M ≅ ModuleCat.of Λ Λ) (y : M) :
    y = (e.hom.hom y : Λ) • e.inv.hom (1 : Λ) :=
  (congrArg (fun φ => ModuleCat.Hom.hom φ y) e.hom_inv_id).symm.trans
    ((congrArg e.inv.hom (mul_one (e.hom.hom y)).symm).trans (e.inv.hom.map_smul (e.hom.hom y) 1))

/-- Every element of `(Λ_X)_x̄` is a multiple of `1`. -/
theorem unitSh_stalk_span {X : Scheme.{u}} (x : X) (y : stalk Λ (unitSh Λ X) x) :
    ∃ r : Λ, y = r • oneStalk Λ x :=
  ⟨_, eq_smul_one_of_iso (constStalkIso Λ (geomPtAt x) (ModuleCat.of Λ Λ)) y⟩

end Span

section P1

end P1

end RamanujanPetersson.EtCompact.FixLift

end

end

-- ===== S4.Def_RP_EtCompact_RelDat =====
section

/-!
# S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation

`j : Spec A ⟶ P¹` open, `G` lisse on `Spec A`, `X₁ := j_! j^* j_* G` (the first term of the boundary sequence),
`s : Λ_{P¹} ⟶ I/X₁` (`I` the injective hull `Injective.under X₁`), `E_s := pbSES s`:

* `isIso_res_cnt`, `aIso : j^* X₁ ≅ G`; `SU`, `hSU` (`0 → G → j^* E_s → Λ_U → 0`), `hP` (lisse), `hR`;
* `lift` (`w`, a lift of `1` at `η̄`), `eps` (a lift of `1` at a boundary point `b`), `vS` (`ψ⁻¹ 1 = v • γ`),
  `wb` (`w'_b := v • sp_b (unit_b ε_b)`), `gs_wb`, `wb_fix` (fixed by the inertia `I_b`);
* **`relD s ∈ H¹_c`**, the class of the relative data, and **`relD_eq`** (any lift `w` computes it).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr RamanujanPetersson.EtCompact.BdSeq

section Gen

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

instance isIso_res_cnt (G : EtSh Λ U) : IsIso ((res j Λ).map (cnt j G)) := by
  have h := IsIso.eq_inv_of_hom_inv_id ((lshAdj j Λ).right_triangle_components ((push j Λ).obj G))
  rw [h]
  exact IsIso.inv_isIso

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

omit [IsAlgClosed k] in
theorem psi_inv_one : (((geomPtAt (genPt A)).stalkF Λ).map (resUnitIsoOf (Λ := Λ) j).hom).hom
    ((((geomPtAt (genPt A)).stalkF Λ).map (resUnitIsoOf (Λ := Λ) j).inv).hom (oneStalk Λ (genPt A))) =
    oneStalk Λ (genPt A) :=
  congrArg (fun φ => ModuleCat.Hom.hom φ (oneStalk Λ (genPt A)))
    ((((geomPtAt (genPt A)).stalkF Λ).map_comp (resUnitIsoOf (Λ := Λ) j).inv (resUnitIsoOf (Λ := Λ) j).hom).symm.trans
      ((congrArg (((geomPtAt (genPt A)).stalkF Λ).map) (resUnitIsoOf (Λ := Λ) j).inv_hom_id).trans
        (((geomPtAt (genPt A)).stalkF Λ).map_id _)))

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_BdHc =====
section

/-!
# S4-EtCompact, E6d (O9c-1/2): compact supports on opens of `P¹` and the boundary stalks

* `bdStkIso j G x hx`: for `x ∉ U` the boundary sheaf has the stalk of `j_* G`: `Q_x̄ ≅ (j_* G)_x̄`;
* for a nonempty open `j : U ⟶ P¹` (`k = k̄`): **`P1.hcPushEquiv`**: `H^(n+2)_c(U, G) ≃ H^(n+2)(P¹, j_* G)`,
  **`P1.hc_one_surjective`** onto `H^1(P¹, j_* G)`, and **`P1.h0BdPushEquiv`**: `H^0(P¹, Q) ≃ ∏_{s ∉ U} (j_* G)_s̄`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- **Off `U` the boundary sheaf has the stalk of `j_* G`**: `Q_x̄ ≅ (j_* G)_x̄` (`j_! ` has zero stalks there). -/
def bdStkIso (G : EtSh Λ U) (x : X) (hx : x ∉ Set.range j) :
    stalk Λ (bdQ j G) x ≅ stalk Λ ((push j Λ).obj G) x :=
  PreservesCokernel.iso ((geomPtAt x).stalkF Λ) (cnt j G) ≪≫
    cokernelIsoOfEq ((lsh_stalk_isZero j Λ (geomPtAt x) (by rwa [center_geomPtAt]) _).eq_of_src _ _) ≪≫
    cokernelZeroIsoTarget

end RamanujanPetersson.EtCompact.BdSeq

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq PtSec

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_RelBd =====
section

/-!
# S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2

* `rr : j_* G ⟶ I` extends `ι` along `X₁ ↪ j_* G`; `rbar : Q ⟶ I/X₁`; `bdHom : bdSC ⟶ injPres`;
  **`bdδ_eq_cls`**: `bdδ (mk₀ q) = cls (q ≫ rbar)`;
* `isZero_res_bdQ`: `j^* Q = 0`; `gs_res_zero`;
* `g_bdStk`, `g_bdStk_apply`: `bdStkIso` inverts `(Q ← j_* G)_s̄`;
* `iota_cu`: `(j^* rr)_η̄ = ι ∘ (counit)_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr RamanujanPetersson.EtCompact.BdSeq

section Gen

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ] (G : EtSh Λ U)

/-- **`(Q ← j_* G)_s̄ ≫ bdStkIso = 𝟙`** off `U`. -/
theorem g_bdStk (x : X) (hx : x ∉ Set.range j) :
    ((geomPtAt x).stalkF Λ).map (bdSC j G).g ≫ (bdStkIso j G x hx).hom = 𝟙 _ := by
  show ((geomPtAt x).stalkF Λ).map (cokernel.π (cnt j G)) ≫ (bdStkIso j G x hx).hom = 𝟙 _
  rw [bdStkIso, Iso.trans_hom, Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom, ← Category.assoc,
    π_comp_cokernelIsoOfEq_hom, cokernelZeroIsoTarget_hom, cokernel.π_desc]

end Gen

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelVb =====
section

/-!
# S4-EtCompact, O9c assembly A7b (RelVb): specialization of global sections

* `bdStk_g_apply`, `sp_unit`, **`sp_glob`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

omit [IsAlgClosed k] [IsDomain A] in
/-- `bdStkIso` inverts `g_s̄`. -/
theorem bdStk_g_apply (x : P1 k) (hx : x ∉ Set.range j) (w : stalk Λ ((push j Λ).obj G) x) :
    (bdStkIso j G x hx).hom.hom ((((geomPtAt x).stalkF Λ).map (bdSC j G).g).hom w) = w := by
  have hinv : ((geomPtAt x).stalkF Λ).map (bdSC j G).g = (bdStkIso j G x hx).inv :=
    (Iso.comp_hom_eq_id _).1 (g_bdStk j G x hx)
  rw [hinv]
  exact congrArg (fun φ => ModuleCat.Hom.hom φ w) (bdStkIso j G x hx).inv_hom_id

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtPi1Geo_Asm2 =====
section

/-!
# S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`

**`cmpR : π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`** (`cmpA1` and `geoCongr`), `phiG = subtype ∘ cmpR`
(`= rA1`), `eTop : ⊤ ≃ₜ* π₁^geo(R_fin)`, the boundary bijection **`bdA1 : Bd (chartA1 k) ≃ BdryS`** (one point
`∞` on each side), the inertia matching **`hI_A1`** (`inertP1 FK (chartA1 k) ∞` against `I(primeA1)` along
`phiG`) and the conjugation data **`gamInf`**, **`hJ_A1`** from `I(primeA1)` to the inertia family of `bdryInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Lefschetz Polynomial CurveCoh

section GenConj

end GenConj

section Asm2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

omit [IsAlgClosed k] in
theorem infPt_notMem : P1.infPt k ∉ Set.range (chartA1 k) := fun h =>
  ((P1.mem_range_chartA1_iff k (P1.infPt k)).1 h) rfl

end Asm2

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Punct_ChG =====
section

/-!
# S4-EtPi1Punct (b): the chart base map `iotaP1` from a commutative square; `U = A¹ ∖ V(G)` at finite points

* **`iotaP1_mul_of_sq`** (generic): if `Spec α ≫ p1Chart s = Spec β ≫ j` for ring maps `α : K[X] → L`,
  `β : A → L` into a domain (`α` injective), then `α(a) β(b) = β(b')` gives `ι_s(a) · b = b'` in `κ(η_A)`;
  `fracIso_symm_iotaP1_of_sq` (the same in a fraction field `FK` of `A`).
* **`jA K G : Spec K[T]_G ⟶ P¹`** (`U = A¹ ∖ V(G)`, an open immersion); `ptA K c` (the point `T = c` of `A¹`),
  **`ptP K c = chartA1 (ptA c)`**, `p1Chart_ptP` (the chart at a finite point is `chartA1`), `p1Pt_ptP`,
  **`X_sub_C_mem_p1Pt`**;
* **`fracIso_symm_iotaP1_jA_fin`**: at `c`, `ι_c(a) = a(T)` in `FK = Frac K[T]_G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial

namespace RamanujanPetersson.EtPi1Punct

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtPi1Geo

section Sq

end Sq

section Fin

variable (K : Type) [Field K]

/-- **`U = A¹ ∖ V(G)` in `P¹`**: `Spec K[T]_G ⟶ A¹ ⟶ P¹`. -/
def jA (G : K[X]) : Spec (CommRingCat.of (Localization.Away G)) ⟶ P1 K :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (Localization.Away G))) ≫ chartA1 K

instance (G : K[X]) : IsOpenImmersion (jA K G) := by
  unfold jA
  infer_instance

/-- The closed point `T = c` of `A¹`. -/
def ptA (c : K) : A1 K := (⟨RingHom.ker (Polynomial.evalRingHom c), RingHom.ker_isPrime _⟩ : PrimeSpectrum K[X])

/-- The point `c ∈ A¹ ⊆ P¹`. -/
def ptP (c : K) : P1 K := chartA1 K (ptA K c)

end Fin

end RamanujanPetersson.EtPi1Punct

end


end

-- ===== S4.Def_RP_EtPi1Punct_InstG =====
section

/-!
# S4-EtPi1Punct (a): the hypotheses of `cmp` for `A' = k[T]_g`, `AK = K[T]_g`, `F = Fg k g`

`K` algebraic over the finite field `k`, **`AK K g = K[T]_g`** (`g` mapped to `K[X]`), `FK` any fraction field of
`AK`. Local algebras (never instances): **`algLA`** (`k[T]_g → K[T]_g`, `IsLocalization.Away.map`), `algKF`
(`K → FK`), `algLF` (`k[T]_g → FK`), **`algFF`** (`Fg k g → FK`, `IsFractionRing.lift` for `RfL.algAF`).
Facts: `algLA_algebraMap`, `injective_LA`, `tower_LFF`, `tower_LAF`, **`algFF_tMap`** (`P(T) ↦ P(T)`),
**`mem_adjoin_G`** (`FK = Fg(K)`), `hgen_G`, `isAlgebraic_G`, `hcl_G`, **`isIntegral_LA`**, `charP_Fg`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IntermediateField

namespace RamanujanPetersson.EtPi1Punct

open Lefschetz CurveCoh EtPi1Geo

/-- `K[T]_g`. -/
abbrev AK {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] (g : k[X]) : Type :=
  Localization.Away (g.map (algebraMap k K))

end RamanujanPetersson.EtPi1Punct

end


end

-- ===== S4.Def_RP_EtPi1Punct_HypA =====
section

/-!
# S4-EtPi1Punct (b): the punctures of `U = A¹_K ∖ V(g)` and their charts

For `s ∈ Option k` (`none = ∞`, `some c` a root of `g`):
* **`sK K s : P¹_K`** (`∞` or the point `c`), `cK K s` (`0` or `c`), `hcK` (`X - cK ∈ P_s`);
* `phiS K s : k[X] →+* K[X]` (`h ↦ h` or `h ↦ h(X - c)`), `eval_phiS` (`(phiS h)(cK) = h(0)`);
* the ring facts of `AK K g = K[T]_g`: `isDomain_AK`, `isIntegrallyClosed_AK`, `isNoetherianRing_AK`;
* **`chartFK hg K FK s : K[X] →+* FK`** (the chart base map `ι_s`, as in `Inert.inertP1`) and its values
  `chartFK_C`, `chartFK_some` (`ι_c(a) = a(T)`), `chartFK_none_X` (`ι_∞(u) = 1/T`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open AlgebraicGeometry Polynomial

namespace RamanujanPetersson.EtPi1Punct

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtPi1Geo

section Pt

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]

/-- **The `K`-point over `s`**: `∞` or the point `c`. -/
def sK : Option k → P1 K
  | none => P1.infPt K
  | some c => ptP K (algebraMap k K c)

end Pt

section Ring

end Ring

section Chart

end Chart

end RamanujanPetersson.EtPi1Punct

end


end

-- ===== S4.Def_RP_EtPi1Punct_BdU =====
section

/-!
# S4-EtPi1Punct (c): the boundary of `jA K G` is `S = {∞} ∪ Z(g)`

For `G = g.map (algebraMap k K)` with `g ≠ 0` split over `k`:
* `jA_apply`, **`mem_range_jA_iff`** (`x ∈ range (jA K G) ↔ x = chartA1 a` with `G ∉ a`), `ptP_injective`;
* `exists_root_of_mem` (a prime of `K[X]` containing `G` is `ker (eval c)` for a root `c` of `g`);
* **`notMem_range_jA_iff`** (`x ∉ range (jA K G) ↔ x = sK s` for some `s ∈ ptS g`), `sK_injective`;
* **`bdU : {b // b ∉ range (jA K G)} ≃ ptS g`** with `sK_bdU : sK K (bdU b) = b`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace RamanujanPetersson.EtPi1Punct

open RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC

variable (K : Type) [Field K]

theorem jA_apply (G : K[X]) (b : Spec (CommRingCat.of (Localization.Away G))) :
    jA K G b = chartA1 K (Spec.map (CommRingCat.ofHom (algebraMap K[X] (Localization.Away G))) b) := rfl

variable {k : Type} [Field k] [Algebra k K]

theorem sK_none_notMem (G : K[X]) : sK K (none : Option k) ∉ Set.range (jA K G) := by
  rintro ⟨b, hb⟩
  exact P1.infPt_not_mem_range K (Scheme.Hom.mem_opensRange.2 ⟨_, (jA_apply K G b).symm.trans hb⟩)

end RamanujanPetersson.EtPi1Punct

end


end


