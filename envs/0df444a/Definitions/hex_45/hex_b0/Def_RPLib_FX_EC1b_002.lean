-- Prove2me | Definitions.hex_45.hex_b0.Def_RPLib_FX_EC1b_002
-- name    : RPLib_FX_EC1b_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:32:55.611345+00:00
-- url     : https://prove2.me/theorems/45b0ae75-88b1-5487-8542-b412fbbfbf9c
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 002
-- statement:
--   File 002 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_SigA1`: S4-EtArith-A, part 1 (row SIGMA): `σ` on `Spec K` and on `A^1_K`
--   * `S4.Def_RP_EtArith_A_SigP1`: S4-EtArith-A, part 2 (row SIGMA): `σ` on `P^1_K = Proj K[X₀, X₁]`
--   * `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--   * `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
--   * `S4.Def_RP_EtArith_B1_SpTwB`: S4-EtArith-B1 (8) FrobW, step F2b-4b: specialization intertwines the stalk transport with `Φ_η`
--   * `S4.Def_RP_EtArith_C1_SigE`: S4-EtArith-C1, R3b (SigE): the generic-stalk comparison `Θ` for `e^*` over `σ = specAut τA`
--   * `S4.Def_RP_EtArith_C1_PsiA`: S4-EtArith-C1, R3c-1 (PsiA): the transport cells restricted to the open (generic)
--   * `S4.Def_RP_EtArith_C1_ChainS`: S4-EtArith-C1, R2c (ChainS): the arithmetic Frobenius `arithHc` on extension classes
--   * `S4.Def_RP_EtArith_A_OpenSig`: S4-EtArith-A, part 7 (row SIGMA): `σ` on `σ`-stable opens and their compactifications in `P^1`
--   * `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
--   * `S4.Def_RP_EtArith_C1_PsiK`: S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'
--   * `S4.Def_RP_EtArith_C1b_FibS`: S4-Degeneration, C1G 11/15: **the σ-twisted specialization for an ARBITRARY lift `S` of `τA`** (v3; the
--   * `S4.Def_RP_EtArith_C1b_SpPull`: S4-Degeneration, C1G 10/15: **twisted specialization for `σ^*G` without a Weil structure** (missing library
--   * `S4.Def_RP_EtArith_C1b_SpPullS`: S4-Degeneration, C1G 12/15: **twisted specialization of `σ^*G` for an arbitrary lift `S`** (v3)
--   * `S4.Def_RP_EtArith_C1b_SpTr`: S4-EtArith-C1b, (O1) spEta step: **twisted specialization in `stalkTr` form**
--   * `S4.Def_RP_EtArith_C1b_Ch`: S4-Degeneration, C1G 9/15: **the second chart `chartA1'` is `σ`-equivariant** (missing library item
--   * `S4.Def_RP_EtArith_C1b_Sq`: S4-Degeneration, C1G 4/15: **`σ` at `∞`** (task step (2); missing library items `sigP1_infPt`, `sLift`)
--   * `S4.Def_RP_EtArith_C1b_SofL`: S4-EtArith-C1b, (O1) sub-target S4b: a lift at `η̄` is `Spec S`
--   * `S4.Def_RP_EtArith_C1b_S4i`: S4-EtArith-C1b, (O1) sub-target S4b (instance): `c1gEinv S` through `genIso` is `eG`
--   * `S4.Def_RP_EtArith_C1b_Unit`: S4-EtArith-C1b: the unit of `res_j ⊣ push_j` against `e^*` (base change cell)
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_6b.hex_55.Def_RPLib_FX_EtArithC2_001
import Definitions.hex_d6.hex_fa.Def_RPLib_FX_EtArithC2_004
import Definitions.hex_d7.hex_a0.Def_RPLib_FX_EtCupA_003
import Definitions.hex_f1.hex_dd.Def_RPLib_FX_EtCupA_006

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 002

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_A_SigA1`: S4-EtArith-A, part 1 (row SIGMA): `σ` on `Spec K` and on `A^1_K`
* `S4.Def_RP_EtArith_A_SigP1`: S4-EtArith-A, part 2 (row SIGMA): `σ` on `P^1_K = Proj K[X₀, X₁]`
* `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
* `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
* `S4.Def_RP_EtArith_B1_SpTwB`: S4-EtArith-B1 (8) FrobW, step F2b-4b: specialization intertwines the stalk transport with `Φ_η`
* `S4.Def_RP_EtArith_C1_SigE`: S4-EtArith-C1, R3b (SigE): the generic-stalk comparison `Θ` for `e^*` over `σ = specAut τA`
* `S4.Def_RP_EtArith_C1_PsiA`: S4-EtArith-C1, R3c-1 (PsiA): the transport cells restricted to the open (generic)
* `S4.Def_RP_EtArith_C1_ChainS`: S4-EtArith-C1, R2c (ChainS): the arithmetic Frobenius `arithHc` on extension classes
* `S4.Def_RP_EtArith_A_OpenSig`: S4-EtArith-A, part 7 (row SIGMA): `σ` on `σ`-stable opens and their compactifications in `P^1`
* `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
* `S4.Def_RP_EtArith_C1_PsiK`: S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'
* `S4.Def_RP_EtArith_C1b_FibS`: S4-Degeneration, C1G 11/15: **the σ-twisted specialization for an ARBITRARY lift `S` of `τA`** (v3; the
* `S4.Def_RP_EtArith_C1b_SpPull`: S4-Degeneration, C1G 10/15: **twisted specialization for `σ^*G` without a Weil structure** (missing library
* `S4.Def_RP_EtArith_C1b_SpPullS`: S4-Degeneration, C1G 12/15: **twisted specialization of `σ^*G` for an arbitrary lift `S`** (v3)
* `S4.Def_RP_EtArith_C1b_SpTr`: S4-EtArith-C1b, (O1) spEta step: **twisted specialization in `stalkTr` form**
* `S4.Def_RP_EtArith_C1b_Ch`: S4-Degeneration, C1G 9/15: **the second chart `chartA1'` is `σ`-equivariant** (missing library item
* `S4.Def_RP_EtArith_C1b_Sq`: S4-Degeneration, C1G 4/15: **`σ` at `∞`** (task step (2); missing library items `sigP1_infPt`, `sLift`)
* `S4.Def_RP_EtArith_C1b_SofL`: S4-EtArith-C1b, (O1) sub-target S4b: a lift at `η̄` is `Spec S`
* `S4.Def_RP_EtArith_C1b_S4i`: S4-EtArith-C1b, (O1) sub-target S4b (instance): `c1gEinv S` through `genIso` is `eG`
* `S4.Def_RP_EtArith_C1b_Unit`: S4-EtArith-C1b: the unit of `res_j ⊣ push_j` against `e^*` (base change cell)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_A_SigA1 =====
section

/-!
# S4-EtArith-A, part 1 (row SIGMA): `σ` on `Spec K` and on `A^1_K`

For a ring automorphism `τ` of `K` (in the application the `q`-power Frobenius `frobK`, an automorphism
when `K` is perfect, e.g. algebraic over `F_q` and algebraically closed):
* `specAut τ : Spec R ≅ Spec R`, with `hom = Spec.map τ`;
* `sigK τ` on `Spec K` and `sigA1 τ` on `A^1_K = Spec K[t]` (coefficientwise `τ`);
* `sigA1_toSpecK`: `σ_{A^1}` covers `σ_K`: `σ_{A^1} ≫ π = π ≫ σ_K`.
No base-change presentation is used: `σ` is built directly on the lib model `A1 K`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtCompact

universe u

/-- `Spec` of a ring automorphism, as a scheme automorphism (`hom = Spec.map τ`). -/
def specAut {R : Type u} [CommRing R] (τ : R ≃+* R) :
    Spec (CommRingCat.of R) ≅ Spec (CommRingCat.of R) :=
  Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso τ).op

theorem specAut_hom {R : Type u} [CommRing R] (τ : R ≃+* R) :
    (specAut τ).hom = Spec.map (CommRingCat.ofHom (τ : R →+* R)) := rfl

theorem specAut_inv {R : Type u} [CommRing R] (τ : R ≃+* R) :
    (specAut τ).inv = Spec.map (CommRingCat.ofHom (τ.symm : R →+* R)) := rfl

variable {K : Type u} [Field K] (τ : K ≃+* K)

/-- **`σ_K := Spec τ` on `Spec K`.** -/
abbrev sigK : Spec (CommRingCat.of K) ≅ Spec (CommRingCat.of K) := specAut τ

/-- **`σ` on `A^1_K = Spec K[t]`** (coefficientwise `τ`). -/
abbrev sigA1 : A1 K ≅ A1 K := specAut (Polynomial.mapEquiv τ)

section Frob

end Frob

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_SigP1 =====
section

/-!
# S4-EtArith-A, part 2 (row SIGMA): `σ` on `P^1_K = Proj K[X₀, X₁]`

* generic: `zeroHom g` (degree-0 part of a graded ring hom), `irrelevant_le_map_of_leftInverse`,
  `projMap_toSpecZero` (`Proj.map g ≫ toSpecZero = toSpecZero ≫ Spec (g₀)`), `awayι_comp_map'`, `map_awayMk`;
* `gradedMap τ` (coefficientwise `τ` on `K[X₀, X₁]`), **`sigP1 τ : P1 K ≅ P1 K`** (`Proj.map`),
  `sigP1_toSpecK` (covers `σ_K`) and `chartA1_sigP1` (`chartA1 ≫ σ_{P^1} = σ_{A^1} ≫ chartA1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtCompact

universe u

section ProjGen

variable {A B σA σB : Type u} [CommRing A] [SetLike σA A] [AddSubgroupClass σA A]
  [CommRing B] [SetLike σB B] [AddSubgroupClass σB B]
  {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]

/-- The degree-0 part `𝒜₀ →+* ℬ₀` of a graded ring hom. -/
def zeroHom (g : 𝒜 →+*ᵍ ℬ) : 𝒜 0 →+* ℬ 0 where
  toFun x := ⟨g x, g.map_mem x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem zeroHom_val (g : 𝒜 →+*ᵍ ℬ) (x : 𝒜 0) : (zeroHom g x : B) = g x := rfl

/-- A graded map with a graded right inverse satisfies the hypothesis of `Proj.map`. -/
theorem irrelevant_le_map_of_leftInverse (g : 𝒜 →+*ᵍ ℬ) (g' : ℬ →+*ᵍ 𝒜) (h : ∀ x, g (g' x) = x) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g := by
  refine (HomogeneousIdeal.irrelevant_le _).2 fun i hi x hx => ?_
  change x ∈ ((HomogeneousIdeal.irrelevant 𝒜).map g).toIdeal
  rw [HomogeneousIdeal.toIdeal_map, ← h x]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ hi (g'.map_mem hx))

theorem projMap_congr {g g' : 𝒜 →+*ᵍ ℬ} (e : g = g')
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    (hg' : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g') :
    Proj.map g hg = Proj.map g' hg' := by
  subst e; rfl

theorem awayMap_fromZero (g : 𝒜 →+*ᵍ ℬ) (x : A) (a : 𝒜 0) :
    HomogeneousLocalization.Away.map g x (fromZeroRingHom 𝒜 (Submonoid.powers x) a) =
      fromZeroRingHom ℬ (Submonoid.powers (g x)) (zeroHom g a) := by
  apply HomogeneousLocalization.val_injective
  change HomogeneousLocalization.val (HomogeneousLocalization.mk _) =
    HomogeneousLocalization.val (HomogeneousLocalization.mk _)
  simp only [HomogeneousLocalization.val_mk]
  congr 1
  first | rfl | (ext; simp)

/-- **`Proj.map g` lies over `Spec (g₀)`.** -/
theorem projMap_toSpecZero (g : 𝒜 →+*ᵍ ℬ)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g) :
    Proj.map g hg ≫ Proj.toSpecZero 𝒜 =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (zeroHom g)) := by
  refine (Proj.mapAffineOpenCover g hg).openCover.hom_ext _ _ fun s ↦ ?_
  obtain ⟨i, x, hx⟩ := s
  change Proj.awayι ℬ (g x) (g.2 hx) i.pos ≫ _ = Proj.awayι ℬ (g x) (g.2 hx) i.pos ≫ _
  rw [Proj.awayι_comp_map_assoc g hg i.pos x hx, Proj.awayι_toSpecZero, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  exact awayMap_fromZero g x a

/-- `awayι_comp_map` with the image element given up to equality. -/
theorem awayι_comp_map' (g : 𝒜 →+*ᵍ ℬ)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g) {i : ℕ} (hi : 0 < i)
    (s : A) (hs : s ∈ 𝒜 i) (s' : B) (e : g s = s') (hs' : s' ∈ ℬ i)
    (hc : Submonoid.powers s ≤ (Submonoid.powers s').comap g) :
    Proj.awayι ℬ s' hs' hi ≫ Proj.map g hg =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map g hc)) ≫ Proj.awayι 𝒜 s hs hi := by
  subst e
  exact Proj.awayι_comp_map g hg hi s hs

theorem map_awayMk (g : 𝒜 →+*ᵍ ℬ) {d : ℕ} (s : A) (hs : s ∈ 𝒜 d) (s' : B) (e : g s = s')
    (hs' : s' ∈ ℬ d) (hc : Submonoid.powers s ≤ (Submonoid.powers s').comap g) (n : ℕ) (a : A)
    (ha : a ∈ 𝒜 (n • d)) :
    HomogeneousLocalization.map g hc (Away.mk 𝒜 hs n a ha) = Away.mk ℬ hs' n (g a) (g.map_mem ha) := by
  subst e
  exact Away.map_mk g s hs n a ha

end ProjGen

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] (τ : K ≃+* K)

/-- Coefficientwise `τ` on `K[X₀, X₁]`, a graded ring map. -/
def gradedMap : homogeneousSubmodule (Fin 2) K →+*ᵍ homogeneousSubmodule (Fin 2) K where
  toRingHom := MvPolynomial.map (τ : K →+* K)
  map_mem {_ _} hx :=
    (mem_homogeneousSubmodule _ _).2 (((mem_homogeneousSubmodule _ _).1 hx).map _)

theorem gradedMap_apply (x : MvPolynomial (Fin 2) K) :
    gradedMap τ x = MvPolynomial.map (τ : K →+* K) x := rfl

theorem gradedMap_gradedMap (τ' : K ≃+* K) (h : ∀ c, τ (τ' c) = c) (x : MvPolynomial (Fin 2) K) :
    gradedMap τ (gradedMap τ' x) = x := by
  rw [gradedMap_apply, gradedMap_apply, MvPolynomial.map_map]
  have hc : (τ : K →+* K).comp (τ' : K →+* K) = RingHom.id K := RingHom.ext h
  rw [hc, MvPolynomial.map_id]

theorem hGradedMap : HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin 2) K) ≤
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin 2) K)).map (gradedMap τ) :=
  irrelevant_le_map_of_leftInverse _ (gradedMap τ.symm)
    (gradedMap_gradedMap τ τ.symm (fun c => τ.apply_symm_apply c))

theorem gradedMap_comp (τ' : K ≃+* K) (h : ∀ c, τ (τ' c) = c) :
    (gradedMap τ).comp (gradedMap τ') = GradedRingHom.id _ := by
  exact GradedRingHom.ext fun x => gradedMap_gradedMap τ τ' h x

/-- **`σ` on `P^1_K`**: `Proj.map` of coefficientwise `τ`. -/
def sigP1 : P1 K ≅ P1 K where
  hom := Proj.map (gradedMap τ) (hGradedMap τ)
  inv := Proj.map (gradedMap τ.symm) (hGradedMap τ.symm)
  hom_inv_id := by
    rw [← Proj.map_comp, projMap_congr (gradedMap_comp τ τ.symm (fun c => τ.apply_symm_apply c))
      _ (by simp), Proj.map_id]
  inv_hom_id := by
    rw [← Proj.map_comp, projMap_congr (gradedMap_comp τ.symm τ (fun c => τ.symm_apply_apply c))
      _ (by simp), Proj.map_id]

theorem sigP1_hom : (sigP1 τ).hom = Proj.map (gradedMap τ) (hGradedMap τ) := rfl

/-- **`σ_{P^1}` covers `σ_K`.** -/
theorem sigP1_toSpecK : (sigP1 τ).hom ≫ P1.toSpecK K = P1.toSpecK K ≫ (sigK τ).hom := by
  rw [sigP1_hom, P1.toSpecK, ← Category.assoc, projMap_toSpecZero, Category.assoc, Category.assoc,
    specAut_hom, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  ext c : 2
  apply Subtype.ext
  change MvPolynomial.map (τ : K →+* K) (MvPolynomial.C c) = MvPolynomial.C (τ c)
  exact MvPolynomial.map_C _ _

/-- Dehomogenization commutes with coefficientwise `τ`. -/
theorem dehom_map (a : MvPolynomial (Fin 2) K) :
    dehom (MvPolynomial.map (τ : K →+* K) a) = Polynomial.map (τ : K →+* K) (dehom a) := by
  have h : ((dehom : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K) : MvPolynomial (Fin 2) K →+* Polynomial K).comp
      (MvPolynomial.map (τ : K →+* K)) =
      (Polynomial.mapRingHom (τ : K →+* K)).comp
        ((dehom : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K) : MvPolynomial (Fin 2) K →+* Polynomial K) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [dehom]
    · intro i
      fin_cases i <;> simp [dehom]
  exact congrArg (fun φ : MvPolynomial (Fin 2) K →+* Polynomial K => φ a) h

theorem gradedMap_X0 : gradedMap τ (X 0 : MvPolynomial (Fin 2) K) = X 0 := by
  rw [gradedMap_apply, MvPolynomial.map_X]

theorem hcX0 : Submonoid.powers (X 0 : MvPolynomial (Fin 2) K) ≤
    (Submonoid.powers (X 0 : MvPolynomial (Fin 2) K)).comap (gradedMap τ) :=
  Submonoid.powers_le.2 (by rw [Submonoid.mem_comap, gradedMap_X0]; exact Submonoid.mem_powers _)

/-- **The chart is `σ`-equivariant**: `chartA1 ≫ σ_{P^1} = σ_{A^1} ≫ chartA1`. -/
theorem chartA1_sigP1 : chartA1 K ≫ (sigP1 τ).hom = (sigA1 τ).hom ≫ chartA1 K := by
  rw [chartA1, P1.chart0, Category.assoc, sigP1_hom,
    awayι_comp_map' (gradedMap τ) (hGradedMap τ) one_pos (X 0) (P1.X_mem K 0) (X 0) (gradedMap_X0 τ)
      (P1.X_mem K 0) (hcX0 τ), ← Category.assoc, ← Spec.map_comp, specAut_hom, ← Category.assoc,
    ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (homogeneousSubmodule (Fin 2) K) (P1.X_mem K 0) x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  change awayDehom (HomogeneousLocalization.map (gradedMap τ) (hcX0 τ) _) =
    Polynomial.map (τ : K →+* K) (awayDehom _)
  rw [map_awayMk (gradedMap τ) (X 0) (P1.X_mem K 0) (X 0) (gradedMap_X0 τ) (P1.X_mem K 0) (hcX0 τ),
    awayDehom_mk, awayDehom_mk, gradedMap_apply, dehom_map]

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_B1_FibSig =====
section

/-!
# S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`

`A` a domain with fraction field `K`, `τA : A ≃+* A`, `σ = specAut τA` on `Spec A`, `τK` the extension of `τA` to
`K` (`hτ`), `s : K_U ≃+* K_U` semilinear over `τK` (e.g. `σ̃ = sigT φ` of PI1-SIGMA (i)), `s̃ = sLift` its extension
to `Ω = κ(η)^sep`. Then `Spec s̃` is an isomorphism of geometric points `η̄ ≅ σ ∘ η̄` (`sigSp_comp`), and
* **`eG G : (σ^*G)_η̄ ≅ G_η̄`** (`pullStalkIso` then `stalkMor` along `Spec s̃⁻¹`), natural in `G` (`eG_natural`);
* **`galRep_eG`**: `eG (g · v) = (s̃⁻¹ g s̃) · eG v` for `g ∈ Gal(η)`;
* **`fibRep_eG`** (PI1-SIGMA (ii)): `eG (fibRep (σ^*G) h v) = fibRep G (s⁻¹ h s) (eG v)` for `h ∈ π₁(Spec A)`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open AlgebraicGeometry CategoryTheory EtSheaves EtSheaves.GenBr

noncomputable section

section Pt

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

variable (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))

/-- The geometric point `σ ∘ η̄`. -/
abbrev sigPt : GeomPt (Spec (CommRingCat.of A)) := (geomPtAt (genPt A)).map (EtArithA.specAut τA).hom

include hτ in
/-- **`Spec s̃ : η̄ ⟶ σ ∘ η̄`** over `Spec A`. -/
theorem sigSp_comp : sigSp A K s τK hs ≫ (geomPtAt (genPt A)).pt = (sigPt A τA).pt := by
  show _ = (geomPtAt (genPt A)).pt ≫ (EtArithA.specAut τA).hom
  rw [← specMap_iotaG, EtArithA.specAut_hom]
  exact sigSp_comp_aux A K τA s τK hs hτ

include hτ in
theorem sigSpInv_comp : sigSpInv A K s τK hs ≫ (sigPt A τA).pt = (geomPtAt (genPt A)).pt := by
  have h := congrArg (fun p => sigSpInv A K s τK hs ≫ p) (sigSp_comp A K τA s τK hs hτ)
  refine h.symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun p => p ≫ (geomPtAt (genPt A)).pt) (sigSpInv_sigSp A K s τK hs)).trans ?_
  exact Category.id_comp _

variable (Λ : Type) [CommRing Λ]

/-- **The stalk functors at `σ ∘ η̄` and `η̄` are isomorphic** (along `Spec s̃`). -/
def stkIso : (sigPt A τA).stalkF Λ ≅ (geomPtAt (genPt A)).stalkF Λ where
  hom := EtPBC.C1.stalkMor (sigPt A τA) (geomPtAt (genPt A)) (sigSpInv A K s τK hs)
    (sigSpInv_comp A K τA s τK hs hτ) Λ
  inv := EtPBC.C1.stalkMor (geomPtAt (genPt A)) (sigPt A τA) (sigSp A K s τK hs)
    (sigSp_comp A K τA s τK hs hτ) Λ
  hom_inv_id :=
    (EtArithP.stalkMor_comp (sigPt A τA) (geomPtAt (genPt A)) (sigPt A τA) Λ (sigSpInv A K s τK hs)
      (sigSpInv_comp A K τA s τK hs hτ) (sigSp A K s τK hs) (sigSp_comp A K τA s τK hs hτ)).trans
      ((EtArithP.stalkMor_congr (sigPt A τA) (sigPt A τA) Λ (sigSp_sigSpInv A K s τK hs) _
        (Category.id_comp _)).trans (EtArithP.stalkMor_id (sigPt A τA) Λ))
  inv_hom_id :=
    (EtArithP.stalkMor_comp (geomPtAt (genPt A)) (sigPt A τA) (geomPtAt (genPt A)) Λ (sigSp A K s τK hs)
      (sigSp_comp A K τA s τK hs hτ) (sigSpInv A K s τK hs) (sigSpInv_comp A K τA s τK hs hτ)).trans
      ((EtArithP.stalkMor_congr (geomPtAt (genPt A)) (geomPtAt (genPt A)) Λ (sigSpInv_sigSp A K s τK hs) _
        (Category.id_comp _)).trans (EtArithP.stalkMor_id (geomPtAt (genPt A)) Λ))

/-- `stkIso` intertwines the actions of `g` and `s̃⁻¹ g s̃`. -/
theorem stalkAut_stkIso (g : Gal (genPt A)) :
    (sigPt A τA).stalkAut Λ (galSpec (genPt A) g)
        (EtLpsi.map_aut (EtArithA.specAut τA).hom (geomPtAt (genPt A)) (galSpec_comp (genPt A) g)) ≫
      (stkIso A K τA s τK hs hτ Λ).hom =
      (stkIso A K τA s τK hs hτ Λ).hom ≫ (geomPtAt (genPt A)).stalkAut Λ
        (galSpec (genPt A) ((adGal A K s τK hs).symm g)) (galSpec_comp (genPt A) _) := by
  exact (EtArithP.stalkMor_comp (sigPt A τA) (sigPt A τA) (geomPtAt (genPt A)) Λ (galSpec (genPt A) g)
      (EtLpsi.map_aut (EtArithA.specAut τA).hom (geomPtAt (genPt A)) (galSpec_comp (genPt A) g))
      (sigSpInv A K s τK hs) (sigSpInv_comp A K τA s τK hs hτ)).trans
    ((EtArithP.stalkMor_congr (sigPt A τA) (geomPtAt (genPt A)) Λ (sigSpInv_galSpec A K s τK hs g) _ _).trans
      (EtArithP.stalkMor_comp (sigPt A τA) (geomPtAt (genPt A)) (geomPtAt (genPt A)) Λ (sigSpInv A K s τK hs)
        (sigSpInv_comp A K τA s τK hs hτ) (galSpec (genPt A) ((adGal A K s τK hs).symm g))
        (galSpec_comp (genPt A) _)).symm)

/-- `σ^* ⋙ (-)_η̄ ≅ (-)_η̄`. -/
def eNat : pull (EtArithA.specAut τA).hom Λ ⋙ (geomPtAt (genPt A)).stalkF Λ ≅ (geomPtAt (genPt A)).stalkF Λ :=
  pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt (genPt A)) ≪≫ stkIso A K τA s τK hs hτ Λ

/-- **`eG : (σ^*G)_η̄ ≅ G_η̄`**. -/
def eG (G : EtSh Λ (Spec (CommRingCat.of A))) :
    stalk Λ ((pull (EtArithA.specAut τA).hom Λ).obj G) (genPt A) ≅ stalk Λ G (genPt A) :=
  (eNat A K τA s τK hs hτ Λ).app G

theorem eG_hom (G : EtSh Λ (Spec (CommRingCat.of A))) :
    (eG A K τA s τK hs hτ Λ G).hom =
      (pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt (genPt A))).hom.app G ≫
        (stkIso A K τA s τK hs hτ Λ).hom.app G := rfl

/-- `eG` is natural in `G`. -/
theorem eG_natural {G G' : EtSh Λ (Spec (CommRingCat.of A))} (a : G ⟶ G') :
    ((geomPtAt (genPt A)).stalkF Λ).map ((pull (EtArithA.specAut τA).hom Λ).map a) ≫
        (eG A K τA s τK hs hτ Λ G').hom =
      (eG A K τA s τK hs hτ Λ G).hom ≫ ((geomPtAt (genPt A)).stalkF Λ).map a :=
  (eNat A K τA s τK hs hτ Λ).hom.naturality a

end Pt

section Fib

end Fib

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_SpTwA =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres

For `τA : A ≃+* A` with Frobenius lift `s̃` (FibSig's `sLift`) and closed points `t₁, t₂` with a `τA`-semilinear
`θ : Ω_{t₁} → Ω_{t₂}` (so `σ(t̄₂) = t̄₁ ∘ Spec θ`, `σ = Spec τA`):
* `tauS`: the transport of `s̃⁻¹` to `Ω_genS` (`tauS_alg`: `τA⁻¹`-semilinear);
* `spEta_left`: the lift of a specialized fibre point is `Spec(sepE⁻¹) ≫ genL`;
* **`fib_tw`**: there is `g ∈ Gal(η)` with `sp_{t₂}(σ^*(θ ≫ a)) = σ^*(s̃ ≫ g ≫ sp_{t₁} a)` for every fibre point `a`
  of every étale `W` (the fibre form of `sp_{t₂} ∘ T = Φ_η ∘ g ∘ sp_{t₁}`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

section Tau

end Tau

section Conj

end Conj

section Pts

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

variable (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (t₁ t₂ : Spec (CommRingCat.of A)) (ht₁ : IsClosed ({t₁} : Set (Spec (CommRingCat.of A))))
  (ht₂ : IsClosed ({t₂} : Set (Spec (CommRingCat.of A)))) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τA r))

include hθ in
/-- `Spec θ ≫ t̄₁ = σ ∘ t̄₂`. -/
theorem thS_w : Spec.map (CommRingCat.ofHom θ) ≫ (geomPtAt t₁).pt =
    ((geomPtAt t₂).map (EtArithA.specAut τA).hom).pt := by
  change _ = (geomPtAt t₂).pt ≫ Spec.map (CommRingCat.ofHom (τA : A →+* A))
  have e : chi t₁ ≫ CommRingCat.ofHom θ = CommRingCat.ofHom (τA : A →+* A) ≫ chi t₂ :=
    CommRingCat.hom_ext (RingHom.ext fun r => hθ r)
  exact (congrArg (_ ≫ ·) (Spec.map_preimage (geomPtAt t₁).pt).symm).trans ((Spec.map_comp _ _).symm.trans
    ((congrArg Spec.map e).trans ((Spec.map_comp _ _).trans
      (congrArg (· ≫ _) (Spec.map_preimage (geomPtAt t₂).pt)))))

end Pts

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_Phi =====
section

/-!
# S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`

FibSig's setting (`σ = specAut τA` on `Spec A`, `s` semilinear over `τK`, `eG : (σ^*G)_η̄ ≅ G_η̄`), and a lisse
sheaf `G` with a Weil structure `φG : σ^*G ≅ G` (the fields of EtArith-A's `WeilSh`):
* **`phiIso` / `PhiU`**: `Φ_η := φ_η̄ ∘ e_G⁻¹ ∈ GL(G_η̄)`; `rhoU = ρ_geo` (`fibRep`) with values in `GL(G_η̄)`;
* **`phi_fibRep`**: `Φ_η ρ_geo(g) = ρ_geo(s g s⁻¹) Φ_η`, i.e. `Φ ρ(g) Φ⁻¹ = ρ(Ad(σ̃) g)` (`PhiU_conj`);
* **`GamGeo = ρ_geo(π₁)`, `GamG = ⟨GamGeo, Φ_η⟩`**: `GamGeo_normal` (normal in `GamG`), `mem_GamG_iff`
  (`GamG = GamGeo · Φ_η^ℤ`), `isCyclic_GamG_quot` (`GamG / GamGeo` cyclic, generated by `Φ_η`);
* instance links: `adPi_sigTA1/2` (`Ad(s)` for `s = sigTA1/2 φ` is `adSigA1/2 φ` of PI1-SIGMA (i)).
Group theory (`supZpow`, `mem_sup_zpowers_iff`, `normal_sup_zpowers`, `isCyclic_sup_zpowers_quot`,
`mem_normalizer_range`) is generic.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open AlgebraicGeometry CategoryTheory EtSheaves EtSheaves.GenBr

noncomputable section

section Grp

end Grp

section Phi

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  (G : EtSh Λ (Spec (CommRingCat.of A))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)

/-- **The Weil Frobenius `Φ_η := φ_η̄ ∘ e_G⁻¹`** on the generic geometric stalk. -/
def phiIso : stalk Λ G (genPt A) ≅ stalk Λ G (genPt A) :=
  (eG A K τA s τK hs hτ Λ G).symm ≪≫ ((geomPtAt (genPt A)).stalkF Λ).mapIso φG

theorem phiIso_hom_apply (v : stalk Λ G (genPt A)) :
    (phiIso A K τA s τK hs hτ Λ G φG).hom.hom v =
      EtCompact.gs A φG.hom ((eG A K τA s τK hs hτ Λ G).inv.hom v) := rfl

end Phi

section Links

open Polynomial

end Links

section Links2

open Polynomial

end Links2

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_SpTwB =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-4b: specialization intertwines the stalk transport with `Φ_η`

For a Weil sheaf `(G, φ : σ^*G ≅ G)` on `Spec A` and closed points `t₁, t₂` with a `τA`-semilinear
`θ : Ω_{t₁} → Ω_{t₂}`:
* `stkTg`: the Weil stalk transport `G_{t̄₁} → G_{σ t̄₂} ≅ (σ^*G)_{t̄₂} → G_{t̄₂}` (stalkMor, pullStalkIso, `φ`);
* **`sp_stkTg`**: there is `g ∈ Gal(η)` (independent of `G`) with `sp_{t₂} ∘ T = Φ_η ∘ g ∘ sp_{t₁}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtSpecial

section Inv

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  (G : EtSh Λ (Spec (CommRingCat.of A)))

theorem eG_inv_apply (v : stalk Λ G (genPt A)) :
    (eG A K τA s τK hs hτ Λ G).inv.hom v =
      ((pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt (genPt A))).inv.app G).hom
        (((EtPBC.C1.stalkMor (geomPtAt (genPt A)) (sigPt A τA) (sigSp A K s τK hs)
          (sigSp_comp A K τA s τK hs hτ) Λ).app G).hom v) := rfl

end Inv

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_C1_SigE =====
section

/-!
# S4-EtArith-C1, R3b (SigE): the generic-stalk comparison `Θ` for `e^*` over `σ = specAut τA`

`j : Spec A ⟶ Y` an open immersion, `e : Y ≅ Y` with `j ≫ e = σ ≫ j` (`σ = specAut τA`):
* `resPullSig : e^* ⋙ res_j ≅ res_j ⋙ σ^*` (`pullIsoRes`, `pullCompIso'`);
* `Th X : (res_j e^* X)_η̄ ≅ (res_j X)_η̄` (`resPullSig`, then B1's `eG`);
* `Th_natural` (in `X`) and **`Th_fibRep`**: `Θ (fibRep h v) = fibRep (adPi⁻¹ h) (Θ v)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithB1

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  {Y : Scheme.{0}} (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j] (e : Y ≅ Y)
  (hU : j ≫ e.hom = (EtArithA.specAut τA).hom ≫ j)

/-- `res_j ∘ e^* ≅ σ^* ∘ res_j` from `j ≫ e = σ ≫ j`. -/
def resPullSig : pull e.hom Λ ⋙ res j Λ ≅ res j Λ ⋙ pull (EtArithA.specAut τA).hom Λ :=
  Functor.isoWhiskerLeft (pull e.hom Λ) (pullIsoRes j Λ).symm ≪≫
    (pullCompIso' (Λ := Λ) j e.hom (j ≫ e.hom) rfl).symm ≪≫
    pullCompIso' (Λ := Λ) (EtArithA.specAut τA).hom j (j ≫ e.hom) hU ≪≫
    Functor.isoWhiskerRight (pullIsoRes j Λ) (pull (EtArithA.specAut τA).hom Λ)

/-- **`Θ_X : (res_j e^* X)_η̄ ≅ (res_j X)_η̄`** (`resPullSig`, then `eG`). -/
def Th (X : EtSh Λ Y) :
    stalk Λ ((res j Λ).obj ((pull e.hom Λ).obj X)) (genPt A) ≅ stalk Λ ((res j Λ).obj X) (genPt A) :=
  ((geomPtAt (genPt A)).stalkF Λ).mapIso ((resPullSig A τA Λ j e hU).app X) ≪≫
    eG A K τA s τK hs hτ Λ ((res j Λ).obj X)

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_PsiA =====
section

/-!
# S4-EtArith-C1, R3c-1 (PsiA): the transport cells restricted to the open (generic)

* `bcCell_id`: the base change cell of the square `𝟙 ≫ ι = ι ≫ 𝟙` is `ι^*(pushId) ≫ pushId⁻¹`
  (`pullIdIso` = `leftAdjointUniq`, unitors `pullIdIso_left/right`);
* `trJ_unit`: `eX^*(η_N) ≫ sqQ ≫ j^*(trJ_N) = η_{eX^* N}` for `η` the unit of `j_! ⊣ j^*` (mate of `lshCell`);
* `resPullSig_inv_app`: `resPullSig⁻¹ = σ^*(pullIsoRes⁻¹) ≫ sqQ ≫ pullIsoRes`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtArithA RamanujanPetersson.EtLeray

universe u

section Id

variable {Λ : Type u} [CommRing Λ] {X Xs : Scheme.{u}} (ι : Xs ⟶ X) (w : 𝟙 Xs ≫ ι = ι ≫ 𝟙 X)

/-- `pullCongr` inverse-then-hom is `pullCongr`. -/
theorem pullCongr_inv_hom {Z W : Scheme.{u}} {f f' f'' : Z ⟶ W} (h1 : f' = f) (h2 : f' = f'') (h3 : f = f'')
    (F : EtSh Λ W) : (pullCongr Λ h1).inv.app F ≫ (pullCongr Λ h2).hom.app F = (pullCongr Λ h3).hom.app F := by
  subst h1 h2
  simp [pullCongr]

end Id

section GenUnit

/-- Generic unit face of a mate, with the transport iso `T` and `mateEquiv T.inv = sq.hom`
(abstract functors: keeps kernel defeq checks syntactic on instantiation). -/
theorem trJ_unit_gen {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
    {pX : C ⥤ E} {pZ : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (sq : R₁ ⋙ pX ≅ pZ ⋙ R₂) (T : L₁ ⋙ pZ ≅ pX ⋙ L₂)
    (hm : mateEquiv adj₁ adj₂ T.inv = sq.hom) (N : C) :
    pX.map (adj₁.unit.app N) ≫ sq.hom.app (L₁.obj N) ≫ R₂.map (T.hom.app N) = adj₂.unit.app (pX.obj N) := by
  have h := unit_mateEquiv adj₁ adj₂ T.inv N
  rw [hm] at h
  rw [reassoc_of% h, ← R₂.map_comp, Iso.inv_hom_id_app]
  simp

end GenUnit

section TrJ

variable {Λ : Type u} [CommRing Λ] {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂}
  {c₁ : Cpt f₁} (d : CptIso c₂ c₁)

theorem mate_trJ_inv : mateEquiv (lshPullAdj c₁.j Λ) (lshPullAdj c₂.j Λ) (trJ Λ d).inv =
    (Mate.sqQ c₂.j c₁.j d.eZ.hom d.eX.hom d.hj.symm).hom := by
  rw [trJ_inv_eq]
  exact mate_lshCell c₁.j d.eZ.hom d.eX.hom c₂.j d.hj.symm

end TrJ

section Res

variable (A : Type) [CommRing A] (τA : A ≃+* A) (Λ : Type) [CommRing Λ] {Y : Scheme.{0}}
  (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j] (e : Y ≅ Y)
  (hU : j ≫ e.hom = (EtArithA.specAut τA).hom ≫ j)

/-- **`resPullSig⁻¹ = σ^*(pullIsoRes⁻¹) ≫ sqQ ≫ pullIsoRes`.** -/
theorem resPullSig_inv_app (X : EtSh Λ Y) : (resPullSig A τA Λ j e hU).inv.app X =
    (pull (EtArithA.specAut τA).hom Λ).map ((pullIsoRes j Λ).inv.app X) ≫
      (Mate.sqQ j j e.hom (EtArithA.specAut τA).hom hU.symm).hom.app X ≫
        (pullIsoRes j Λ).hom.app ((pull e.hom Λ).obj X) := by
  have hm : (pullCompIso' Λ (EtArithA.specAut τA).hom j (j ≫ e.hom) hU).inv.app X ≫
      (pullCompIso' Λ j e.hom (j ≫ e.hom) rfl).hom.app X =
      (Mate.sqQ j j e.hom (EtArithA.specAut τA).hom hU.symm).hom.app X := by
    rw [Mate.sqQ_hom_app]
    simp only [pullCompIso', Iso.trans_inv, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
    rw [← Category.assoc ((pullCongr Λ hU).inv.app X), pullCongr_inv_hom]
  have h1 : (resPullSig A τA Λ j e hU).inv.app X =
      (pull (EtArithA.specAut τA).hom Λ).map ((pullIsoRes j Λ).inv.app X) ≫
        (pullCompIso' Λ (EtArithA.specAut τA).hom j (j ≫ e.hom) hU).inv.app X ≫
          (pullCompIso' Λ j e.hom (j ≫ e.hom) rfl).hom.app X ≫ (pullIsoRes j Λ).hom.app ((pull e.hom Λ).obj X) := by
    simp only [resPullSig, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
      Functor.whiskerRight_app, Category.assoc]
    rfl
  rw [h1, reassoc_of% hm]

end Res

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_ChainS =====
section

/-!
# S4-EtArith-C1, R2c (ChainS): the arithmetic Frobenius `arithHc` on extension classes

For `d : CptIso c c` and a Weil sheaf `W` on `(X, d.eX)`:
* `trW d W : eP^* (c.ext (cut univ W.G)) ≅ c.ext (cut univ W.G)` (`cutTrIso`, then `W.φ`);
* **`arithHc_cls`**: `arithHc d W 1 [S] = [eP^* S]`, the pulled-back extension with ends identified
  by `trW` and `pullUnit` (classes as `clsH`; proof: the generic `pull3_extClass`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f} (d : CptIso c c)

/-- `eP^* (c.ext (cut univ W.G)) ≅ c.ext (cut univ W.G)`: `cutTrIso`, then the Frobenius structure. -/
def trW (W : WeilSh Λ d.eX) :
    (pull d.eP.hom Λ).obj ((c.ext Λ).obj (cut Λ Set.univ W.G)) ≅ (c.ext Λ).obj (cut Λ Set.univ W.G) :=
  cutTrIso d Λ W.G ≪≫ (c.ext Λ).mapIso (cutUnivIso _ ≪≫ W.φ ≪≫ (cutUnivIso W.G).symm)

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_A_OpenSig =====
section

/-!
# S4-EtArith-A, part 7 (row SIGMA): `σ` on `σ`-stable opens and their compactifications in `P^1`

* `sigOpen j σ h : U ≅ U` for an open immersion `j : U ⟶ X` whose range is `σ`-stable, `sigOpen_fac`;
* `P1.cptOfSig τ j σU hU : CptIso (P1.cptOf j) (P1.cptOf j)` (S4-EtCompact's `U ⊆ P^1` compactification);
* `A1.openCptSig τ j h` for a `σ`-stable open `j : U ⟶ A^1` (compactified by `P1.cptOf (j ≫ chartA1)`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.CurveHn RamanujanPetersson.EtPBC.C1

universe u

section Open

end Open

section P1

variable {k : Type} [Field k] [IsAlgClosed k] (τ : k ≃+* k)

/-- **`σ` on the compactification `U ⊆ P^1`** of a `σ`-stable open (`σ_U` given). -/
def P1.cptOfSig {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j] (σU : U ≅ U)
    (hU : j ≫ (sigP1 τ).hom = σU.hom ≫ j) : CptIso (P1.cptOf j) (P1.cptOf j) where
  eX := σU
  eB := sigK τ
  eZ := sigP1 τ
  eP := sigP1 τ
  hj := hU
  hi := (Category.id_comp _).trans (Category.comp_id _).symm
  hf := (sigP1_toSpecK τ).symm

theorem P1.cptOfSig_eX {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j] (σU : U ≅ U)
    (hU : j ≫ (sigP1 τ).hom = σU.hom ≫ j) : (P1.cptOfSig τ j σU hU).eX = σU := rfl

theorem P1.cptOfSig_eB {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j] (σU : U ≅ U)
    (hU : j ≫ (sigP1 τ).hom = σU.hom ≫ j) : (P1.cptOfSig τ j σU hU).eB = sigK τ := rfl

end P1

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_C1_AsmS =====
section

/-!
# S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`

* `asm_gen`: the pure-algebra assembly step (`E₁ x₁ = [T p₀]`, `E₁ x₀ = [p₀]`, `E₂ [T p] = F (E₂ [p])`);
* `BdSigE`: the boundary hypothesis of `relE_sig` as a predicate;
* `hSA1`, `hηA1`, `bInf`: the boundary `{∞}` of `A¹ ⊆ P¹`;
* `f1A1`, `g1A1`, `zero1A1`, **`hS1A1`**: the `σ`-transported sequence `S₁` of `S₀` on `A¹` (typed as in `relE_sig`),
  `arithHc_clsA1`: `arithHc [S₀] = [S₁]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA
  RamanujanPetersson.EtArithB1 Polynomial

section Gen

end Gen

section GenB

end GenB

section A1

variable (k : Type) [Field k] [IsAlgClosed k] (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (Λ : Type) [CommRing Λ] [Finite Λ]
  (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)
  (W : WeilSh Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eX)

/-- First map of the `σ`-transported (end-modified) sequence `S₁` on `A¹`. -/
def f1A1 {X₂ : EtSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P}
    (f : ((CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).ext Λ).obj (cut Λ Set.univ W.G) ⟶ X₂) :
    ((CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).ext Λ).obj (cut Λ Set.univ W.G) ⟶ (pull (sigP1 τ).hom Λ).obj X₂ :=
  (trW (P1.cptOfSig τ (chartA1 k) (specAut τA) hU) W).inv ≫
    (pull (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eP.hom Λ).map f

/-- Second map of `S₁`. -/
def g1A1 {X₂ : EtSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P} (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P) :
    (pull (sigP1 τ).hom Λ).obj X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P :=
  (pull (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eP.hom Λ).map g ≫
    (EtPBC.EtMV.pullUnit Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eP.hom).inv

end A1

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtArith_C1_PsiK =====
section

/-!
# S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'

* `trI_sig`: `trI` of `P1.cptOfSig` is `e^*(pushId) ≫ pushId⁻¹` (`bcCell_id`);
* `trW_cBiso`: `trW ≫ cBiso = e^*(cBiso) ≫ trJ_G ≫ j_!(φ)`;
* `aP := pullIsoRes ≪≫ res(cAiso) ≪≫ aIso : j^* X₁ ≅ G`, `aP_hom`, `aP_inv` (through `cBiso` and the unit);
* `keyP` (KEY'): `σ^*(aP⁻¹) ≫ sqQ ≫ j^*(trW) ≫ aP = φ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelDat
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtArithA
  RamanujanPetersson.EtLeray

section Gen

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] (τ : k ≃+* k) {A : Type} [CommRing A] [IsDomain A]
  (τA : A ≃+* A) {Λ : Type} [CommRing Λ] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (hU : j ≫ (sigP1 τ).hom = (specAut τA).hom ≫ j)

/-- `trI` of `P1.cptOfSig` (`i = 𝟙`, `eZ = eP = σ`): `e^*(pushId) ≫ pushId⁻¹`. -/
theorem trI_sig (H : EtSh Λ (P1 k)) : (trI Λ (P1.cptOfSig τ j (specAut τA) hU)).hom.app H =
    (pull (sigP1 τ).hom Λ).map ((pushId Λ (P1 k)).hom.app H) ≫
      (pushId Λ (P1 k)).inv.app ((pull (sigP1 τ).hom Λ).obj H) := by
  rw [trI_hom_app]
  exact bcCell_id (Λ := Λ) (sigP1 τ).hom _ H

section Key

variable (W : WeilSh Λ (P1.cptOfSig τ j (specAut τA) hU).eX)

theorem keyP_h6 : (pull (specAut τA).hom Λ).map ((lshPullAdj j Λ).unit.app W.G) ≫
    (Mate.sqQ j j (sigP1 τ).hom (specAut τA).hom hU.symm).hom.app ((lsh j Λ).obj W.G) ≫
      (pull j Λ).map ((trJ Λ (P1.cptOfSig τ j (specAut τA) hU)).hom.app W.G) =
    (lshPullAdj j Λ).unit.app ((pull (specAut τA).hom Λ).obj W.G) :=
  trJ_unit_gen (lshPullAdj j Λ) (lshPullAdj j Λ) (Mate.sqQ j j (sigP1 τ).hom (specAut τA).hom hU.symm)
    (trJ Λ (P1.cptOfSig τ j (specAut τA) hU)) (mate_trJ_inv (P1.cptOfSig τ j (specAut τA) hU)) W.G

end Key

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1b_FibS =====
section

/-!
# S4-Degeneration, C1G 11/15: **the σ-twisted specialization for an ARBITRARY lift `S` of `τA`** (v3; the
`sLift`-free core of the missing library item `sLift_chart`, trap R13)

`EtArithB1.fib_tw` is stated with `sigSp A K s τK hs = Spec (sLift A K s τK hs)`, where `sLift` is a *chosen*
extension of `s : K_U ≃+* K_U` to `Ω_η`. On the chart at `∞` the lift has to be the transport of the lift used by
`Θ` on `A¹` (R13), which is not of the form `sLift _ _ s' _ _` for any `s'` on `maxUnram k[Y] _`. Its proof only
uses the two properties `S ∘ ι = ι ∘ τA` (`sLift_iotaG`) and `Spec S ≫ η̄ = σ ∘ η̄`. So we redo it for any
`S : Ω_η ≃+* Ω_η` with `hS : ∀ a, S (ι a) = ι (τA a)`:
* `c1gTauS`, `c1g_tauS_alg`, `c1g_specMap_tauS_symm` (the `tauS` of `SpTwA` for `S`);
* `c1gSigSp S = Spec S`, **`c1g_sigSp_comp`** (`Spec S : η̄ ⟶ σ ∘ η̄` over `Spec A`);
* `c1gP1`, `c1g_P1_ker`, `c1g_exists_conj_P1` (the twisted prime and the conjugating `g`);
* **`c1g_fib_twS`**: `fib_tw` with `Spec S` in place of `sigSp`. The proof is the library proof of `fib_tw`, line
  for line, with `sLift A K s τK hs` replaced by `S`.
No field `K`, no `maxUnram` and no `s` occur.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtArithB1

section TauS

variable (A : Type) [CommRing A] [IsDomain A] (τA : A ≃+* A)
  (S : SeparableClosure (genField A) ≃+* SeparableClosure (genField A))

/-- `τ̃_S = sepE ∘ S⁻¹ ∘ sepE⁻¹` on `Ω_genS` (the `tauS` of `SpTwA` for the lift `S`). -/
def c1gTauS : (genS A).Ω ≃+* (genS A).Ω :=
  -- from Def_RP_EtArith_B1_SpTwA.lean (`tauS`, here with `S` for `sLift`), Def_RP_EtCompact_GenPt.lean (`sepE`)
  (sepE A).symm.trans (S.symm.trans (sepE A))

/-- `τ̃_S` is `τA⁻¹`-semilinear (the `tauS_alg` of `SpTwA`). -/
theorem c1g_tauS_alg (hS : ∀ a : A, S (iotaG A a) = iotaG A (τA a)) (a : A) :
    c1gTauS A S (algebraMap A (genS A).Ω (τA a)) = algebraMap A (genS A).Ω a := by
  change sepE A (S.symm ((sepE A).symm (algebraMap A (genS A).Ω (τA a)))) = _
  -- from Def_RP_EtArith_B1_SpTwA.lean (`sepE_symm_alg`), Def_RP_EtArith_B1_FibSig.lean (`iotaG`)
  rw [sepE_symm_alg, ← hS a, RingEquiv.symm_apply_apply, ← sepE_symm_alg]
  exact RingEquiv.apply_symm_apply (sepE A) _
-- real mathematics assumed here: none

/-- `Spec S`. -/
def c1gSigSp : Spec (CommRingCat.of (SeparableClosure (genField A))) ⟶
    Spec (CommRingCat.of (SeparableClosure (genField A))) :=
  Spec.map (CommRingCat.ofHom (S : SeparableClosure (genField A) →+* SeparableClosure (genField A)))

/-- **`Spec S : η̄ ⟶ σ ∘ η̄`** over `Spec A` (the `sigSp_comp` of `FibSig` for `S`). -/
theorem c1g_sigSp_comp (hS : ∀ a : A, S (iotaG A a) = iotaG A (τA a)) :
    c1gSigSp A S ≫ (geomPtAt (genPt A)).pt = (sigPt A τA).pt := by
  show _ = (geomPtAt (genPt A)).pt ≫ (EtArithA.specAut τA).hom
  -- from Def_RP_EtArith_B1_FibSig.lean (`specMap_iotaG`, `specMap_comp'`, `sigPt`), Def_RP_EtArith_A_SigA1.lean
  -- (`specAut_hom`)
  rw [← specMap_iotaG, EtArithA.specAut_hom]
  have h : Spec.map (CommRingCat.ofHom (S : SeparableClosure (genField A) →+* SeparableClosure (genField A)))
        ≫ Spec.map (CommRingCat.ofHom (iotaG A)) =
      Spec.map (CommRingCat.ofHom (iotaG A)) ≫ Spec.map (CommRingCat.ofHom (τA : A →+* A)) := by
    rw [specMap_comp', specMap_comp']
    congr 2
    exact RingHom.ext fun a => hS a
  exact h
-- real mathematics assumed here: none

/-- `Spec(sepE⁻¹) ≫ Spec(τ̃_S⁻¹) = Spec S ≫ Spec(sepE⁻¹)` (the `specMap_tauS_symm` of `SpTwA`). -/
theorem c1g_specMap_tauS_symm :
    Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (genPt A)))) ≫
      Spec.map (CommRingCat.ofHom ((c1gTauS A S).symm : (genS A).Ω →+* (genS A).Ω)) =
    c1gSigSp A S ≫ Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (genPt A)))) := by
  rw [c1gSigSp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  change (sepE A).symm (sepE A (S ((sepE A).symm x))) = S ((sepE A).symm x)
  exact RingEquiv.symm_apply_apply _ _
-- real mathematics assumed here: none

end TauS

section Pts

-- the variables of section `Pts` of `Def_RP_EtArith_B1_SpTwA.lean`, with `S, hS` in place of `K, s, τK, hs, hτ`

-- real mathematics assumed here: none

-- real mathematics assumed here: none

-- real mathematics assumed here: none

end Pts

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_SpPull =====
section

/-!
# S4-Degeneration, C1G 10/15: **twisted specialization for `σ^*G` without a Weil structure** (missing library
item `sp_pull_tw`; ingredient T2'.5 of the OPEN (O1) plan)

`EtArithB1.sp_stkTg` needs a Weil structure `φG : σ^*G ≅ G`. For (O1) the sheaf `σ^*X` and `X` are kept apart
(the comparison is `Θ_X`), so we need the version before `φG`:

**`c1g_sp_pull_tw`**: one `g ∈ Gal(η)` such that for every sheaf `G` on `Spec A` and `x ∈ G_{t̄₁}`
  sp_{t₂}^{σ^*G} ( tr_θ x ) = eG_G⁻¹ ( g · sp_{t₁}^G x )
(`tr_θ = pullStalkIso⁻¹ ∘ stalkMor θ`: the first two factors of `stkTg`). Same proof as `sp_stkTg` (`fib_tw`,
germs), with the `φG` step removed.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithB1

-- the variables of `Def_RP_EtArith_B1_SpTwB.lean`
variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (t₁ t₂ : Spec (CommRingCat.of A)) (ht₁ : IsClosed ({t₁} : Set (Spec (CommRingCat.of A))))
  (ht₂ : IsClosed ({t₂} : Set (Spec (CommRingCat.of A)))) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τA r)) (Λ : Type) [CommRing Λ]

omit [Algebra k A] [Algebra.FiniteType k A] in
/-- Germs under `tr_θ = pullStalkIso⁻¹ ∘ stalkMor θ` (the first two lines of `stkTg_germ`). -/
theorem c1g_trT_germ (G : EtSh Λ (Spec (CommRingCat.of A))) (W : (Spec (CommRingCat.of A)).Etale)
    (a : (geomPtAt t₁).point.fiber.obj W) (z : G.obj.obj (op W)) :
    ((pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt t₂)).inv.app G).hom
        (((EtPBC.C1.stalkMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
          (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ) Λ).app G).hom
            (((geomPtAt t₁).point.toPresheafFiber W a G.obj).hom z)) =
      ((geomPtAt t₂).point.toPresheafFiber ((etPull (EtArithA.specAut τA).hom).obj W)
        ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt t₂)).hom.app W
          ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
            (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a))
        ((pull (EtArithA.specAut τA).hom Λ).obj G).obj).hom
        (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z) := by
  -- from Def_RP_EtPBC_C1_StkTr.lean (`stalkMor_germ`), Def_RP_EtArith_P_H0Sq.lean (`pullStalkIso_inv_germ`)
  have h1 := EtPBC.C1.stalkMor_germ (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
    (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ) Λ G W a z
  have h2 := EtArithP.pullStalkIso_inv_germ (EtArithA.specAut τA).hom (geomPtAt t₂) G W
    ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
      (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a) z
  exact (congrArg (fun v => ((pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt t₂)).inv.app G).hom v) h1).trans h2
-- real mathematics assumed here: none

-- real mathematics assumed here: none

-- real mathematics assumed here: none (`fib_tw`, finished library theorem)

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_SpPullS =====
section

/-!
# S4-Degeneration, C1G 12/15: **twisted specialization of `σ^*G` for an arbitrary lift `S`** (v3)

`c1g_sp_pull_tw` (part 2 of v2) with `eG⁻¹` (built from the chosen `sLift`) replaced by
`c1gEinv S G = pullStalkIso⁻¹ ∘ stalkMor (Spec S) : G_η̄ ⟶ (σ^*G)_η̄` for any `S` with `S ∘ ι = ι ∘ τA`:

**`c1g_sp_pull_twS`**: one `g ∈ Gal(η)` such that for every sheaf `G` on `Spec A` and `x ∈ G_{t̄₁}`
  `sp_{t₂}^{σ^*G} (tr_θ x) = c1gEinv S G (g · sp_{t₁}^G x)`.
For `S = sLift A K s τK hs`, `c1gEinv S G = (eG A K τA s τK hs hτ Λ G).inv` (`c1g_einv_sLift`, by `eG_inv_apply`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithB1

section Einv

variable (A : Type) [CommRing A] [IsDomain A] (τA : A ≃+* A)
  (S : SeparableClosure (genField A) ≃+* SeparableClosure (genField A))
  (hS : ∀ a : A, S (iotaG A a) = iotaG A (τA a)) (Λ : Type) [CommRing Λ]

/-- **`c1gEinv S G : G_η̄ ⟶ (σ^*G)_η̄`**: stalk map along `Spec S`, then `pullStalkIso⁻¹`. -/
def c1gEinv (G : EtSh Λ (Spec (CommRingCat.of A))) :
    stalk Λ G (genPt A) ⟶ stalk Λ ((pull (EtArithA.specAut τA).hom Λ).obj G) (genPt A) :=
  -- from Def_RP_EtPBC_C1_StkTr.lean (`stalkMor`), Def_RP_EtSheaves_Pull.lean (`pullStalkIso`)
  (EtPBC.C1.stalkMor (geomPtAt (genPt A)) (sigPt A τA) (c1gSigSp A S) (c1g_sigSp_comp A τA S hS) Λ).app G ≫
    (pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt (genPt A))).inv.app G

-- real mathematics assumed here: none

-- real mathematics assumed here: none

end Einv

section Tw

-- the variables of `Def_RP_EtArith_B1_SpTwB.lean`, with `S, hS` in place of `K, s, τK, hs, hτ`

-- real mathematics assumed here: none (`c1g_fib_twS`, proved in C1G_FibS)

end Tw

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_SpTr =====
section

/-!
# S4-EtArith-C1b, (O1) spEta step: **twisted specialization in `stalkTr` form**

For a closed point `t` of `Spec A`, any lift `ℓ` of `σ = specAut τA` at `t̄` (`wX`), and any `S` with
`S ∘ ι = ι ∘ τA`: one `g ∈ Gal(η)` with `sp_t (tr_ℓ x) = c1gEinv S (g · sp_t x)` for every sheaf `G` and
`x ∈ G_{t̄}` (`c1g_sp_tr`, from `c1g_sp_pull_twS` with `θ := Spec.preimage ℓ`, `c1g_theta_of_lift`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithB1
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP

section SpTr

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] (τA : A ≃+* A)
  (S : SeparableClosure (genField A) ≃+* SeparableClosure (genField A))
  (hS : ∀ a : A, S (iotaG A a) = iotaG A (τA a))
  (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A)))) (Λ : Type) [CommRing Λ]

/-- A lift `ℓ` of `σ` at `t̄` is `Spec θ` for a `θ` with `θ ∘ χ = χ ∘ τA`. -/
theorem c1g_theta_of_lift (ℓ : Spec (CommRingCat.of (geomPtAt t).Ω) ⟶ Spec (CommRingCat.of (geomPtAt t).Ω))
    (wX : (geomPtAt t).pt ≫ (EtArithA.specAut τA).hom = ℓ ≫ (geomPtAt t).pt) (r : A) :
    (Spec.preimage ℓ).hom ((chi t).hom r) = (chi t).hom (τA r) := by
  have h1 : Spec.map (Spec.preimage ℓ) = ℓ := Spec.map_preimage ℓ
  have h2 : Spec.map (chi t) = (geomPtAt t).pt := Spec.map_preimage _
  have e2 : Spec.map (chi t ≫ Spec.preimage ℓ) = Spec.map (CommRingCat.ofHom (τA : A →+* A) ≫ chi t) :=
    (Spec.map_comp _ _).trans ((congrArg₂ (· ≫ ·) h1 h2).trans (wX.symm.trans
      ((congrArg₂ (· ≫ ·) h2.symm (EtArithA.specAut_hom τA)).trans (Spec.map_comp _ _).symm)))
  have e : chi t ≫ Spec.preimage ℓ = CommRingCat.ofHom (τA : A →+* A) ≫ chi t :=
    (Spec.preimage_map _).symm.trans ((congrArg Spec.preimage e2).trans (Spec.preimage_map _))
  exact congrArg (fun f => f.hom r) e

end SpTr

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_Ch =====
section

/-!
# S4-Degeneration, C1G 9/15: **the second chart `chartA1'` is `σ`-equivariant** (missing library item
`chartA1'_sigP1`; ingredient T2'.2 of the OPEN (O1) plan)

`c1g_chartA1'_sigP1 : chartA1' K ≫ σ_{P¹} = σ_{A¹} ≫ chartA1' K` (`t ↦ [t : 1]`), by the proof of
`chartA1_sigP1` with `X₀` replaced by `X₁` and `dehom` by `dehom' = dehom ∘ swap`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

universe u

variable {K : Type u} [Field K] (τ : K ≃+* K)

theorem c1g_gradedMap_X1 : gradedMap τ (X 1 : MvPolynomial (Fin 2) K) = X 1 := by
  -- from Def_RP_EtArith_A_SigP1.lean (`gradedMap_apply`)
  rw [gradedMap_apply, MvPolynomial.map_X]
-- real mathematics assumed here: none

theorem c1g_hcX1 : Submonoid.powers (X 1 : MvPolynomial (Fin 2) K) ≤
    (Submonoid.powers (X 1 : MvPolynomial (Fin 2) K)).comap (gradedMap τ) :=
  Submonoid.powers_le.2 (by rw [Submonoid.mem_comap, c1g_gradedMap_X1]; exact Submonoid.mem_powers _)
-- real mathematics assumed here: none

/-- `dehom'` commutes with coefficientwise `τ`. -/
theorem c1g_dehom'_map (a : MvPolynomial (Fin 2) K) :
    dehom' (MvPolynomial.map (τ : K →+* K) a) = Polynomial.map (τ : K →+* K) (dehom' a) := by
  -- from Def_RP_EtCompact_P1Cover.lean (`dehom'`, `swapP`: abbrevs), Def_RP_EtArith_A_SigP1.lean (`dehom_map`)
  change dehom (rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.map (τ : K →+* K) a)) =
    Polynomial.map (τ : K →+* K) (dehom (rename (Equiv.swap (0 : Fin 2) 1) a))
  -- CHECK: Mathlib `MvPolynomial.map_rename (f : R →+* S) (g : σ → τ) (p) : map f (rename g p) = rename g (map f p)`;
  --   fallback: `rw [← dehom_map τ]; congr 1; exact (MvPolynomial.map_rename _ _ a).symm`
  rw [← dehom_map τ, MvPolynomial.map_rename]
-- real mathematics assumed here: none

/-- **The second chart is `σ`-equivariant.** -/
theorem c1g_chartA1'_sigP1 : chartA1' K ≫ (sigP1 τ).hom = (sigA1 τ).hom ≫ chartA1' K := by
  -- the proof of `chartA1_sigP1` (Def_RP_EtArith_A_SigP1.lean) with `X 1`, `awayDehom'`, `dehom'`
  rw [chartA1', Category.assoc, sigP1_hom,
    awayι_comp_map' (gradedMap τ) (hGradedMap τ) one_pos (X 1) (P1.X_mem K 1) (X 1) (c1g_gradedMap_X1 τ)
      (P1.X_mem K 1) (c1g_hcX1 τ), ← Category.assoc, ← Spec.map_comp, specAut_hom, ← Category.assoc,
    ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (homogeneousSubmodule (Fin 2) K) (P1.X_mem K 1) x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  change awayDehom' (HomogeneousLocalization.map (gradedMap τ) (c1g_hcX1 τ) _) =
    Polynomial.map (τ : K →+* K) (awayDehom' _)
  -- from Def_RP_EtCompact_P1Cover.lean (`awayDehom'_mk`)
  rw [map_awayMk (gradedMap τ) (X 1) (P1.X_mem K 1) (X 1) (c1g_gradedMap_X1 τ) (P1.X_mem K 1) (c1g_hcX1 τ),
    awayDehom'_mk, awayDehom'_mk, gradedMap_apply, c1g_dehom'_map]
-- real mathematics assumed here: none

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_Sq =====
section

/-!
# S4-Degeneration, C1G 4/15: **`σ` at `∞`** (task step (2); missing library items `sigP1_infPt`, `sLift`)

* **`c1g_sigP1_infPt`**: `σ_{P¹}` fixes `∞` (from `chartA1_sigP1`: `σ` preserves the chart image, and is bijective);
* **`c1g_exists_sigInf`**: a lift `σ∞ : Spec Ω∞ ⟶ Spec Ω∞` of `σ_{P¹}` at the geometric point `∞̄ = geomPtAt ∞`
  (`Ω∞ = κ(∞)^sep`; the residue map of `σ` at `∞` extends to `Ω∞` by `IsSepClosed.lift`);
  `sigInf τ`, `sigInf_spec τ`: the chosen lift;
* `c1gSq τ x σ hσ`: the morphism of `(𝟙, x̄)`-squares with `eP = eS = σ_{P¹}`, `σ` on points (input of
  `SqMor.stalkTr`, the stalk transport `F_x̄ ⟶ (σ^*F)_x̄`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtPBC.C1

section Sq

variable {k : Type} [Field k] (τ : k ≃+* k)

-- real mathematics assumed here: none

-- real mathematics assumed here: none

-- real mathematics assumed here: none

/-- **The `σ`-square at a point `x̄`**: `eP = eS = σ_{P¹}`, `σ` on `Spec Ω_x`. -/
def c1gSq (x : P1 k) (σ : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ Spec (CommRingCat.of (geomPtAt x).Ω))
    (hσ : (geomPtAt x).pt ≫ (sigP1 τ).hom = σ ≫ (geomPtAt x).pt) :
    SqMor (𝟙 (P1 k)) (𝟙 (P1 k)) (geomPtAt x) (geomPtAt x) where
  eP := (sigP1 τ).hom
  eS := (sigP1 τ).hom
  wE := by rw [Category.id_comp, Category.comp_id]
  σ := σ
  wσ := hσ

end Sq

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_SofL =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S4b: a lift at `η̄` is `Spec S`

`c1g_S_of_lift`: an isomorphism `σ0` of `Spec Ω_η̄` lifting `σ_A = specAut τA` at `η̄` is `c1gSigSp A S` for a ring
automorphism `S` of `Ω_η̄ = (genField A)^sep` with `S ∘ iotaG = iotaG ∘ τA`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtArithB1

variable (A : Type) [CommRing A] [IsDomain A] (τA : A ≃+* A)

/-- An isomorphism `σ0` of `Spec Ω_η̄` lifting `σ_A` at `η̄` is `Spec S` with `S ∘ iotaG = iotaG ∘ τA`. -/
theorem c1g_S_of_lift
    (σ0 : Spec (CommRingCat.of (SeparableClosure (genField A))) ⟶
      Spec (CommRingCat.of (SeparableClosure (genField A)))) [IsIso σ0]
    (w : (geomPtAt (genPt A)).pt ≫ (EtArithA.specAut τA).hom = σ0 ≫ (geomPtAt (genPt A)).pt) :
    ∃ (S : SeparableClosure (genField A) ≃+* SeparableClosure (genField A))
      (_ : ∀ a : A, S (iotaG A a) = iotaG A (τA a)), c1gSigSp A S = σ0 := by
  have hfg : Spec.preimage σ0 ≫ Spec.preimage (inv σ0) = 𝟙 _ :=
    Spec.map_injective (by
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, IsIso.inv_hom_id, Spec.map_id])
  have hgf : Spec.preimage (inv σ0) ≫ Spec.preimage σ0 = 𝟙 _ :=
    Spec.map_injective (by
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, IsIso.hom_inv_id, Spec.map_id])
  have hw : CommRingCat.ofHom (τA : A →+* A) ≫ CommRingCat.ofHom (iotaG A) =
      CommRingCat.ofHom (iotaG A) ≫ Spec.preimage σ0 :=
    Spec.map_injective (by
      rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, specMap_iotaG, ← EtArithA.specAut_hom]
      exact w)
  refine ⟨RingEquiv.ofRingHom (Spec.preimage σ0).hom (Spec.preimage (inv σ0)).hom ?_ ?_, fun a => ?_, ?_⟩
  · ext x
    have h := congrArg (fun φ => φ.hom x) hgf
    simpa using h
  · ext x
    have h := congrArg (fun φ => φ.hom x) hfg
    simpa using h
  · have h := congrArg (fun φ => φ.hom a) hw
    simpa [RingEquiv.ofRingHom_apply] using h.symm
  · show Spec.map (CommRingCat.ofHom _) = σ0
    exact Spec.map_preimage σ0

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_S4i =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S4b (instance): `c1gEinv S` through `genIso` is `eG`

`c1g_lift_of_sigO`, `c1g_lift_at`, `c1g_sig_at`: lifts through the point isomorphisms `eO`.
`c1g_s4b`: for the generic point `η` of `U'` there is `S` over `τ0` such that `eG ∘ genIso_{eY^* G} ∘ Ψ ∘ c1gEinv S`
is `genIso_G` after the `pullIsoRes` reading.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB1

universe u

section S4i

/-- `Spec S` is an isomorphism. -/
theorem c1g_sigSp_isIso (A : Type) [CommRing A] [IsDomain A]
    (S : SeparableClosure (genField A) ≃+* SeparableClosure (genField A)) : IsIso (c1gSigSp A S) := by
  have : IsIso (CommRingCat.ofHom (S : SeparableClosure (genField A) →+* SeparableClosure (genField A))) :=
    S.toCommRingCatIso.isIso_hom
  unfold c1gSigSp
  infer_instance

end S4i

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_Unit =====
section

/-!
# S4-EtArith-C1b: the unit of `res_j ⊣ push_j` against `e^*` (base change cell)

`j : Spec A ⟶ Y` open immersion, `e : Y ≅ Y`, `hU : j ≫ e = σ ≫ j` (`σ = specAut τA`). Then
  `e^*(unit_X) ≫ bcCell(res_j X) ≫ j_*(resPullSig⁻¹ X) = unit_{e^*X}`   (`c1g_unit_bc`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.C1

section Unit

variable (A : Type) [CommRing A] (τA : A ≃+* A) (Λ : Type) [CommRing Λ]
  {Y : Scheme.{0}} (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j] (e : Y ≅ Y)
  (hU : j ≫ e.hom = (EtArithA.specAut τA).hom ≫ j)

theorem c1g_resPullSig_inv_app (X : EtSh Λ Y) :
    (EtArithC1.resPullSig A τA Λ j e hU).inv.app X =
      (pull (EtArithA.specAut τA).hom Λ).map ((pullIsoRes j Λ).inv.app X) ≫
        (pullCompIso' Λ (EtArithA.specAut τA).hom j (j ≫ e.hom) hU).inv.app X ≫
          (pullCompIso' Λ j e.hom (j ≫ e.hom) rfl).hom.app X ≫
            (pullIsoRes j Λ).hom.app ((pull e.hom Λ).obj X) := by
  simp only [EtArithC1.resPullSig, Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Iso.symm_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc]

-- real mathematics assumed here: none

end Unit

end RamanujanPetersson.Degeneration

end


end


