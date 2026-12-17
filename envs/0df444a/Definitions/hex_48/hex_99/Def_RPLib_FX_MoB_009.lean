-- Prove2me | Definitions.hex_48.hex_99.Def_RPLib_FX_MoB_009
-- name    : RPLib_FX_MoB_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:31:49.145678+00:00
-- url     : https://prove2.me/theorems/4899c4ce-4a21-588a-9235-436f57117fdd
-- title:
--   Katz's fourth-moment reduction, library file 009
-- statement:
--   File 009 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_B_Qt`: S4-EtPD2-B, part 2: the canonical constant coinvariant quotient `q_G : G ↠ N_G` on `Spec A`
--   * `S4.Def_RP_EtPD2_B_Van5A`: S4-EtPD2-B, part 1c: `H^n_c(A^2, F) = 0` for `n > 4`
--   * `S4.Def_RP_EtPD2_B_Fun`: S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves
--   * `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
--   * `S4.Def_RP_MomentB_Top4`: S4-MomentB, top-corner Leray, part 4: compactly supported cohomology of `X0 ×_S Y`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_1d.hex_c9.Def_RPLib_FX_EtCupB_016
import Definitions.hex_49.hex_85.Def_RPLib_FX_MoA_003

/-!
# Katz's fourth-moment bound, library file 009

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPD2_B_Qt`: S4-EtPD2-B, part 2: the canonical constant coinvariant quotient `q_G : G ↠ N_G` on `Spec A`
* `S4.Def_RP_EtPD2_B_Van5A`: S4-EtPD2-B, part 1c: `H^n_c(A^2, F) = 0` for `n > 4`
* `S4.Def_RP_EtPD2_B_Fun`: S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves
* `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
* `S4.Def_RP_MomentB_Top4`: S4-MomentB, top-corner Leray, part 4: compactly supported cohomology of `X0 ×_S Y`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPD2_B_Qt =====
section

/-!
# S4-EtPD2-B, part 2: the canonical constant coinvariant quotient `q_G : G ↠ N_G` on `Spec A`

S4-EtH2-C's `qG` (`Def_RP_EtH2C_Qt`, `Def_RP_EtH2C_IsoN1`) for `A¹`, restated for any noetherian integrally closed
domain `A` (used for `A = K[x, y]`): for `G` lisse on `Spec A`, `N_G := (G_η̄)_{π₁}` (`coinvA`, coinvariants of
`EssSurj.fibRep`), `qA : G ⟶ N_G` (constant sheaf) with generic stalk map `G_η̄ ↠ N_G` (`qA_stalk`, `EssSurj.full`),
* **`epi_qA`**: `q_G` is an epimorphism (S4-EtH2-C `epi_toConst`);
* **`qA_natural`**: `q_G ≫ (φ_*)_X = φ ≫ q_{G'}` for `φ : G ⟶ G'` (`coinvMapA`, `stalk_faithful`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtArtinVan.Lisse GenBr RamanujanPetersson.EtH2C

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]

variable (Λ : Type) [CommRing Λ] in
/-- The constant-sheaf functor on `Spec A`. -/
abbrev cSA : ModuleCat.{0} Λ ⥤ EtSh Λ (Spec (CommRingCat.of A)) :=
  constantSheaf (Spec (CommRingCat.of A)).smallEtaleTopology (ModuleCat.{0} Λ)

variable (FK : Type) [Field FK] [Algebra A FK] [IsFractionRing A FK] {Λ : Type} [CommRing Λ]

/-- **`N_G := (G_η̄)_{π₁}`**, the coinvariants of the fibre representation. -/
abbrev coinvA (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) : ModuleCat.{0} Λ :=
  ModuleCat.of Λ (Representation.Coinvariants (EssSurj.fibRep A FK G hG))

theorem finite_coinvA (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    Module.Finite Λ (coinvA A FK G hG) := by
  have : Module.Finite Λ (stalk Λ G (genPt A)) := hG.finite_stalkF _
  exact Module.Finite.of_surjective _ (Representation.Coinvariants.mk_surjective _)

theorem isLisse_coinvA (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    IsLisse Λ ((cSA A Λ).obj (coinvA A FK G hG)) := by
  have := finite_coinvA A FK G hG
  exact isLisse_constSh (coinvA A FK G hG)

/-- The generic-stalk map `G_η̄ ↠ N_G = (N_G)_η̄`. -/
def qStalkA (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    stalk Λ G (genPt A) →ₗ[Λ] stalk Λ ((cSA A Λ).obj (coinvA A FK G hG)) (genPt A) :=
  (constStalkIso Λ (geomPtAt (genPt A)) (coinvA A FK G hG)).inv.hom ∘ₗ
    Representation.Coinvariants.mk (EssSurj.fibRep A FK G hG)

theorem qStalkA_surjective (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    Function.Surjective (qStalkA A FK G hG) :=
  (iso_hom_surj (constStalkIso Λ (geomPtAt (genPt A)) (coinvA A FK G hG)).symm).comp
    (Representation.Coinvariants.mk_surjective _)

theorem qStalkA_equivariant (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) (σ : Gal (genPt A))
    (v : stalk Λ G (genPt A)) :
    qStalkA A FK G hG (galRep Λ G (genPt A) σ v) =
      galRep Λ ((cSA A Λ).obj (coinvA A FK G hG)) (genPt A) σ (qStalkA A FK G hG v) := by
  rw [galRep_const, LinearMap.id_apply, qStalkA, LinearMap.comp_apply, LinearMap.comp_apply,
    ← EssSurj.fibRep_genToPi1 A FK G hG σ, Representation.Coinvariants.mk_self_apply]

/-- **The canonical quotient `q_G : G ⟶ N_G`** (constant sheaf on the coinvariants). -/
def qA (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) : G ⟶ (cSA A Λ).obj (coinvA A FK G hG) :=
  (EssSurj.full A (isLisse_coinvA A FK G hG) (qStalkA A FK G hG) (qStalkA_equivariant A FK G hG)).choose

theorem qA_stalk (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    (((geomPtAt (genPt A)).stalkF Λ).map (qA A FK G hG)).hom = qStalkA A FK G hG :=
  (EssSurj.full A (isLisse_coinvA A FK G hG) (qStalkA A FK G hG) (qStalkA_equivariant A FK G hG)).choose_spec

/-- **`q_G` is an epimorphism** (`epi_toConst`). -/
theorem epi_qA (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) : Epi (qA A FK G hG) := by
  have := finite_coinvA A FK G hG
  refine epi_toConst A FK hG (coinvA A FK G hG) (qA A FK G hG) ?_
  rw [qA_stalk]
  exact qStalkA_surjective A FK G hG

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_Van5A =====
section

/-!
# S4-EtPD2-B, part 1c: `H^n_c(A^2, F) = 0` for `n > 4`

* `H_gt_two_eq_zero`: sheaves on a closed subscheme of `P^1` have no cohomology above degree `2`;
* **`A2.hc_eq_zero_of_gt`** (`A^2 = An K 2`) and `A1A1.hc_eq_zero_of_gt` (`(A1.cpt K).prod (A1.cpt K)`), from the
  generic `hc_eq_zero_of_gt` of part 1b.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLeray RamanujanPetersson.EtOrth RamanujanPetersson.EtArtinVan
  RamanujanPetersson.EtCompact.CurveHn

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include hl hΛ in
/-- Sheaves on a closed subscheme of `P^1` have no cohomology above degree `2`. -/
theorem H_gt_two_eq_zero {W : Scheme.{0}} (ι : W ⟶ P1 K) [IsClosedImmersion ι] (M : EtSh Λ W) (q : ℕ)
    (hq : 2 < q) (e : H Λ M q) : e = 0 := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
  have hΛ' : ((l ^ m : ℕ) : Λ) = 0 := by simpa [nsmul_eq_mul] using hΛ 1
  exact (closedH Λ ι M (q' + 3)).symm.injective (by
    rw [map_zero]
    exact P1.H_add_three_eq_zero_all K l hl m hΛ' _ q' _)

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_Fun =====
section

/-!
# S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves

* `A2.h5`: `H⁵_c(A², -) = 0` (part 1c, `Def_RP_EtPD2_B_Van5A`);
* **`hc4Fun : HcFun Λ`**, `M ↦ H⁴_c(A², M_{A²})` (S4-EtH2-C `hcCoh ∘ constantSheaf`), with `hc4Equiv` (definitional)
  and `hc4Equiv_map`. The trace `trA2` is in `Def_RP_EtPD2_B_Tr`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtH2C RamanujanPetersson.EtArithA

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- The constant-sheaf functor on `A² = An K 2`. -/
abbrev cS2 : ModuleCat.{0} Λ ⥤ EtSh Λ (An K 2) :=
  constantSheaf (An K 2).smallEtaleTopology (ModuleCat.{0} Λ)

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_Surj =====
section

/-!
# S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`

For `G` lisse on `Spec K[x, y]`, pulled back to the tower model `A² = An K 2` along `a2Iso`:
* `qA2`: `a2Iso^* q_G : a2Iso^* G ↠ (N_G)_{A²}` (`epi_qA2`, `qA2_natural`; `pullConst_natural`);
* `hcMapU_qA2_surjective`: `H⁴_c(A², qA2)` is onto (right exactness of `H⁴_c`, as `H⁵_c(A², -) = 0`);
* **`cA2`**: `H⁴_c(A², a2Iso^* G) →ₗ[Λ] N_G = (G_η̄)_{π₁}`, `H⁴_c(A², qA2)` followed by `hc4Equiv` and the
  Eilenberg-Watts identification `HcFun.iotaEquiv` (trace `trA2`).
`cA2_surjective` is in `Def_RP_EtPD2_B_SurjP`, `cA2_natural` in `Def_RP_EtPD2_B_Nat`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2C
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArtinVan.Lisse

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)
  (FK : Type) [Field FK] [Algebra (MvPolynomial (Fin 2) K) FK] [IsFractionRing (MvPolynomial (Fin 2) K) FK]

/-- **`q_G` on the tower model**: `a2Iso^* G ⟶ a2Iso^* (N_G) ≅ (N_G)_{A²}`. -/
def qA2 (G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))) (hG : IsLisse Λ G) :
    (pull (a2Iso K).hom Λ).obj G ⟶ (cS2 K Λ).obj (coinvA (MvPolynomial (Fin 2) K) FK G hG) :=
  (pull (a2Iso K).hom Λ).map (qA (MvPolynomial (Fin 2) K) FK G hG) ≫
    (pullConst Λ (a2Iso K).hom (coinvA (MvPolynomial (Fin 2) K) FK G hG)).hom

theorem epi_qA2 (G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))) (hG : IsLisse Λ G) :
    Epi (qA2 K Λ FK G hG) := by
  have := epi_qA (MvPolynomial (Fin 2) K) FK G hG
  have := Functor.preservesEpimorphisms_of_adjunction (pullAdj (a2Iso K).hom Λ)
  unfold qA2
  exact epi_comp _ _

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_MomentB_Top4 =====
section

/-!
# S4-MomentB, top-corner Leray, part 4: compactly supported cohomology of `X0 ×_S Y`

D2 geometry of EtLeray RelSh: `f : X0 ×_S Y ⟶ Y` the base change of `f0` (computed by `c0.baseChange g`),
`g ∘ f` computed by `c0.prod d`. If `R^q f_! F = 0` for `q > Q` and `H^k(d.P, M) = 0` for every sheaf `M`
and every `k > m`, then **`hcTopEquiv`**: `H^(m+Q)_c(X0 ×_S Y, F) ≃+ H^m_c(Y, R^Q f_! F)`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]
variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
variable {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
  (F : EtSh Λ (pullback f0 g)) (Q : ℕ)
  (hF : ∀ q : ℕ, Q < q → IsZero (((c0.baseChange g).Rshriek Λ q).obj F))

include gZ hP hF in
/-- The top-corner hypothesis for `π_*` on `c0.prod d`. -/
theorem isZero_rderPr_gt (q : ℕ) (hq : Q < q) :
    IsZero (((push (prodPr c0 d) Λ).rightDerived q).obj (((c0.prod d).ext Λ).obj F)) :=
  IsZero.of_iso (Functor.map_isZero _ (hF q hq)) (keyIso c0 d gZ hP q F)

end RamanujanPetersson.MomentB

end

end


