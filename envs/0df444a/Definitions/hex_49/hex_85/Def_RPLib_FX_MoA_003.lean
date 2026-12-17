-- Prove2me | Definitions.hex_49.hex_85.Def_RPLib_FX_MoA_003
-- name    : RPLib_FX_MoA_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T04:23:52.738924+00:00
-- url     : https://prove2.me/theorems/4985dc51-ca9c-51c5-b193-cb2c21a71bcc
-- title:
--   Katz's fourth-moment reduction, library file 003
-- statement:
--   File 003 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_B_Iso`: S4-EtPD2-B, part 3: `A² = A¹ ×_K (A¹ ×_K K) ≅ Spec K[x, y]`
--   * `S4.Def_RP_FourierA_P8Kun`: S4-FourierA, part 6: `R^2 pr_! pr^* L_psi(g) ≅ L_psi(g)` on `A^1_S ⟶ S`
--   * `S4.Def_RP_MomentA_Sw`: S4-MomentA, file 1: towers of affine lines over a compactified base, and their swap
--   * `S4.Def_RP_FourierA_P8Ab1`: S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`
--   * `S4.Def_RP_MomentA_A2z`: S4-MomentA, file 24: the coordinates of `a2Iso`
--   * `S4.Def_RP_MomentA_Mdt`: S4-MomentA, file 27: the data of the fourth moment
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_14.hex_43.Def_RPLib_FX_EtCupA_002
import Definitions.hex_0c.hex_fc.Def_RPLib_FX_FourB_003
import Definitions.hex_35.hex_ee.Def_RPLib_FX_FourB_005

/-!
# Katz's fourth-moment reduction, library file 003

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPD2_B_Iso`: S4-EtPD2-B, part 3: `A² = A¹ ×_K (A¹ ×_K K) ≅ Spec K[x, y]`
* `S4.Def_RP_FourierA_P8Kun`: S4-FourierA, part 6: `R^2 pr_! pr^* L_psi(g) ≅ L_psi(g)` on `A^1_S ⟶ S`
* `S4.Def_RP_MomentA_Sw`: S4-MomentA, file 1: towers of affine lines over a compactified base, and their swap
* `S4.Def_RP_FourierA_P8Ab1`: S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`
* `S4.Def_RP_MomentA_A2z`: S4-MomentA, file 24: the coordinates of `a2Iso`
* `S4.Def_RP_MomentA_Mdt`: S4-MomentA, file 27: the data of the fourth moment
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPD2_B_Iso =====
section

/-!
# S4-EtPD2-B, part 3: `A² = A¹ ×_K (A¹ ×_K K) ≅ Spec K[x, y]`

S4-EtPBC-C2's tower model `An K 2` (where `An.cpt K 2`, hence `H^*_c(A², -)`, lives) against the ring model
`Spec K[x, y] = Spec (MvPolynomial (Fin 2) K)` (S4-EtFinite's `AnP K 2`, where lisse sheaves are given):
* **`a2AlgEquiv`**: `K[x, y] ≃ₐ[K] K[X] ⊗[K] K[X]`;
* **`a2Iso : An K 2 ≅ Spec K[x, y]`** (`pullback.map` with `A¹ ×_K K ≅ A¹`, then `pullbackSpecIso`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial
open scoped TensorProduct

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtCompact

variable (K : Type) [Field K]

/-- `K[x, y] ≃ₐ[K] K[X] ⊗[K] K[X]`. -/
def a2AlgEquiv : MvPolynomial (Fin 2) K ≃ₐ[K] K[X] ⊗[K] K[X] :=
  (MvPolynomial.finSuccEquiv K 1).trans
    ((Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1))).trans (polyEquivTensor K K[X]))

theorem a1_toSpecK_eq : A1.toSpecK K = Spec.map (CommRingCat.ofHom (algebraMap K K[X])) := by
  rw [A1.toSpecK, Polynomial.algebraMap_eq]

theorem a2_eq₁ : A1.toSpecK K ≫ 𝟙 _ = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K K[X])) := by
  rw [Category.comp_id, Category.id_comp, a1_toSpecK_eq]

theorem a2_eq₂ : An.toSpecK K 1 ≫ 𝟙 _ =
    pullback.fst (A1.toSpecK K) (𝟙 _) ≫ Spec.map (CommRingCat.ofHom (algebraMap K K[X])) := by
  rw [← a1_toSpecK_eq, pullback.condition]
  rfl

/-- `A² = A¹ ×_K (A¹ ×_K K) ⟶ A¹ ×_K A¹`. -/
def a2Pb : An K 2 ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap K K[X])))
    (Spec.map (CommRingCat.ofHom (algebraMap K K[X]))) :=
  pullback.map (A1.toSpecK K) (An.toSpecK K 1) _ _ (𝟙 _) (pullback.fst (A1.toSpecK K) (𝟙 _)) (𝟙 _)
    (a2_eq₁ K) (a2_eq₂ K)

instance isIso_a2Pb : IsIso (a2Pb K) :=
  haveI h2 : IsIso (X := An K 1) (Y := A1 K) (pullback.fst (A1.toSpecK K) (𝟙 (Spec (CommRingCat.of K)))) :=
    (inferInstance : IsIso (pullback.fst (A1.toSpecK K) (𝟙 (Spec (CommRingCat.of K)))))
  @pullback.map_isIso _ _ _ _ _ _ _ _ (A1.toSpecK K) (An.toSpecK K 1) _ _ _ _ (𝟙 _)
    (pullback.fst (A1.toSpecK K) (𝟙 _)) (𝟙 _) (a2_eq₁ K) (a2_eq₂ K) inferInstance h2 inferInstance

/-- **`A² ≅ Spec K[x, y]`**: the tower model `An K 2` against the ring model. -/
def a2Iso : An K 2 ≅ Spec (CommRingCat.of (MvPolynomial (Fin 2) K)) :=
  asIso (a2Pb K) ≪≫ pullbackSpecIso K K[X] K[X] ≪≫
    Scheme.Spec.mapIso (a2AlgEquiv K).toRingEquiv.toCommRingCatIso.op

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_FourierA_P8Kun =====
section

/-!
# S4-FourierA, part 6: `R^2 pr_! pr^* L_psi(g) ≅ L_psi(g)` on `A^1_S ⟶ S`

* `freeClosedStalks_Lpsi`: `L_psi(f)` has free stalks of rank one (S4-EtLpsi `stalkIso`);
* `lpsiLiftBox`: `L_psi(g + t·0) ≅ pr_1^* Λ ⊠ L_psi(g)` on `A^1_S`;
* `r2UnitK`: `R^2 (A^1_K ⟶ Spec K)_! Λ ≅ Λ` (S4-EtPBC-C3 `A1.rTrK` + `twTrivL`);
* **`r2LpsiLift`**: `R^2 pr_! L_psi(g + t·0) ≅ L_psi(g)` (S4-EtPBC-C4 `kunRelIso`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C3

section Free

end Free

section Box

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [Algebra Fq K] (Λ : Type) [CommRing Λ]
  (ψ : AddChar Fq Λ) {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))

theorem linP_right_zero (g : Γ(S, ⊤)) :
    linP K gS g 0 = (pullback.snd (A1.toSpecK K) gS).appTop.hom g := by
  simp [linP, liftP]

/-- `L_psi(g + t·0) ≅ pr_1^* Λ ⊗ pr_2^* L_psi(g)` on `A^1_S`. -/
def lpsiLiftBox (g : Γ(S, ⊤)) :
    Lpsi Fq Λ ψ _ (ιP Fq K gS) (linP K gS g 0) ≅
      C4.boxT Λ (unitSh Λ (A1 K)) (Lpsi Fq Λ ψ S (ιOf Fq K gS) g) :=
  lpsiCongr Fq Λ ψ (ιOf_comp Fq K (pullback.snd (A1.toSpecK K) gS) gS).symm (linP_right_zero K gS g) ≪≫
    (pullLpsiIso Fq Λ ψ (pullback.snd (A1.toSpecK K) gS) _ _).symm ≪≫
    (λ_ _).symm ≪≫ whiskerRightIso (EtMV.pullUnit Λ (pullback.fst (A1.toSpecK K) gS)) _

end Box

section Kun

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

/-- `R^2 (A^1_K ⟶ Spec K)_! Λ ≅ Λ`. -/
def r2UnitK : ((A1.cpt K).Rshriek Λ 2).obj (unitSh Λ (A1 K)) ≅ unitSh Λ (Spec (CommRingCat.of K)) :=
  ((A1.cpt K).Rshriek Λ 2).mapIso (twTrivL K Λ l hl m hΛ (A1 K) 1).symm ≪≫ A1.rTrK K Λ p l hl m hΛ

/-- **`R^2 pr_! L_psi(pr^* g) ≅ L_psi(g)`** on `A^1_S ⟶ S`. -/
def r2LpsiLift (g : Γ(S, ⊤)) :
    ((A1.cptOver K gS).Rshriek Λ 2).obj (Lpsi Fq Λ ψ _ (ιP Fq K gS) (linP K gS g 0)) ≅
      Lpsi Fq Λ ψ S (ιOf Fq K gS) g :=
  ((A1.cptOver K gS).Rshriek Λ 2).mapIso (lpsiLiftBox Fq K Λ ψ gS g) ≪≫
    C4.kunRelIso Λ K p l hl m hΛ (𝟙 _) (A1.cpt K) (C2.isTower_A1 K) (unitSh Λ (A1 K)) _
      (freeClosedStalks_Lpsi Fq Λ ψ _ g) 2 ≪≫
    whiskerRightIso ((pull gS Λ).mapIso (r2UnitK K Λ p l hl m hΛ) ≪≫ (EtMV.pullUnit Λ gS).symm) _ ≪≫
    λ_ _

end Kun

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_MomentA_Sw =====
section

/-!
# S4-MomentA, file 1: towers of affine lines over a compactified base, and their swap

For `d : Cpt gS` (a compactification of `gS : S ⟶ Spec K`) the tower `ovX d k = A¹ ×_K (A¹ ×_K (⋯ ×_K S))` with its
structure map `ovf d k` and compactification `ovCpt d k` (`ovData`, the pattern of `AnData`).
* `pb12`, **`prodSwap12 c0 c d : CptIso (c0.prod (c.prod d)) (c.prod (c0.prod d))`**;
* `prodPt d : CptIso (d.prod (Cpt.ofProper (𝟙 _))) d`;
* **`thD d k : CptIso (d.prod (An.cpt K k)) (ovCpt d k)`** over `𝟙`: `S ×_K A^k ≅ A^1 ×_K ⋯ ×_K S`, with the coordinate
  rules `th_zero`, `th_fst` (first coordinate), `th_snd` (recursion).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

universe u

section Swap

variable {X0 X Y B : Scheme.{u}} (f0 : X0 ⟶ B) (f : X ⟶ B) (g : Y ⟶ B) {h : pullback f g ⟶ B}
  {k : pullback f0 g ⟶ B} (hh : h = pullback.snd f g ≫ g) (hk : k = pullback.snd f0 g ≫ g)

/-- `X₀ ×_B (X ×_B Y) ⟶ X ×_B (X₀ ×_B Y)`. -/
def pb12Hom : pullback f0 h ⟶ pullback f k :=
  pullback.lift (pullback.snd _ _ ≫ pullback.fst _ _)
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _)
      (by rw [pullback.condition, hh, Category.assoc]))
    (by rw [hk, Category.assoc, pullback.condition, pullback.lift_snd_assoc, Category.assoc])

@[reassoc]
theorem pb12Hom_fst : pb12Hom f0 f g hh hk ≫ pullback.fst _ _ = pullback.snd _ _ ≫ pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem pb12Hom_snd_fst :
    pb12Hom f0 f g hh hk ≫ pullback.snd _ _ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  rw [pb12Hom, pullback.lift_snd_assoc, pullback.lift_fst]

@[reassoc]
theorem pb12Hom_snd_snd :
    pb12Hom f0 f g hh hk ≫ pullback.snd _ _ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd _ _ := by
  rw [pb12Hom, pullback.lift_snd_assoc, pullback.lift_snd]

theorem pb12Hom_comp : pb12Hom f0 f g hh hk ≫ pb12Hom f f0 g hk hh = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, pb12Hom_fst, pb12Hom_snd_fst, Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pb12Hom_snd_fst, pb12Hom_fst, Category.id_comp]
    · rw [Category.assoc, Category.assoc, pb12Hom_snd_snd, pb12Hom_snd_snd, Category.id_comp]

/-- **`X₀ ×_B (X ×_B Y) ≅ X ×_B (X₀ ×_B Y)`.** -/
def pb12 : pullback f0 h ≅ pullback f k where
  hom := pb12Hom f0 f g hh hk
  inv := pb12Hom f f0 g hk hh
  hom_inv_id := pb12Hom_comp f0 f g hh hk
  inv_hom_id := pb12Hom_comp f f0 g hk hh

theorem pb12_hom : (pb12 f0 f g hh hk).hom = pb12Hom f0 f g hh hk := rfl

/-- Two maps into `X ×_B (X₀ ×_B Y)` agree when all three coordinates do. -/
theorem hom_ext12 {T : Scheme.{u}} {a b : T ⟶ pullback f k} (h1 : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _)
    (h2 : a ≫ pullback.snd _ _ ≫ pullback.fst _ _ = b ≫ pullback.snd _ _ ≫ pullback.fst _ _)
    (h3 : a ≫ pullback.snd _ _ ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ ≫ pullback.snd _ _) : a = b := by
  apply pullback.hom_ext h1
  apply pullback.hom_ext
  · simpa only [Category.assoc] using h2
  · simpa only [Category.assoc] using h3

end Swap

section Cpts

variable {B X0 X Y : Scheme.{u}} {f0 : X0 ⟶ B} {f : X ⟶ B} {g : Y ⟶ B} (c0 : Cpt f0) (c : Cpt f) (d : Cpt g)

@[reassoc]
theorem pr_j_fst : (c.prod d).j ≫ pullback.fst (c.i ≫ c.fbar) (d.i ≫ d.fbar) = pullback.fst f g ≫ c.j :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem pr_j_snd : (c.prod d).j ≫ pullback.snd (c.i ≫ c.fbar) (d.i ≫ d.fbar) = pullback.snd f g ≫ d.j :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem pr_i_fst : (c.prod d).i ≫ pullback.fst c.fbar d.fbar = pullback.fst (c.i ≫ c.fbar) (d.i ≫ d.fbar) ≫ c.i :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem pr_i_snd : (c.prod d).i ≫ pullback.snd c.fbar d.fbar = pullback.snd (c.i ≫ c.fbar) (d.i ≫ d.fbar) ≫ d.i :=
  pullback.lift_snd _ _ _

/-- The structure map of the closure of a product. -/
theorem prod_i_fbar : (c.prod d).i ≫ (c.prod d).fbar =
    pullback.snd (c.i ≫ c.fbar) (d.i ≫ d.fbar) ≫ d.i ≫ d.fbar :=
  (pr_i_snd_assoc c d d.fbar)

/-- **The swap `c₀ × (c × d) ≅ c × (c₀ × d)`** of compactifications over `B`. -/
def prodSwap12 : CptIso (c0.prod (c.prod d)) (c.prod (c0.prod d)) where
  eX := pb12 f0 f g rfl rfl
  eB := Iso.refl B
  eZ := pb12 (c0.i ≫ c0.fbar) (c.i ≫ c.fbar) (d.i ≫ d.fbar) (prod_i_fbar c d) (prod_i_fbar c0 d)
  eP := pb12 c0.fbar c.fbar d.fbar rfl rfl
  hj := by
    rw [pb12_hom, pb12_hom]
    refine hom_ext12 _ _ _ ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, pb12Hom_fst, pr_j_fst, pb12Hom_fst_assoc, pr_j_snd_assoc, pr_j_fst]
    · rw [Category.assoc, Category.assoc, pb12Hom_snd_fst, pr_j_fst, pr_j_snd_assoc, pr_j_fst,
        pb12Hom_snd_fst_assoc]
    · rw [Category.assoc, Category.assoc, pb12Hom_snd_snd, pr_j_snd_assoc, pr_j_snd, pr_j_snd_assoc, pr_j_snd,
        pb12Hom_snd_snd_assoc]
  hi := by
    rw [pb12_hom, pb12_hom]
    refine hom_ext12 _ _ _ ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, pb12Hom_fst, pr_i_fst, pb12Hom_fst_assoc, pr_i_snd_assoc, pr_i_fst]
    · rw [Category.assoc, Category.assoc, pb12Hom_snd_fst, pr_i_fst, pr_i_snd_assoc, pr_i_fst,
        pb12Hom_snd_fst_assoc]
    · rw [Category.assoc, Category.assoc, pb12Hom_snd_snd, pr_i_snd_assoc, pr_i_snd, pr_i_snd_assoc, pr_i_snd,
        pb12Hom_snd_snd_assoc]
  hf := by
    rw [Iso.refl_hom, Category.comp_id, pb12_hom]
    exact (pb12Hom_snd_snd_assoc c0.fbar c.fbar d.fbar rfl rfl d.fbar).symm

/-- **`d × (trivial compactification of the base) ≅ d`.** -/
def prodPt : CptIso (d.prod (Cpt.ofProper (𝟙 B))) d where
  eX := @asIso _ _ _ _ (pullback.fst g (𝟙 B)) (pullback_fst_iso_of_right_iso _ _)
  eB := Iso.refl B
  eZ :=
    haveI : IsIso (𝟙 B ≫ 𝟙 B) := inferInstance
    @asIso _ _ _ _ (pullback.fst (d.i ≫ d.fbar) (𝟙 B ≫ 𝟙 B)) (pullback_fst_iso_of_right_iso _ _)
  eP := @asIso _ _ _ _ (pullback.fst d.fbar (𝟙 B)) (pullback_fst_iso_of_right_iso _ _)
  hj := pr_j_fst d (Cpt.ofProper (𝟙 B))
  hi := pr_i_fst d (Cpt.ofProper (𝟙 B))
  hf := (Category.comp_id _).trans (pullback.condition (f := d.fbar) (g := 𝟙 B)).symm

end Cpts

section ProdX

end ProdX

section Tower

end Tower

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_FourierA_P8Ab1 =====
section

/-!
# S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`

`A^1 = An K 1`, `A^2 = An K 2 = A^1 ×_K A^1` (S4-EtCompact `An`), coordinates `T1` (base) and `T2` (fibre of
`An.proj K 1`), constants `c_j ∈ Γ(Spec K, ⊤)`.
* `h_eq_zero_of_isZero`, `subsingleton_hc_of_isZero`: cohomology of a zero sheaf vanishes;
* `isZero_rshriek_lpsiLin_unit`: `R^q pr_! L_psi(g + t·h) = 0` for every `q` when `h` is a unit;
* `hc_an_lt`: low degrees of the one-row Leray for `A^(n+1) ⟶ A^n`;
* `kerA1 c = L_psi(c·T)` on `A^1`, **`subsingleton_hc_an1`**: `H^k_c(A^1, L_psi(c·T)) = 0` for `c ≠ 0`;
* `kerA2 c1 c2 = L_psi(c1·T1 + c2·T2)` on `A^2` (used in part 7b).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C3

section Zero

variable {Λ : Type} [CommRing Λ]

theorem isUnit_of_ne_zero_specK {K : Type} [Field K] (c : Γ(Spec (CommRingCat.of K), ⊤)) (hc : c ≠ 0) :
    IsUnit c := by
  let e := Scheme.ΓSpecIso (CommRingCat.of K)
  have h1 : e.hom.hom c ≠ 0 := fun h2 => hc (by rw [← e.hom_inv_id_apply c, h2, map_zero])
  have h2 : IsUnit (e.inv.hom (e.hom.hom c)) := (IsUnit.mk0 _ h1).map e.inv.hom
  rwa [e.hom_inv_id_apply] at h2

end Zero

section Unit

end Unit

section An

end An

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_MomentA_A2z =====
section

/-!
# S4-MomentA, file 24: the coordinates of `a2Iso`

`a2Iso^♯ z₀ = T1A`, `a2Iso^♯ z₁ = T2A` (`Lisse2D.zc` against the tower coordinates of `A²`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial TensorProduct

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth
  RamanujanPetersson.FourierA RamanujanPetersson.EtPD2B RamanujanPetersson.EtFinite

variable (K : Type) [Field K]

theorem a2AlgEquiv_X0 : a2AlgEquiv K (MvPolynomial.X 0) = (1 : K[X]) ⊗ₜ[K] (X : K[X]) := by
  simp [a2AlgEquiv, MvPolynomial.finSuccEquiv_X_zero]

theorem a2AlgEquiv_X1 : a2AlgEquiv K (MvPolynomial.X 1) = (X : K[X]) ⊗ₜ[K] (1 : K[X]) := by
  rw [show (1 : Fin 2) = Fin.succ 0 from rfl]
  simp only [a2AlgEquiv, AlgEquiv.trans_apply]
  rw [MvPolynomial.finSuccEquiv_X_succ]
  simp

theorem a2Iso_hom_eq : (a2Iso K).hom = a2Pb K ≫ (pullbackSpecIso K K[X] K[X]).hom ≫
    Spec.map (CommRingCat.ofHom (a2AlgEquiv K).toRingEquiv.toRingHom) := rfl

theorem a2Pb_fst : a2Pb K ≫ pullback.fst _ _ = pullback.fst (A1.toSpecK K) (An.toSpecK K 1) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem a2Pb_snd : a2Pb K ≫ pullback.snd _ _ =
    pullback.snd (A1.toSpecK K) (An.toSpecK K 1) ≫ pullback.fst (A1.toSpecK K) (𝟙 _) :=
  pullback.lift_snd _ _ _

/-- `a2Iso` is a morphism over `Spec K`. -/
theorem a2Iso_toSpecK : (a2Iso K).hom ≫ AnP.toSpecK K 2 = An.toSpecK K 2 := by
  have h : ((a2AlgEquiv K).toRingEquiv.toRingHom).comp (algebraMap K (MvPolynomial (Fin 2) K)) =
      algebraMap K (K[X] ⊗[K] K[X]) := (a2AlgEquiv K).toAlgHom.comp_algebraMap
  rw [a2Iso_hom_eq, Category.assoc, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h,
    pullbackSpecIso_hom_base, ← Category.assoc, a2Pb_fst, ← a1_toSpecK_eq]
  exact (pullback.condition (f := A1.toSpecK K) (g := An.toSpecK K 1)).trans (An.proj_toSpecK K 1)

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Mdt =====
section

/-!
# S4-MomentA, file 27: the data of the fourth moment

The four rows `G, G, Ḡ, Ḡ` as a family over the tower model of `A²`:
`momFn N e j = famFn (±T^N) (±T) (±T^e) T1A T2A` and `momM F j = F, F, F^∨, F^∨, ...`
(sign `+` for `j < 2`), with the hypotheses of the chain `chainK`:
`mom_hv` (rows only in degree 1), `mom_hG` (free stalks of the rows), `mom_hM` (free stalks of `M j`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtCupA RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.FourierA RamanujanPetersson.EtPD2B RamanujanPetersson.EtPBC.C4

section Dat

end Dat

section Hyp

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ' : ((l ^ m : ℕ) : Λ) = 0) (F : EtSh Λ (A1 K)) (N e : ℕ) (hN : 1 < N) (he : e < N) (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1)) (hFb : EtH2W.UpperTriv K F (N : ℚ))

omit [IsAlgClosed K] in
theorem lft_a2 : LocallyOfFiniteType ((a2Iso K).hom ≫ AnP.toSpecK K 2) := by
  rw [a2Iso_toSpecK]; exact (EtPBC.an_noeth_loft K 2).2

end Hyp

end RamanujanPetersson.MomentA

end

end


