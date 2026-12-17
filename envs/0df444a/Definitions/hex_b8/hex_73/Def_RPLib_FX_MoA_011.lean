-- Prove2me | Definitions.hex_b8.hex_73.Def_RPLib_FX_MoA_011
-- name    : RPLib_FX_MoA_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T04:55:11.811974+00:00
-- url     : https://prove2.me/theorems/b873e996-3d86-5404-804d-3c656f57af64
-- title:
--   Katz's fourth-moment reduction, library file 011
-- statement:
--   File 011 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierA_P8Bc2`: S4-FourierA, part 10b: base change for `A^2_S ⟶ S`
--   * `S4.Def_RP_MomentA_A2z`: S4-MomentA, file 24: the coordinates of `a2Iso`
--   * `S4.Def_RP_MomentA_Rws`: S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_74.hex_e0.Def_RPLib_FX_FourC_003
import Definitions.hex_49.hex_85.Def_RPLib_FX_MoA_003
import Definitions.hex_80.hex_7d.Def_RPLib_FX_MoA_005
import Definitions.hex_07.hex_90.Def_RPLib_FX_MoA_006
import Definitions.hex_66.hex_eb.Def_RPLib_FX_MoA_008

/-!
# Katz's fourth-moment reduction, library file 011

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_FourierA_P8Bc2`: S4-FourierA, part 10b: base change for `A^2_S ⟶ S`
* `S4.Def_RP_MomentA_A2z`: S4-MomentA, file 24: the coordinates of `a2Iso`
* `S4.Def_RP_MomentA_Rws`: S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierA_P8Bc2 =====
section

/-!
# S4-FourierA, part 10b: base change for `A^2_S ⟶ S`

* `bcAn2Iso`: `g^* R^q c_! F ≅ R^q c'_! ((1 × g)^* F)` for `c = (An.cpt K 2).baseChange gS` and
  `c' = (An.cpt K 2).baseChange (g ≫ gS)` (S4-EtPBC-C3 `bcIsoBC` along the tower `A^2_S ⟶ S`, then `bcbcIso`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : S' ⟶ S) [LocallyOfFiniteType (g ≫ gS)]

/-- **Base change for `A^2_S ⟶ S`**: `g^* R^q c_! F ≅ R^q c'_! ((1 × g)^* F)`. -/
def bcAn2Iso (q : ℕ) (F : EtSh Λ (pullback (An.toSpecK K 2) gS)) :
    (pull g Λ).obj ((((An.cpt K 2).baseChange gS).Rshriek Λ q).obj F) ≅
      (((An.cpt K 2).baseChange (g ≫ gS)).Rshriek Λ q).obj ((pull (bcMap2 K gS g) Λ).obj F) :=
  bcIsoBC K Λ p l hl m hΛ gS g ((An.cpt K 2).baseChange gS)
      (by
        have h := isTower_baseChange K (An.cpt K 2) (isTower_An K 1) gS
        rwa [Category.comp_id] at h) q F ≪≫
    ((((An.cpt K 2).baseChange gS).baseChange g).Rshriek Λ q).mapIso
      ((pullCongr Λ (bcMap2_eq K gS g)).app F ≪≫
        (pullCompIso Λ (bcbcIso (An.cpt K 2) gS g rfl).eX.hom (bcMap2 K gS g)).app F) ≪≫
    ((cptTr (bcbcIso (An.cpt K 2) gS g rfl) Λ q).app _).symm ≪≫
      (RamanujanPetersson.EtLeray.pullIdIso Λ S').app _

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

theorem a2Iso_zc0 : (a2Iso K).hom.appTop.hom (Lisse2D.zc K 0) = T1A K :=
  calc (a2Iso K).hom.appTop.hom (Lisse2D.zc K 0)
      = (a2Pb K ≫ (pullbackSpecIso K K[X] K[X]).hom).appTop.hom
          ((Spec.map (CommRingCat.ofHom (a2AlgEquiv K).toRingEquiv.toRingHom)).appTop.hom
            (γA (MvPolynomial (Fin 2) K) (MvPolynomial.X 0))) := by
        rw [a2Iso_hom_eq, ← Category.assoc, appTop_comp_apply]
    _ = (a2Pb K ≫ (pullbackSpecIso K K[X] K[X]).hom).appTop.hom
          ((Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight :
            K[X] →ₐ[K] K[X] ⊗[K] K[X]) : K[X] →+* K[X] ⊗[K] K[X]))).appTop.hom (γA K[X] X)) := by
        rw [FourierC.specMap_appTop_γA, FourierC.specMap_appTop_γA]
        congr 2
        exact a2AlgEquiv_X0 K
    _ = ((a2Pb K ≫ (pullbackSpecIso K K[X] K[X]).hom) ≫ Spec.map (CommRingCat.ofHom
          ((Algebra.TensorProduct.includeRight : K[X] →ₐ[K] K[X] ⊗[K] K[X]) :
            K[X] →+* K[X] ⊗[K] K[X]))).appTop.hom (γA K[X] X) := (appTop_comp_apply _ _ _).symm
    _ = T1A K := by
        rw [Category.assoc, pullbackSpecIso_hom_snd, a2Pb_snd]; exact appTop_comp_apply _ _ _

theorem a2Iso_zc1 : (a2Iso K).hom.appTop.hom (Lisse2D.zc K 1) = T2A K :=
  calc (a2Iso K).hom.appTop.hom (Lisse2D.zc K 1)
      = (a2Pb K ≫ (pullbackSpecIso K K[X] K[X]).hom).appTop.hom
          ((Spec.map (CommRingCat.ofHom (a2AlgEquiv K).toRingEquiv.toRingHom)).appTop.hom
            (γA (MvPolynomial (Fin 2) K) (MvPolynomial.X 1))) := by
        rw [a2Iso_hom_eq, ← Category.assoc, appTop_comp_apply]
    _ = (a2Pb K ≫ (pullbackSpecIso K K[X] K[X]).hom).appTop.hom
          ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
            K[X] →+* K[X] ⊗[K] K[X]))).appTop.hom (γA K[X] X)) := by
        rw [FourierC.specMap_appTop_γA, FourierC.specMap_appTop_γA]
        congr 2
        exact a2AlgEquiv_X1 K
    _ = ((a2Pb K ≫ (pullbackSpecIso K K[X] K[X]).hom) ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : K[X] →+* K[X] ⊗[K] K[X]))).appTop.hom
          (γA K[X] X) := (appTop_comp_apply _ _ _).symm
    _ = T2A K := by
        rw [Category.assoc, pullbackSpecIso_hom_fst, a2Pb_fst]; rfl

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Rws =====
section

/-!
# S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`

Along `a2Iso : A² ≅ Spec K[z₀, z₁]` (`z₀ ↦ T1A`, `z₁ ↦ T2A`):
* **`rowGIso`**: `a2^*(auxR F N e 1) ≅ R¹ pr_! famSh (famFn X^N X X^e T1A T2A) F`;
* **`rowGbIso`**: `a2^*(auxRbar F N e) ≅ R¹ pr_! famSh (famFn (-X^N) (-X) (-X^e) T1A T2A) F^∨`;
* the transported vanishing `rowG_van`, `rowGb_van` (`q ≠ 1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtCupB
  RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.FourierA
  RamanujanPetersson.EtPD2B

section Fn

end Fn

section Rows

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime]
  (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (N e : ℕ)

theorem bc_g2Fn : (bcM K (AnP.toSpecK K 2) (An.toSpecK K 2) (a2Iso K).hom (a2Iso_toSpecK K)).appTop.hom
    (g2Fn K N e) = fnG K N e :=
  (bcM_famFn K _ _ _ _ _ _ _ _ _).trans (by rw [a2Iso_zc0, a2Iso_zc1])

theorem bc_neg_g2Fn :
    (bcM K (AnP.toSpecK K 2) (An.toSpecK K 2) (a2Iso K).hom (a2Iso_toSpecK K)).appTop.hom
      (-(g2Fn K N e)) = fnGb K N e := by
  rw [map_neg, bc_g2Fn, fnGb, neg_famFn]

end Rows

end RamanujanPetersson.MomentA

end

end


