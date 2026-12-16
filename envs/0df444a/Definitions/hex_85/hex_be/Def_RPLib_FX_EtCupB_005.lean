-- Prove2me | Definitions.hex_85.hex_be.Def_RPLib_FX_EtCupB_005
-- name    : RPLib_FX_EtCupB_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:08:43.763899+00:00
-- url     : https://prove2.me/theorems/85be7a0c-57cb-5365-870d-ded14bd2942e
-- title:
--   Duality for the cup pairing on the affine line, library file 005
-- statement:
--   File 005 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_HcL`: S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear
--   * `S4.Def_RP_EtH2C_ExtC`: S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`
--   * `S4.Def_RP_EtH2C_Up`: S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_9f.hex_c6.Def_RPLib_FX_Lisse2D_060

/-!
# Duality for the cup pairing on the affine line, library file 005

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_HcL`: S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear
* `S4.Def_RP_EtH2C_ExtC`: S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`
* `S4.Def_RP_EtH2C_Up`: S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_HcL =====
section

/-!
# S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear

`hcMapU_smul'` and the bundled `hcMapUL c a n : H^n_c(X, F) →ₗ[Λ] H^n_c(X, G)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtLin

universe u

section Smul

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- `hcMapU` as a `Λ`-linear map. -/
def hcMapUL {F G : EtSh Λ X} (a : F ⟶ G) (n : ℕ) : c.Hc Λ Set.univ F n →ₗ[Λ] c.Hc Λ Set.univ G n where
  toFun := hcMapU Λ c a n
  map_add' := map_add _
  map_smul' r x := by
    rw [hcMapU_apply, hcMapU_apply]
    exact Ext.smul_comp x _ (add_zero n) r

theorem hcMapUL_apply {F G : EtSh Λ X} (a : F ⟶ G) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapUL c a n x = hcMapU Λ c a n x := rfl

end Smul

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ExtC =====
section

/-!
# S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`

`j : U ⟶ X` an open immersion, `G` an etale sheaf on `U`, `I = Injective.under G`, `Q = I/G`,
`0 → j_* G → j_* I → J → 0` (`presA`, `J = im(j_* I → j_* Q)`).
* `flatU j a : Λ_U ⟶ F` for `a : Λ_X ⟶ j_* F` (restriction, `Λ_U ≅ j^* Λ_X`, counit);
* **`resPush_deltaA`**: `resPush (δ_A y) = δ_U (flatU (y ≫ ι_J))` for `y : Λ_X ⟶ J`
  (`Ext.mapExactFunctor_extClass`, `extClass_naturality` along the counit map `j^*(presA) ⟶ injPres G`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- The counit map from the restricted `presA` to the injective presentation of `G`. -/
def presAMap (G : EtSh Λ U) :
    (LerayG.presA (push j Λ) G).map (res j Λ) ⟶ injPres G where
  τ₁ := (resAdj j Λ).counit.app G
  τ₂ := (resAdj j Λ).counit.app (Injective.under G)
  τ₃ := (res j Λ).map (Abelian.image.ι (LerayG.pushπ (push j Λ) G)) ≫
    (resAdj j Λ).counit.app (LerayG.Qt G)
  comm₁₂ := ((resAdj j Λ).counit.naturality (Injective.ι G)).symm
  comm₂₃ := by
    change _ = (res j Λ).map (Abelian.factorThruImage _) ≫ (res j Λ).map (Abelian.image.ι _) ≫ _
    rw [← Category.assoc, ← Functor.map_comp, Abelian.image.fac]
    exact ((resAdj j Λ).counit.naturality (cokernel.π (Injective.ι G))).symm

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Up =====
section

/-!
# S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`

`G` lisse on `A¹_k` (`k` algebraically closed over `𝔽_q`) with `fibRep G = ρ ∘ φ` for a representation `ρ` of
`π₁(R_fin, 𝔽_q(T))` on the stalk with open kernel. **`card_hc2_le_coinv`**: `|H²_c(A¹, G)| ≤ |Coinvariants ρ_G|`.
Chain: `card_hc2_le_H2K` (E2 + count), `card_H2K_congr`, `card_h2K_A1_le` (K3), `card_coinv_top`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtPi1Geo RamanujanPetersson.PerfectCx CurveCoh
  RamanujanPetersson.Places

/-- `H2K` depends on the representation only up to equality. -/
theorem card_H2K_congr {Λ G M S : Type} [CommRing Λ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M]
    [Module Λ M] {ρ₁ ρ₂ : Representation Λ G M} (h : ρ₁ = ρ₂) (Γ : Subgroup G) (I : S → Subgroup G)
    (hρ₁ : IsOpen (ρ₁.ker : Set G)) (hρ₂ : IsOpen (ρ₂.ker : Set G)) :
    Nat.card (H2K ρ₁ Γ I hρ₁) = Nat.card (H2K ρ₂ Γ I hρ₂) := by
  subst h
  rfl

/-- Coinvariants over `⊤` are the coinvariants. -/
theorem coinv_ker_top {Λ G V : Type} [CommRing Λ] [Group G] [AddCommGroup V] [Module Λ V]
    (ρ : Representation Λ G V) :
    Representation.Coinvariants.ker (ρ.comp (⊤ : Subgroup G).subtype) = Representation.Coinvariants.ker ρ := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, x⟩, rfl⟩
    exact Representation.Coinvariants.sub_mem_ker g.1 x
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, x⟩, rfl⟩
    exact Representation.Coinvariants.sub_mem_ker (ρ := ρ.comp (⊤ : Subgroup G).subtype) ⟨g, trivial⟩ x

theorem card_coinv_top {Λ G V : Type} [CommRing Λ] [Group G] [AddCommGroup V] [Module Λ V]
    (ρ : Representation Λ G V) :
    Nat.card (Representation.Coinvariants (ρ.comp (⊤ : Subgroup G).subtype)) =
      Nat.card (Representation.Coinvariants ρ) :=
  Nat.card_congr (Submodule.quotEquivOfEq _ _ (coinv_ker_top ρ)).toEquiv

end RamanujanPetersson.EtH2C

end

end


