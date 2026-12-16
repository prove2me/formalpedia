-- Prove2me | Definitions.hex_74.hex_1d.Def_RPLib_FX_EtCupB_026
-- name    : RPLib_FX_EtCupB_026
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T12:03:12.117475+00:00
-- url     : https://prove2.me/theorems/741d757d-2165-54b5-b9d2-0ddfa536bae9
-- title:
--   Duality for the cup pairing on the affine line, library file 026
-- statement:
--   File 026 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupB_T1`: S4-EtCup-B, file 4: **an extension `0 → Λ → W → N₁ → 0` on `A¹` with zero connecting map `H¹_c(N₁) → H²_c(Λ)` splits**
--   * `S4.Def_RP_EtCupB_Lft`: S4-EtCup-B, file 10 (step D on `P¹`): a map `j_! N₁ ⟶ Q'` killed by `R¹` lifts
--   * `S4.Def_RP_EtCupB_RowP`: S4-EtCup-B, file 12 (steps A + C + D on `P¹ × P¹`)
--   * `S4.Def_RP_EtCupB_InA`: S4-EtCup-B, file 34: injectivity of the cup product on `A¹`
--   * `S4.Def_RP_EtCupB_Abp`: S4-EtCup-B, file 39: ABS-PERF, the degree-1 duality on `A¹`
--   * `S4.Def_RP_EtCupB_Cab`: S4-EtCup-B, file 54: ABS-PERF for S4-EtCup-A's `cupAbs`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_f2.hex_10.Def_RPLib_FX_EtCupB_021
import Definitions.hex_a4.hex_65.Def_RPLib_FX_EtCupB_025

/-!
# Duality for the cup pairing on the affine line, library file 026

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCupB_T1`: S4-EtCup-B, file 4: **an extension `0 → Λ → W → N₁ → 0` on `A¹` with zero connecting map `H¹_c(N₁) → H²_c(Λ)` splits**
* `S4.Def_RP_EtCupB_Lft`: S4-EtCup-B, file 10 (step D on `P¹`): a map `j_! N₁ ⟶ Q'` killed by `R¹` lifts
* `S4.Def_RP_EtCupB_RowP`: S4-EtCup-B, file 12 (steps A + C + D on `P¹ × P¹`)
* `S4.Def_RP_EtCupB_InA`: S4-EtCup-B, file 34: injectivity of the cup product on `A¹`
* `S4.Def_RP_EtCupB_Abp`: S4-EtCup-B, file 39: ABS-PERF, the degree-1 duality on `A¹`
* `S4.Def_RP_EtCupB_Cab`: S4-EtCup-B, file 54: ABS-PERF for S4-EtCup-A's `cupAbs`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupB_T1 =====
section

/-!
# S4-EtCup-B, file 4: **an extension `0 → Λ → W → N₁ → 0` on `A¹` with zero connecting map `H¹_c(N₁) → H²_c(Λ)` splits**

`Λ` finite, self-injective, killed by `l^m`. If `x ∘ [j_! S] = 0` for all `x ∈ Ext¹(Λ_P, j_! N₁)` then
`H²_c(Λ) → H²_c(W)` is injective (`hcMapU_injective_of_extClass`), hence `Λ = Λ_{π₁} → W_{π₁}` is injective
(`cG_natural`, `cG_bijective'`); a retraction of it composed with `q_W : W → (W_{π₁})_X` splits `S`:
**`exists_retraction`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial Abelian

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtH2C GenBr

section Les

universe u

end Les

section Split

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ]

include Fq in
/-- **T1**: an extension of a lisse `N₁` by `Λ` on `A¹` whose connecting map `H¹_c(N₁) → H²_c(Λ)` is zero splits. -/
theorem exists_retraction [Finite Λ] [Module.Injective Λ Λ] {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hm : 0 < m)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) {W N₁ : EtSh Λ (A1 k)} (hN : IsLisse Λ N₁) {f : unitSh Λ (A1 k) ⟶ W}
    {g : W ⟶ N₁} {hfg : f ≫ g = 0} (hS : (ShortComplex.mk f g hfg).ShortExact)
    (h : ∀ x : Ext (unitSh Λ (A1.cpt k).P) (((A1.cpt k).ext Λ).obj N₁) 1,
      x.comp (hS.map_of_exact ((A1.cpt k).ext Λ)).extClass rfl = 0) :
    ∃ r : W ⟶ unitSh Λ (A1 k), f ≫ r = 𝟙 _ := by
  let FK := FractionRing k[X]
  have : Fact l.Prime := ⟨hl⟩
  have hl0 := cast_l_ne_zero p Fq k hl hlp
  have hW : IsLisse Λ W := isLisse_of_ext' isLisse_unitSh hN hS
  have hinj : Function.Injective (hcMapU Λ (A1.cpt k) f 2) := hcMapU_injective_of_extClass (A1.cpt k) hS 1 h
  have hc : Function.Injective (coinvMapG k FK isLisse_unitSh hW f).hom := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨x, rfl⟩ := (cG_bijective' p Fq k FK (unitSh Λ (A1 k)) isLisse_unitSh hl hlp hm hΛ).2 v
    rw [← cG_natural k FK isLisse_unitSh hW f hl0 hm hΛ] at hv
    have h1 := (injective_iff_map_eq_zero _).1 (cG_bijective' p Fq k FK W hW hl hlp hm hΛ).1 _ hv
    rw [(injective_iff_map_eq_zero _).1 hinj _ h1, map_zero]
  obtain ⟨r₀, hr₀⟩ := Module.Injective.out (coinvMapG k FK isLisse_unitSh hW f).hom hc (coinvUnit k FK).hom
  refine ⟨qG k FK W hW ≫ constMap (A1 k) (ModuleCat.ofHom r₀), ?_⟩
  have h2 : coinvMapG k FK isLisse_unitSh hW f ≫ ModuleCat.ofHom r₀ = coinvUnit k FK :=
    ModuleCat.hom_ext (LinearMap.ext hr₀)
  have h3 := congrArg (· ≫ constMap (A1 k) (ModuleCat.ofHom r₀)) (qG_natural k FK isLisse_unitSh hW f)
  refine (Category.assoc _ _ _).symm.trans (h3.symm.trans ((Category.assoc _ _ _).trans ?_))
  rw [← qG_unitSh_coinvUnit k FK, ← h2]
  exact congrArg (qG k FK (unitSh Λ (A1 k)) isLisse_unitSh ≫ ·) ((cS k Λ).map_comp _ _).symm

end Split

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Lft =====
section

/-!
# S4-EtCup-B, file 10 (step D on `P¹`): a map `j_! N₁ ⟶ Q'` killed by `R¹` lifts

* `exists_pull_ses` (generic, `L ⊣ R` with `R` exact and unit isomorphisms): for a short exact `S'`, `α : L A ≅ S'.X₁` and
  `τ : L N ⟶ S'.X₃` there are a short exact `0 ⟶ A ⟶ W ⟶ N ⟶ 0` and `u : L W ⟶ S'.X₂` over `α`, `τ`;
* `extClass_comp_eq_zero_of_mk₀`: naturality of extension classes against an isomorphism on the sub;
* **`exists_lift_of_rder`** (step D): on `A¹ ⊆ P¹`, `N₁` lisse, `S'` short exact on `P¹` with `S'.X₁ ≅ j_! Λ`,
  `τ : j_! N₁ ⟶ S'.X₃` with `R¹ fbar_*(τ) = 0` lifts to `S'.X₂`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.EtMV

section Gen

universe w

end Gen

section A1

variable (p : ℕ) [Fact p.Prime] (Fq k : Type) [Field Fq] [Fintype Fq] [CharP Fq p]
  [DecidableEq (RatFunc Fq)] [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k]
  {Λ : Type} [CommRing Λ]

include Fq in
/-- **Step D on `P¹`**: a map `τ : j_! N₁ ⟶ S'.X₃` (`N₁` lisse on `A¹`, `S'` short exact on `P¹` with `S'.X₁ ≅ j_! Λ`) with
`R¹ fbar_*(τ) = 0` lifts to `S'.X₂`. -/
theorem exists_lift_of_rder [Finite Λ] [Module.Injective Λ Λ] {l m : ℕ} (hl : l.Prime)
    (hlp : l ≠ p) (hm : 0 < m) (hΛ : ((l ^ m : ℕ) : Λ) = 0) {N₁ : EtSh Λ (A1 k)} (hN : IsLisse Λ N₁)
    {S' : ShortComplex (EtSh Λ (A1.cpt k).P)} (hS' : S'.ShortExact)
    (α : ((A1.cpt k).ext Λ).obj (unitSh Λ (A1 k)) ≅ S'.X₁) (τ : ((A1.cpt k).ext Λ).obj N₁ ⟶ S'.X₃)
    (hτ : ((push (A1.cpt k).fbar Λ).rightDerived 1).map τ = 0) :
    ∃ r : ((A1.cpt k).ext Λ).obj N₁ ⟶ S'.X₂, r ≫ S'.g = τ := by
  have : LocallyOfFiniteType (A1.cpt k).fbar := inferInstance
  let adj := extAdj (Λ := Λ) (A1.cpt k) (A1.cpt k).fbar _ rfl
  have : ∀ G, IsIso (adj.unit.app G) := isIso_extAdj_unit (Λ := Λ) (A1.cpt k) (A1.cpt k).fbar _ rfl
  obtain ⟨W, f, g, hfg, hS, u, hu1, hu2⟩ := exists_pull_ses adj hS' α τ
  let φ : (ShortComplex.mk f g hfg).map ((A1.cpt k).ext Λ) ⟶ S' :=
    { τ₁ := α.hom, τ₂ := u, τ₃ := τ, comm₁₂ := hu1.symm, comm₂₃ := hu2 }
  have : IsIso φ.τ₁ := (inferInstance : IsIso α.hom)
  obtain ⟨r, hr⟩ := exists_retraction p Fq k hl hlp hm hΛ hN hS fun x =>
    extClass_comp_eq_zero_of_mk₀ (hS.map_of_exact ((A1.cpt k).ext Λ)) hS' φ 1 x (by
      have := unitSh_projective_spec k Λ
      exact comp_mk₀_eq_zero_of_rightDerived (pullAdj (A1.cpt k).fbar Λ) (pullUnit Λ (A1.cpt k).fbar).symm 0 τ hτ x)
  let s := ShortComplex.Splitting.ofExactOfRetraction _ hS.exact r hr hS.epi_g
  have hs : s.s ≫ g = 𝟙 N₁ := s.s_g
  refine ⟨((A1.cpt k).ext Λ).map s.s ≫ u, ?_⟩
  rw [Category.assoc, hu2, ← Functor.map_comp_assoc, hs, CategoryTheory.Functor.map_id, Category.id_comp]

end A1

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_RowP =====
section

/-!
# S4-EtCup-B, file 12 (steps A + C + D on `P¹ × P¹`)

`π := prodPr c c` (second projection of `c.P ×_S c.P`), `Δ := dP c`.
* **`exists_diag_lift`** (on `A¹ ⊆ P¹`): if `a : N₁ ⟶ R¹pr2_!E` dies in `R²` along `D : E_! ⟶ Δ_*(j_!Λ)` and
  `σ : j_! N₁ ⟶ π_*(I/E_!)` lifts `j_! a ≫ keyIso⁻¹`, then `σ` followed by `π_*(I/E_! ⟶ I''/Δ_*(j_!Λ))` lifts to `π_* I''`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtPBC.EtMV

attribute [local instance 2000] etale_cj isProper_ccfbar isClosedImmersion_cci
attribute [local instance 2100] etale_ccj

section A1

variable (p : ℕ) [Fact p.Prime] (Fq k : Type) [Field Fq] [Fintype Fq] [CharP Fq p]
  [DecidableEq (RatFunc Fq)] [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k]
  {Λ : Type} [CommRing Λ]

include Fq in
/-- **Steps A + C + D**: the pushed class lifts to `π_* I''`. -/
theorem exists_diag_lift [Finite Λ] [Module.Injective Λ Λ] {l m : ℕ} (hl : l.Prime)
    (hlp : l ≠ p) (hm : 0 < m) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (gZ : (A1.cpt k).Z ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : (A1.cpt k).Z, IsClosed ({x} : Set (A1.cpt k).Z) → x ∉ Set.range (A1.cpt k).j →
      PBCGood Λ (prZ (A1.cpt k) (A1.cpt k)) (geomPtAt x))
    (E : EtSh Λ (pullback (A1.toSpecK k) (A1.toSpecK k)))
    (hE : ∀ q : ℕ, q ≠ 1 → IsZero ((((A1.cpt k).baseChange (A1.toSpecK k)).Rshriek Λ q).obj E))
    {N₁ : EtSh Λ (A1 k)} (hN : IsLisse Λ N₁)
    (a : N₁ ⟶ (((A1.cpt k).baseChange (A1.toSpecK k)).Rshriek Λ 1).obj E)
    (D : (((A1.cpt k).prod (A1.cpt k)).ext Λ).obj E ⟶
      (push (dP (A1.cpt k)) Λ).obj (((A1.cpt k).ext Λ).obj (unitSh Λ (A1 k))))
    (h : ((A1.cpt k).Rshriek Λ 1).map a ≫ (relLerayIso (A1.cpt k) (A1.cpt k) gZ hP E 1 hE 1).inv ≫
      ((push ((A1.cpt k).prod (A1.cpt k)).fbar Λ).rightDerived (1 + 1)).map D = 0)
    (P' : InjectiveResolution ((push (dP (A1.cpt k)) Λ).obj (((A1.cpt k).ext Λ).obj (unitSh Λ (A1 k)))))
    (Φ : (injectiveResolution ((((A1.cpt k).prod (A1.cpt k)).ext Λ).obj E)).cocomplex ⟶ P'.cocomplex)
    (hΦ : (injectiveResolution ((((A1.cpt k).prod (A1.cpt k)).ext Λ).obj E)).ι.f 0 ≫ Φ.f 0 = D ≫ P'.ι.f 0)
    (ψ : Qc (injectiveResolution ((((A1.cpt k).prod (A1.cpt k)).ext Λ).obj E)) ⟶ Qc P')
    (hψ : cokernel.π ((injectiveResolution ((((A1.cpt k).prod (A1.cpt k)).ext Λ).obj E)).ι.f 0) ≫ ψ =
      Φ.f 0 ≫ cokernel.π (P'.ι.f 0))
    [PreservesFiniteLimits (push (prodPr (A1.cpt k) (A1.cpt k)) Λ)]
    (σ : ((A1.cpt k).ext Λ).obj N₁ ⟶ (push (prodPr (A1.cpt k) (A1.cpt k)) Λ).obj
      (Qc (injectiveResolution ((((A1.cpt k).prod (A1.cpt k)).ext Λ).obj E))))
    (hσ : σ ≫ dl (push (prodPr (A1.cpt k) (A1.cpt k)) Λ)
      (injectiveResolution ((((A1.cpt k).prod (A1.cpt k)).ext Λ).obj E)) =
        ((A1.cpt k).ext Λ).map a ≫ (keyIso (A1.cpt k) (A1.cpt k) gZ hP 1 E).inv) :
    ∃ r : ((A1.cpt k).ext Λ).obj N₁ ⟶ (push (prodPr (A1.cpt k) (A1.cpt k)) Λ).obj (P'.cocomplex.X 0),
      r ≫ (push (prodPr (A1.cpt k) (A1.cpt k)) Λ).map (cokernel.π (P'.ι.f 0)) =
        σ ≫ (push (prodPr (A1.cpt k) (A1.cpt k)) Λ).map ψ := by
  have : PreservesFiniteLimits (push (A1.cpt k).fbar Λ) :=
    haveI := (pullAdj (A1.cpt k).fbar Λ).rightAdjoint_preservesLimits; inferInstance
  have : (push (prodPr (A1.cpt k) (A1.cpt k)) Λ).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (pullAdj (prodPr (A1.cpt k) (A1.cpt k)) Λ)
  have h1 := row_zero (A1.cpt k) (A1.cpt k) gZ hP E hE a D h
  rw [← hσ] at h1
  have h2 := row_strong (push (prodPr (A1.cpt k) (A1.cpt k)) Λ) (push (A1.cpt k).fbar Λ) D P'
    (isZero_rderPr (A1.cpt k) (A1.cpt k) gZ hP E 1 hE) (diag_acyc (A1.cpt k) _) Φ hΦ ψ hψ 0 σ h1
  exact exists_lift_of_rder p Fq k hl hlp hm hΛ hN
    (presQ_map_shortExact P' (push (prodPr (A1.cpt k) (A1.cpt k)) Λ) (diag_acyc (A1.cpt k) _ 0))
    (diagPrIso (A1.cpt k) _) _ h2

end A1

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_InA =====
section

/-!
# S4-EtCup-B, file 34: injectivity of the cup product on `A¹`

**`cup_inj_A1`**: for `M`, `N` on `A¹`, `N` lisse with free stalks, `M` lisse with `W∞`, `e : M ⊗ N ⟶ Λ` with `curry e` an
isomorphism, a class `v : Λ ⟶ R¹f_!M` with `(v ▷ _) ≫ cupGen … e = 0` is zero.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtPBC.EtMV

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (hlp : l ≠ p) (m : ℕ) (hm : 0 < m) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include Fq hlp hm in
/-- **Injectivity of the cup product on `A¹`.** -/
theorem cup_inj_A1 (M N : EtSh Λ (A1 K)) (hMl : IsLisse Λ M) (hNl : IsLisse Λ N) (hW : EtH2W.WInf K M)
    (hF : ∀ q : ℕ, q ≠ 1 → IsZero (((A1.cpt K).Rshriek Λ q).obj M))
    (hM : FreeClosedStalks Λ (((A1.cpt K).Rshriek Λ 1).obj M)) (hG : FreeClosedStalks Λ N)
    {T : EtSh Λ (Spec (CommRingCat.of K))} (tr : ((A1.cpt K).Rshriek Λ 2).obj (unitSh Λ (A1 K)) ⟶ T) [Mono tr]
    (e : M ⊗ N ⟶ unitSh Λ (A1 K)) (he : IsIso (curry e))
    (hL : FreeClosedStalks Λ (unitSh Λ (Spec (CommRingCat.of K))))
    (v : unitSh Λ (Spec (CommRingCat.of K)) ⟶ ((A1.cpt K).Rshriek Λ 1).obj M)
    (h : (v ▷ ((A1.cpt K).Rshriek Λ 1).obj N) ≫
      cupGen K Λ p l hl m hΛ (𝟙 _) (A1.cpt K) (C2.isTower_A1 K) tr M N hF hM hG e = 0) : v = 0 := by
  have : PreservesFiniteLimits (push (A1.cpt K).fbar Λ) := push_pfl' Λ _
  have : PreservesFiniteLimits (push (prodPr (A1.cpt K) (A1.cpt K)) Λ) := push_pfl' Λ _
  have : Projective (unitSh Λ (Spec (CommRingCat.of K))) := unitSh_projective_spec K Λ
  have h1 := cupGen_zero K Λ p l hl m hΛ (𝟙 _) (A1.cpt K) (C2.isTower_A1 K) M N hF hM hG tr e hL v h
  obtain ⟨s, rfl⟩ := exists_lift_dl (push (A1.cpt K).fbar Λ) (injectiveResolution (((A1.cpt K).ext Λ).obj M)) v
  have hN1 : IsLisse Λ (N ⊗ (pull (A1.toSpecK K) Λ).obj (unitSh Λ (Spec (CommRingCat.of K)))) :=
    hNl.tens (isLisse_unitSh.of_iso (pullUnit Λ (A1.toSpecK K)))
  obtain ⟨Φ, ψ, hΦ, hψ⟩ := exists_desc_ψ (diagD (A1.cpt K) e)
    (injectiveResolution ((((A1.cpt K).prod (A1.cpt K)).ext Λ).obj (boxT Λ M N)))
    (injectiveResolution ((push (dP (A1.cpt K)) Λ).obj (((A1.cpt K).ext Λ).obj (unitSh Λ (A1 K)))))
  have hΛ' : ((l ^ m : ℕ) : Λ) = 0 := by
    have := hΛ 1
    rwa [nsmul_eq_mul, mul_one] at this
  exact dl_eq_zero_geo K Λ p l hl m hΛ (𝟙 _) (A1.cpt K) (C2.isTower_A1 K) M N hG
    ((A1.cpt K).i ≫ (A1.cpt K).fbar ≫ 𝟙 _)
    (fun x hx _ => kunGood Λ K p l hl m hΛ (𝟙 _) (A1.cpt K) (C2.isTower_A1 K) (A1.cpt K) (C2.isTower_A1 K) x hx)
    e he (isIso_unit_ext_A1 K M hMl hW) _ _ _ (Φ.f 0) hΦ ψ hψ s
    (fun σ hσ => exists_diag_lift p Fq K Fact.out hlp hm hΛ' _ _ _
      (fun q hq => isZero_kunRel Λ K p l hl m hΛ (𝟙 _) (A1.cpt K) (C2.isTower_A1 K) M N hG q (hF q hq)) hN1 _ _
      h1 _ Φ hΦ ψ hψ σ hσ)

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Abp =====
section

/-!
# S4-EtCup-B, file 39: ABS-PERF, the degree-1 duality on `A¹`

* `A1Hyp K Λ M`: `M` lisse with projective values and free closed stalks, `W∞`, `H^*_c` in degree 1 and free;
* **`bijective_cPair_cupGen_A1`**: for `M`, `N` with `A1Hyp`, `e : M ⊗ N ⟶ Λ` perfect and a mono trace `tr` into a sheaf
  `T ≅ Λ`, the cup pairing `R¹f_!M ⊗ R¹f_!N ⟶ T` is perfect on stalks.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtPBC.EtMV

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (hlp : l ≠ p) (m : ℕ) (hm : 0 < m) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include Fq hlp hm in
/-- **ABS-PERF: the degree-1 duality on `A¹`**. -/
theorem bijective_cPair_cupGen_A1 {M N : EtSh Λ (A1 K)} (hM : A1Hyp K Λ M) (hN : A1Hyp K Λ N)
    {T : EtSh Λ (Spec (CommRingCat.of K))} (tr : ((A1.cpt K).Rshriek Λ 2).obj (unitSh Λ (A1 K)) ⟶ T) [Mono tr]
    (eT : T ≅ unitSh Λ (Spec (CommRingCat.of K))) (e : M ⊗ N ⟶ unitSh Λ (A1 K)) (he : IsIso (curry e))
    (y : ↥(Spec (CommRingCat.of K))) :
    Function.Bijective (cPair (geomPtAt y)
      (cupGen K Λ p l hl m hΛ (𝟙 _) (A1.cpt K) (C2.isTower_A1 K) tr M N hM.van hM.freeR hN.free e)) :=
  bijective_cPair_of_sec hM.freeR hN.freeR eT eT _
    (cupGen K Λ p l hl m hΛ (𝟙 _) (A1.cpt K) (C2.isTower_A1 K) tr N M hN.van hN.freeR hM.free ((tensSwap N M).hom ≫ e))
    (cup_inj_A1 p Fq K Λ l hl hlp m hm hΛ M N hM.proj.isLisse hN.proj.isLisse hM.wInf hM.van hM.freeR hN.free tr e he
      (freeClosedStalks_unitSh _))
    (cup_inj_A1 p Fq K Λ l hl hlp m hm hΛ N M hN.proj.isLisse hM.proj.isLisse hN.wInf hN.van hN.freeR hM.free tr _
      (isIso_curry_swap_lisse (A1.toSpecK K) hM.proj hN.proj e he) (freeClosedStalks_unitSh _)) y

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Cab =====
section

/-!
# S4-EtCup-B, file 54: ABS-PERF for S4-EtCup-A's `cupAbs`

For `M` locally free and lisse on `A¹_K` with `W∞` and `H¹_c(M)`, `H¹_c(M^∨)` finite free:
* `van_abs`: `R^q f_! M = 0` for `q ≠ 1`; `free_abs`: `R¹f_! M` has free stalks;
* **`bijective_cPair_cupAbs`**: `cupAbs : H¹_c(M) ⊗ H¹_c(M^∨) ⟶ Λ(-1)` is a perfect pairing.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtCupA RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.Lisse2D

section Pull

end Pull

section Abs

end Abs

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (l : ℕ)
  [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include Fq hlp hm in
/-- **ABS-PERF: S4-EtCup-A's `cupAbs : H¹_c(A¹, M) ⊗ H¹_c(A¹, M^∨) ⟶ Λ(-1)` is a perfect pairing** for `M` locally free and
lisse with `W∞` (total wildness at `∞`) and `H¹_c(M)`, `H¹_c(M^∨)` finite free. -/
theorem bijective_cPair_cupAbs {M : EtSh Λ (A1 K)} (hM : IsLisseProj Λ M) (hW : EtH2W.WInf K M) (r r' : ℕ)
    (hB : Nonempty (Module.Basis (Fin r) Λ ((A1.cpt K).Hc Λ Set.univ M 1)))
    (hB' : Nonempty (Module.Basis (Fin r') Λ ((A1.cpt K).Hc Λ Set.univ (dualSh M) 1)))
    (hV : ∀ q : ℕ, q ≠ 1 → IsZero (((A1.cpt K).Rshriek Λ q).obj M))
    (hR : FreeClosedStalks Λ (((A1.cpt K).Rshriek Λ 1).obj M)) (hD : FreeClosedStalks Λ (dualSh M))
    (y : ↥(Spec (CommRingCat.of K))) :
    Function.Bijective (cPair (geomPtAt y) (cupAbs K Λ p l hl m hΛ M hV hR hD)) := by
  have he := isIso_curry_evU (A1.toSpecK K) hM
  have h := bijective_cPair_cupGen_A1 p Fq K Λ l hl hlp m hm hΛ (a1Hyp_of_count p Fq K Λ l hl m hΛ hM hW r hB)
    (a1Hyp_of_count p Fq K Λ l hl m hΛ hM.dual (wInf_pair K Λ hM hM.dual (evU M) he hW) r' hB') (trA K Λ p l hl m hΛ)
    (twTrivL K Λ l hl m hΛ (Spec (CommRingCat.of K)) (-1)) (evU M) he y
  exact (congrArg (fun t => Function.Bijective (cPair (geomPtAt y) t))
    (cupG_eq_cupGen K Λ p l hl m hΛ (𝟙 _) (A1.cpt K) (C2.isTower_A1 K) (trA K Λ p l hl m hΛ) M hV hR hD)).mpr h

end RamanujanPetersson.EtCupB

end

end


