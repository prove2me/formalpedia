-- Prove2me | Definitions.hex_29.hex_51.Def_RPLib_FX_Lisse2D_005
-- name    : RPLib_FX_Lisse2D_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:38:06.983156+00:00
-- url     : https://prove2.me/theorems/2951acd6-9bef-5c1f-abc8-40736b2c28dd
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 005
-- statement:
--   File 005 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_BdH0`: S4-EtCompact, E6b (O9c-1): degree 0 of the boundary sequence
--   * `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
--   * `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
--   * `S4.Def_RP_EtLpsi_Lift`: S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover
--   * `S4.Def_RP_EtCompact_BdHc`: S4-EtCompact, E6d (O9c-1/2): compact supports on opens of `P¹` and the boundary stalks
--   * `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
--   * `S4.Def_RP_EtCompact_ParNec`: S4-EtCompact, (c) T7d: necessity -- `H¹(P¹, j_* G)` lands in `H¹_par`
--   * `S4.Def_RP_EtCompact_ParPush`: S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
--   * `S4.Def_RP_EtCompact_RelCls`: S4-EtCompact, O9c assembly A4a: classes of the pull-backs of the injective presentation
--   * `S4.Def_RP_EtCompact_RelBd`: S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2
--   * `S4.Def_RP_EtLin_RelA`: S4-EtLin, RelA: `Φ₀ (r • s) = r • Φ₀ s` (the relative class is `Λ`-linear in the extension)
--   * `S4.Def_RP_EtLpsi_AddU`: S4-EtLpsi, part 7: the universal sum isomorphism on `A^2_{F_q}`
--   * `S4.Def_RP_EtLpsi_BrPt`: S4-EtLpsi, part 13: the bridge `fibRep (L_ψ(f)) ≅ lpsi f` at the generic point
--   * `S4.Def_RP_EtLpsi_BrH1c`: S4-EtLpsi, part 14: `fibRep (L_ψ(f)) ≅ lpsi f` and `H¹_c(U, L_ψ(f)) ≃ₗ H1c(lpsi f)` on `CurveHn.P1.cptOf j`
--   * `S4.Def_RP_GOS_A_Ord`: S4-GOS-A, part 1: the exponent of a height-one prime in an ideal
--   * `S4.Def_RP_GOS_B_Loc`: S4-GOS-B, part Loc: local trace bounds from the different (Riemann-Hurwitz input F2)
--   * `S4.Def_RP_GOS_B_Loc2`: S4-GOS-B, part Loc2: sharpness of the trace bound (F4) and residue approximation (R)
--   * `S4.Def_RP_GOS_B_Chart`: S4-GOS-B, part Chart: chart-level inputs for `Cotrace` (approximation, fibres, valuations)
--   * `S4.Def_RP_GOS_B_Inst`: S4-GOS-B, part Inst: the cotrace data of a two-chart extension
--   * `S4.Def_RP_GOS_B_FF`: S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`
--   * `S4.Def_RP_GOS_A_Gen`: S4-GOS-A, part 2: the conductor of `A[ϖ]` in a totally ramified extension
--   * `S4.Def_RP_GOS_A_Min`: S4-GOS-A, part 3: the minimal polynomial of an element with trivial stabilizer
--   * `S4.Def_RP_GOS_A_Tot`: S4-GOS-A, part 4: Hilbert's different formula in the totally ramified case
--   * `S4.Def_RP_GOS_B_Gal`: S4-GOS-B, part Gal: the charts of a Galois extension of function fields
--   * `S4.Def_RP_GOS_C_MASCH`: S4-GOS-C, part MASCH: coinvariants and invariants for groups of invertible order
--   * `S4.Def_RP_Swan_GlobPc`: S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place
--   * `S4.Def_RP_Swan_AS`: S4-Swan (K2), part 11: Artin-Schreier elements have one ramification jump
--   * `S4.Def_RP_Swan_GlobAS2`: S4-Swan (K2), part 23: Artin-Schreier covers at `∞`
--   * `S4.Def_RP_Swan_GlobK4`: S4-Swan (K2), part 24: Katz's K4 at `∞` for an Artin-Schreier cover (cover level)
--   * `S4.Def_RP_Lefschetz_OinfInt`: S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`
--   * `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
--   * `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
--   * `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_20.hex_78.Def_RPLib_FX_EtFinite_003
import Definitions.hex_44.hex_e7.Def_RPLib_FX_EtLpsi_002

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 005

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_BdH0`: S4-EtCompact, E6b (O9c-1): degree 0 of the boundary sequence
* `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
* `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
* `S4.Def_RP_EtLpsi_Lift`: S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover
* `S4.Def_RP_EtCompact_BdHc`: S4-EtCompact, E6d (O9c-1/2): compact supports on opens of `P¹` and the boundary stalks
* `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
* `S4.Def_RP_EtCompact_ParNec`: S4-EtCompact, (c) T7d: necessity -- `H¹(P¹, j_* G)` lands in `H¹_par`
* `S4.Def_RP_EtCompact_ParPush`: S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
* `S4.Def_RP_EtCompact_RelCls`: S4-EtCompact, O9c assembly A4a: classes of the pull-backs of the injective presentation
* `S4.Def_RP_EtCompact_RelBd`: S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2
* `S4.Def_RP_EtLin_RelA`: S4-EtLin, RelA: `Φ₀ (r • s) = r • Φ₀ s` (the relative class is `Λ`-linear in the extension)
* `S4.Def_RP_EtLpsi_AddU`: S4-EtLpsi, part 7: the universal sum isomorphism on `A^2_{F_q}`
* `S4.Def_RP_EtLpsi_BrPt`: S4-EtLpsi, part 13: the bridge `fibRep (L_ψ(f)) ≅ lpsi f` at the generic point
* `S4.Def_RP_EtLpsi_BrH1c`: S4-EtLpsi, part 14: `fibRep (L_ψ(f)) ≅ lpsi f` and `H¹_c(U, L_ψ(f)) ≃ₗ H1c(lpsi f)` on `CurveHn.P1.cptOf j`
* `S4.Def_RP_GOS_A_Ord`: S4-GOS-A, part 1: the exponent of a height-one prime in an ideal
* `S4.Def_RP_GOS_B_Loc`: S4-GOS-B, part Loc: local trace bounds from the different (Riemann-Hurwitz input F2)
* `S4.Def_RP_GOS_B_Loc2`: S4-GOS-B, part Loc2: sharpness of the trace bound (F4) and residue approximation (R)
* `S4.Def_RP_GOS_B_Chart`: S4-GOS-B, part Chart: chart-level inputs for `Cotrace` (approximation, fibres, valuations)
* `S4.Def_RP_GOS_B_Inst`: S4-GOS-B, part Inst: the cotrace data of a two-chart extension
* `S4.Def_RP_GOS_B_FF`: S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`
* `S4.Def_RP_GOS_A_Gen`: S4-GOS-A, part 2: the conductor of `A[ϖ]` in a totally ramified extension
* `S4.Def_RP_GOS_A_Min`: S4-GOS-A, part 3: the minimal polynomial of an element with trivial stabilizer
* `S4.Def_RP_GOS_A_Tot`: S4-GOS-A, part 4: Hilbert's different formula in the totally ramified case
* `S4.Def_RP_GOS_B_Gal`: S4-GOS-B, part Gal: the charts of a Galois extension of function fields
* `S4.Def_RP_GOS_C_MASCH`: S4-GOS-C, part MASCH: coinvariants and invariants for groups of invertible order
* `S4.Def_RP_Swan_GlobPc`: S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place
* `S4.Def_RP_Swan_AS`: S4-Swan (K2), part 11: Artin-Schreier elements have one ramification jump
* `S4.Def_RP_Swan_GlobAS2`: S4-Swan (K2), part 23: Artin-Schreier covers at `∞`
* `S4.Def_RP_Swan_GlobK4`: S4-Swan (K2), part 24: Katz's K4 at `∞` for an Artin-Schreier cover (cover level)
* `S4.Def_RP_Lefschetz_OinfInt`: S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`
* `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
* `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
* `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_BdH0 =====
section

/-!
# S4-EtCompact, E6b (O9c-1): degree 0 of the boundary sequence

* `cmp_injective_zero`: `H^0(X, j_! G) → H^0(X, j_* G)` is injective;
* `precompAddEquiv`: precomposition with an isomorphism as an additive equivalence of hom groups;
* **`h0Push`**: `H^0(X, j_* G) ≃ H^0(U, G)` (adjunction `j^* ⊣ j_*` and `j^* Λ_X ≅ Λ_U`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- `H^0(X, j_! G) → H^0(X, j_* G)` is injective. -/
theorem cmp_injective_zero (G : EtSh Λ U) : Function.Injective (cmp j G 0) := by
  have hm : Mono (bdSC j G).f := mono_lshAdj_counit j Λ ((push j Λ).obj G)
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  refine (Hiso Λ (lshIso j G) 0).map_eq_zero_iff.1 ?_
  rw [cmp_apply, Hmap_apply] at hx
  generalize Hiso Λ (lshIso j G) 0 x = y at hx ⊢
  rw [← Abelian.Ext.mk₀_addEquiv₀_apply y, Abelian.Ext.mk₀_comp_mk₀] at hx
  have h0 : Abelian.Ext.addEquiv₀ y ≫ (bdSC j G).f = 0 := (Abelian.Ext.mk₀_eq_zero_iff _).1 hx
  have h1 : Abelian.Ext.addEquiv₀ y = 0 := by
    rw [← cancel_mono (bdSC j G).f, zero_comp]
    exact h0
  exact Abelian.Ext.addEquiv₀.injective (h1.trans (map_zero _).symm)

/-- Precomposition with an isomorphism, as an additive equivalence of hom groups. -/
def precompAddEquiv {C : Type*} [Category C] [Preadditive C] {A A' B : C} (e : A ≅ A') :
    (A' ⟶ B) ≃+ (A ⟶ B) where
  toFun f := e.hom ≫ f
  invFun f := e.inv ≫ f
  left_inv f := by simp
  right_inv f := by simp
  map_add' f g := Preadditive.comp_add _ _ _ _ _ _

/-- **`H^0(X, j_* G) ≃ H^0(U, G)`** (adjunction `j^* ⊣ j_*` and `j^* Λ_X ≅ Λ_U`). -/
def h0Push (G : EtSh Λ U) : H Λ ((push j Λ).obj G) 0 ≃+ H Λ G 0 :=
  Abelian.Ext.addEquiv₀.trans <| ((resAdj j Λ).homAddEquiv _ _).symm.trans <|
    (precompAddEquiv (resUnitIsoOf (Λ := Λ) j).symm).trans Abelian.Ext.addEquiv₀.symm

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtCompact_BdP1 =====
section

/-!
# S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`

For a nonempty open `j : U ⟶ P¹` (`k = k̄`): `P1.genPt_mem_range`, `P1.isZero_bdQ` (the boundary sheaf
`Q = coker (j_! G → j_* G)` has zero generic stalk), **`P1.bdQ_acyclic`** (`H^(m+1)(P¹, Q) = 0`), the
compactification **`P1.cptOf j`** (`Z = P = P¹`) and **`P1.hcLshEquiv`**: `H^n_c(U, G) ≃ H^n(P¹, j_! G)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable {k} {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j]

/-- The compactification `U ⊆ P¹ → Spec k` (`Z = P = P¹`, `i = 𝟙`). -/
def P1.cptOf : Cpt (j ≫ P1.toSpecK k) where
  P := P1 k
  Z := P1 k
  j := j
  i := 𝟙 _
  fbar := P1.toSpecK k
  isOpenImmersion_j := inferInstance
  isClosedImmersion_i := inferInstance
  isProper_fbar := inferInstance
  comm := by rw [Category.id_comp]

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtLpsi_Def =====
section

/-!
# S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)

The universal sheaf lives over `F_q`: `Lu = F_V` (S4-EtSheaves' FV construction) for the Artin-Schreier cover
`K0.asCover Fq` (`y ↦ y^q - y`, deck group `F_q` acting by translations) and the character `c ↦ ψ(-c)`
(**`asRep`**; the sign makes the generic monodromy equal to `ArtinSchreier.lpsi`). For a scheme `X`, a ring map
`ι : F_q → Γ(X)` and `f ∈ Γ(X)`, **`cls ι f : X ⟶ Spec(F_q[y]^{F_q})`** classifies `y^q - y ↦ f`, and
**`Lpsi X ι f := (cls ι f)^* Lu`** (so `f` may have coefficients in any `F_q`-algebra, e.g. `K` algebraically
closed). `isLisse_Lpsi`; **`pullLpsiIso`**: `φ^* L_ψ(f) ≅ L_ψ(f ∘ φ)`; **`stalkIso`**: every stalk is `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

theorem isLisse_Lu : IsLisse Λ (Lu Fq Λ ψ) := isLisse_FV Λ (asRep Fq Λ ψ)

/-- The ring map `F_q[y]^{F_q} → R` sending `y^q - y` to `f`. -/
def clsHom {R : Type} [CommRing R] (ι : Fq →+* R) (f : R) : asBase Fq →+* R :=
  (Polynomial.eval₂RingHom ι f).comp (asBaseEquiv Fq).symm.toAlgHom.toRingHom

/-- A chosen lift of a geometric point of `A^1_{F_q}` to the Artin-Schreier cover. -/
def liftOf (s : GeomPt (SX (asBase Fq))) : Spec (CommRingCat.of s.Ω) ⟶ SY (asCover Fq) :=
  (exists_lift (C := asCover Fq) s).choose

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtLpsi_Lift =====
section

/-!
# S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover

For a field `Ω`, a point `t : Spec Ω ⟶ A^1_{F_q} = Spec (F_q[y]^{F_q})` (ring map **`ptHom t`**, with value `a` at
`y^q - y`) and a root `y ∈ Ω` of `y^q - y = a`, **`liftAt t y : Spec Ω ⟶ Spec F_q[y]`** (`y ↦ y`) lies over `t`
(**`liftAt_pr`**). The coordinate of any lift `l` is **`yOf l`** (a root, `yOf_root`). For an automorphism `τ` of
`Spec Ω` over `t` (ring map `σ`), the deck transformation of `liftAt t y` is `c` iff `σ y = y + c`
(**`actOfL_liftAt_iff`**); hence the deck transformations of lifts at `y₀`, `y₁`, `y₀ + y₁` add
(**`actOfL_liftAt_add`**).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] {Ω : Type} [Field Ω]

/-- The ring map `Γ(Z) → Ω` of a point `Spec Ω ⟶ Z`. -/
def topHom {Z : Scheme.{0}} (g : Spec (CommRingCat.of Ω) ⟶ Z) : Γ(Z, ⊤) →+* Ω :=
  (g.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom).hom

theorem spec_topHom {Z : Scheme.{0}} (g : Spec (CommRingCat.of Ω) ⟶ Z) :
    Spec.map (CommRingCat.ofHom (topHom g)) = g ≫ Z.toSpecΓ := by
  rw [Scheme.toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, topHom, CommRingCat.ofHom_hom]

theorem ptHom_eq {t : Spec (CommRingCat.of Ω) ⟶ SX (asBase Fq)} {φ : asBase Fq →+* Ω}
    (h : Spec.map (CommRingCat.ofHom φ) = t) : ptHom Fq t = φ := by
  subst h
  rw [ptHom, Spec.preimage_map]
  rfl

end RamanujanPetersson.EtLpsi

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

-- ===== S4.Def_RP_EtCompact_ParInj =====
section

/-!
# S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`

For an open immersion `j : U ⟶ X`:
* `resH j F n : H^n(X, F) → H^n(U, F|_U)` (`e ↦ mk₀ (Λ_U ≅ j^* Λ_X) ∘ j^*(e)`), `resH_extClass`;
* **`resH_push_injective`**: for `F = j_* G` the map `H¹(X, j_* G) → H¹(U, j^* j_* G)` is injective
  (an extension of `Λ_X` by `j_* G` that splits on `U` splits: retraction `η ≫ j_* r ≫ j_* ε`);
* `resPush j G : H¹(X, j_* G) →+ H¹(U, G)` (composed with the counit iso) and `resPush_injective`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.ParInj

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- A retraction of `L f` gives a retraction of `f : R B ⟶ A` (unit, `R r`, counit). -/
theorem adj_retract {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {A : C} {B : D} (f : R.obj B ⟶ A) (r : L.obj A ⟶ L.obj (R.obj B)) (hr : L.map f ≫ r = 𝟙 _) :
    f ≫ adj.unit.app A ≫ R.map r ≫ R.map (adj.counit.app B) = 𝟙 _ := by
  have hn : f ≫ adj.unit.app A = adj.unit.app (R.obj B) ≫ R.map (L.map f) := adj.unit.naturality f
  rw [reassoc_of% hn, ← R.map_comp_assoc, hr, CategoryTheory.Functor.map_id, Category.id_comp,
    adj.right_triangle_components]

end RamanujanPetersson.EtCompact.ParInj

end

end

-- ===== S4.Def_RP_EtCompact_ParNec =====
section

/-!
# S4-EtCompact, (c) T7d: necessity -- `H¹(P¹, j_* G)` lands in `H¹_par`

* `shortExact_endMod`, **`extClass_endMod`** (generic abelian): changing the ends of a short exact sequence by
  isomorphisms `a : X₁ ≅ B₁`, `b : X₃ ≅ B₃` changes its class by `mk₀ b⁻¹ ∘ - ∘ mk₀ a`;
* **`h1Equiv_resPush_mem`**: for `j : Spec A ⟶ P¹` open and `G` lisse on `Spec A`, the image of
  `e ∈ H¹(P¹, j_* G)` in `H¹_cont(π₁, G_η̄)` (via `resPush` and `h1Equiv`) is unramified at every boundary point:
  it lies in `H1par (fibRep G) ⊤ (s ↦ inertP1 K j s)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.ParNec

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact

section Gen

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

omit [HasExt.{w} C] in
/-- Changing the ends of a short exact sequence by isomorphisms keeps it short exact. -/
theorem shortExact_endMod {S : ShortComplex C} (hS : S.ShortExact) {B₁ B₃ : C} (a : S.X₁ ≅ B₁)
    (b : S.X₃ ≅ B₃) : (ShortComplex.mk (a.inv ≫ S.f) (S.g ≫ b.hom) (by simp)).ShortExact :=
  ShortComplex.shortExact_of_iso (ShortComplex.isoMk a (Iso.refl _) b (by simp) (by simp)) hS

/-- **The class of an end-modified short exact sequence.** -/
theorem extClass_endMod {S : ShortComplex C} (hS : S.ShortExact) {B₁ B₃ : C} (a : S.X₁ ≅ B₁)
    (b : S.X₃ ≅ B₃) :
    ((Ext.mk₀ b.inv).comp hS.extClass (zero_add 1)).comp (Ext.mk₀ a.hom) (add_zero 1) =
      (shortExact_endMod hS a b).extClass := by
  have hn := hS.extClass_naturality (shortExact_endMod hS a b)
    { τ₁ := a.hom, τ₂ := 𝟙 _, τ₃ := b.hom, comm₁₂ := by simp, comm₂₃ := by simp }
  rw [Ext.comp_assoc_of_third_deg_zero, hn, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.ParNec

end

end

-- ===== S4.Def_RP_EtCompact_ParPush =====
section

/-!
# S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`

* `adj_tri`, `map_zero_of` (generic), `unitPush j : Λ_X ⟶ j_* Λ_U`, `cu j F : j^* j_* F ⟶ F`, `push_shortExact`;
* **`resPush_unitPush`**: `resPush` of `[Λ_X → j_* Λ_U] ∘ [j_* S]` is `[S]`.

(Split from `ParExt` on 2026-11-20: the kernel check of the combined file was over the per-file budget.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.ParExt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact

/-- The triangle `ι⁻¹ ≫ L (η_A ≫ R ι) ≫ ε_B = 𝟙` for `ι : L A ≅ B`. -/
theorem adj_tri {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {A : C}
    {B : D} (ι : L.obj A ≅ B) : ι.inv ≫ L.map (adj.unit.app A ≫ R.map ι.hom) ≫ adj.counit.app B = 𝟙 B := by
  simp

section Gen

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- `Λ_X → j_* Λ_U`. -/
def unitPush : unitSh Λ X ⟶ (push j Λ).obj (unitSh Λ U) :=
  (resAdj j Λ).unit.app (unitSh Λ X) ≫ (push j Λ).map (resUnitIsoOf (Λ := Λ) j).hom

/-- `F f ≫ F g = 0` from `f ≫ g = 0`. -/
theorem map_zero_of {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D)
    [F.PreservesZeroMorphisms] {P Q T : C} {f : P ⟶ Q} {g : Q ⟶ T} (w : f ≫ g = 0) : F.map f ≫ F.map g = 0 :=
  (F.map_comp f g).symm.trans ((congrArg F.map w).trans (F.map_zero P T))

/-- The counit `j^* j_* F ⟶ F`, with its source written as `res (push F)`. -/
def cu (F : EtSh Λ U) : (res j Λ).obj ((push j Λ).obj F) ⟶ F := (resAdj j Λ).counit.app F

/-- `j_*` of a short exact sequence ending in `Λ_U` whose last map stays epi. -/
theorem push_shortExact {G E : EtSh Λ U} {f : G ⟶ E} {g : E ⟶ unitSh Λ U} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (hg : Epi ((push j Λ).map g)) :
    (ShortComplex.mk ((push j Λ).map f) ((push j Λ).map g) (map_zero_of (push j Λ) w)).ShortExact :=
  ParSuf.map_shortExact_of_epi (resAdj j Λ) hS hg

end Gen

end RamanujanPetersson.EtCompact.ParExt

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.BdSeq

section Gen

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

instance isIso_res_cnt (G : EtSh Λ U) : IsIso ((res j Λ).map (cnt j G)) := by
  have h := IsIso.eq_inv_of_hom_inv_id ((lshAdj j Λ).right_triangle_components ((push j Λ).obj G))
  rw [h]
  exact IsIso.inv_isIso

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelAdd =====
section

/-!
# S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`

Everything is read off the images in the injective hull `I` (`φ_s := (j^* fst)_η̄`, `ι : G_η̄ → (j^* I)_η̄`, the
Galois operators `Top τ` on `(j^* I)_η̄`), then `RelAlg.relPair_eq_of`:

* generic: `stalk_lift`, `stalk_g_injective` (stalks of a short exact sequence);
* `iota`, `iota_injective`, `phi`, `phi_i`, `phi_f`, `Top`, `phi_fib`, `gam` (`ψ⁻¹ 1`), `lift_g`, `pi_phi`,
  **`exists_lift_of`** (a lift of `1` with prescribed image in `(j^* I)_η̄`), `pib_injective`, `pi_fst_apply`,
  `phi_wb`;
* **`relD_add`**: `Φ₀ (s₁ + s₂) = Φ₀ s₁ + Φ₀ s₂`; **`relD_comp_pi`**: `Φ₀ (t ≫ π) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.BdSeq

section Gen

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- Exactness of a short exact sequence on stalks, elementwise. -/
theorem stalk_lift {T : ShortComplex (EtSh Λ X)} (hT : T.ShortExact) (x : X) (y : stalk Λ T.X₂ x)
    (hy : (((geomPtAt x).stalkF Λ).map T.g).hom y = 0) :
    ∃ z : stalk Λ T.X₁ x, (((geomPtAt x).stalkF Λ).map T.f).hom z = y := by
  have hex := (exact_iff_stalk Λ T).1 hT.exact x
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
  exact LinearMap.mem_range.1 (hex (LinearMap.mem_ker.2 hy))

end Gen

section P1

section Add

end Add

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelCls =====
section

/-!
# S4-EtCompact, O9c assembly A4a: classes of the pull-backs of the injective presentation

With `X₁ := (bdSC j G).X₁` (`= j_! j^* j_* G`) and the injective presentation `0 → X₁ → I → I/X₁ → 0`:

* `cls s := [pbSES s] ∈ H¹(X₁)` for `s : Λ_{P¹} ⟶ I/X₁`; `cls_eq` (`= (mk₀ s) ∘ [injPres]`), `cls_add`;
* `exists_of_cls_eq`: equal classes differ by `t ≫ π`; `relD_congr`: then `Φ₀` agrees;
(`Phi` itself is in `Def_RP_EtCompact_RelPhi`.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

/-- `cls s := [pbSES s] ∈ H¹(P¹, X₁)`. -/
abbrev cls (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁)) : H Λ (bdSC j G).X₁ 1 :=
  (pbSES_shortExact s).extClass

end RamanujanPetersson.EtCompact.RelDat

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.BdSeq

section Gen

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ] (G : EtSh Λ U)

/-- `rr : j_* G ⟶ I` with `X₁ ↪ j_* G ⟶ I` equal to `ι`. -/
def rr : (push j Λ).obj G ⟶ Injective.under (bdSC j G).X₁ :=
  haveI := (bd_shortExact j G).mono_f
  Injective.factorThru (Injective.ι (bdSC j G).X₁) (bdSC j G).f

theorem rr_spec : (bdSC j G).f ≫ rr j G = Injective.ι (bdSC j G).X₁ :=
  haveI := (bd_shortExact j G).mono_f
  Injective.comp_factorThru _ _

/-- `rbar : Q ⟶ I/X₁`. -/
def rbar : bdQ j G ⟶ cokernel (Injective.ι (bdSC j G).X₁) :=
  cokernel.desc (cnt j G) (rr j G ≫ cokernel.π (Injective.ι (bdSC j G).X₁)) (by
    rw [← Category.assoc]
    exact (congrArg (· ≫ cokernel.π (Injective.ι (bdSC j G).X₁)) (rr_spec j G)).trans (cokernel.condition _))

end Gen

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtLin_RelA =====
section

/-!
# S4-EtLin, RelA: `Φ₀ (r • s) = r • Φ₀ s` (the relative class is `Λ`-linear in the extension)

* generic (`RelAlg`): `relPair_smul`, `relClass_smul` (scaled lifts in a common injective hull);
* `gs_smul_apply`, `fst_eps_smul`, **`relD_smul`**: `relD j (r • s) = r • relD j s` (same argument as
  S4-EtCompact's `relD_add`, through `exists_lift_of` and `RelAlg.relPair_eq_of`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelAlg

open RamanujanPetersson.EtCompact

end RamanujanPetersson.EtCompact.RelAlg

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.BdSeq

theorem gs_smul_apply {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
    {F G : EtSh Λ (Spec (CommRingCat.of A))} (r : Λ) (φ : F ⟶ G) (v : stalk Λ F (genPt A)) :
    gs A (r • φ) v = r • gs A φ v := by
  show (((geomPtAt (genPt A)).stalkF Λ).map (r • φ)).hom v = _
  rw [Functor.map_smul, ModuleCat.hom_smul, LinearMap.smul_apply]

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtLpsi_AddU =====
section

/-!
# S4-EtLpsi, part 7: the universal sum isomorphism on `A^2_{F_q}`

On `A^2 = Spec F_q[T₀, T₁]` (**`X2`**, coordinates **`T2 i`**): **`addIsoU : L_ψ(T₀ + T₁) ≅ L_ψ(T₀) ⊗ L_ψ(T₁)`**,
i.e. `add^* L_ψ ≅ pr₁^* L_ψ ⊗ pr₂^* L_ψ`. It is `isoOfGen` of the generic stalk isomorphism **`addGen`**
`Λ ≅ Λ ⊗ Λ`, `a ↦ 1 ⊗ a`, read through the lifts at `y₀`, `y₁` and `y₀ + y₁` (`stalkL`, `tensStalk`); it is
equivariant because the deck transformations add (`actOfL_liftAt_add`) and `ψ` is a character.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0
  RamanujanPetersson.EtSheaves.GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- Multiplication by `r` on `Λ`. -/
def smulHom (r : Λ) : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ Λ := ModuleCat.ofHom (r • LinearMap.id)

section Gen

variable {Z : Scheme.{0}} (s : GeomPt Z)

/-- `stalkL_stalkAut` in morphism form (stated with `pull`, never with `Lpsi`: the kernel compares
`NatTrans.app` arguments syntactically only). -/
theorem stalkL_stalkAut_hom (g : Z ⟶ SX (asBase Fq)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY (asCover Fq))
    (hl : l ≫ pr (asCover Fq) = (s.map g).pt) {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)}
    (hτ : τ ≫ s.pt = s.pt) :
    (s.stalkAut Λ τ hτ).app ((pull g Λ).obj (Lu Fq Λ ψ)) ≫ (stalkL Fq Λ ψ g s l hl).hom =
      (stalkL Fq Λ ψ g s l hl).hom ≫ smulHom Λ (ψ (-deckVal Fq (actOfL (s.map g) l hl τ (map_aut g s hτ)))) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => stalkL_stalkAut Fq Λ ψ g s l hl hτ x)

theorem liftAt_map (g : Z ⟶ SX (asBase Fq)) {y : s.Ω}
    (hy : y ^ Fintype.card Fq - y = ptHom Fq (s.pt ≫ g) (asPA Fq)) :
    liftAt Fq (s.pt ≫ g) y ≫ pr (asCover Fq) = (s.map g).pt :=
  liftAt_pr Fq hy

end Gen

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtLpsi_BrPt =====
section

/-!
# S4-EtLpsi, part 13: the bridge `fibRep (L_ψ(f)) ≅ lpsi f` at the generic point

`A` a domain with fraction field `K`, an `F_q`-algebra; `f ∈ A` is `γA f ∈ Γ(Spec A, ⊤)` and `ιA` the `F_q`-structure.
At the generic geometric point `η̄` (`Ω = κ(η)^sep`), `topHom η̄ (γA a)` is `a` seen in `Ω` through
`genEmb : K_U → Ω` (**`topHom_gen'`**). With `r = asRoot f` (`r^q - r + f = 0`), `y := genEmb (-r)` solves
`y^q - y = f` (**`yGen_root`**); `σ ∈ Gal(Ω/κ(η))` moves it by `-asVal (genToPi1 σ) f` (**`actOfL_gen`**), so
`σ` acts on the stalk isomorphism `bridgeStalk : L_ψ(f)_η̄ ≅ Λ` (through the lift at `y`) by
`lpsiChar f (genToPi1 σ)` (**`bridgeStalk_aut`**, morphism form; the `fibRep` form is in part 14). Everything is
stated with `pull (cls ..)`, not `Lpsi` (kernel rule).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0
  RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.ArtinSchreier

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Top

variable {Ω : Type} [Field Ω]

/-- `topHom` of `Spec φ` is `φ` (through `Γ(Spec R, ⊤) = R`). -/
theorem topHom_spec {R : CommRingCat.{0}} (φ : R ⟶ CommRingCat.of Ω) (a : R) :
    topHom (Spec.map φ) ((Scheme.ΓSpecIso R).inv.hom a) = φ.hom a := by
  rw [topHom, Scheme.ΓSpecIso_naturality]
  simp

theorem topHom_eq_of {R : CommRingCat.{0}} {g : Spec (CommRingCat.of Ω) ⟶ Spec R} {φ : R ⟶ CommRingCat.of Ω}
    (h : Spec.map φ = g) (a : R) : topHom g ((Scheme.ΓSpecIso R).inv.hom a) = φ.hom a := by
  subst h
  exact topHom_spec φ a

/-- Element form of an `a`-equivariance `a ≫ e = e ≫ (r •)` (generic in `e`). -/
theorem apply_of_aut {Λ : Type} [CommRing Λ] {M : ModuleCat.{0} Λ} {a : M ⟶ M} (e : M ≅ ModuleCat.of Λ Λ)
    {r : Λ} (h : a ≫ e.hom = e.hom ≫ smulHom Λ r) (v : M) : e.hom.hom (a.hom v) = r * e.hom.hom v :=
  congrArg (fun φ => φ.hom v) h

end Top

section Gen

variable (Fq : Type) [Field Fq] [Fintype Fq] (A : Type) [CommRing A] [IsDomain A] [Algebra Fq A]

/-- `A → Γ(Spec A, ⊤)`. -/
abbrev γA : A →+* Γ(Spec (CommRingCat.of A), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

/-- The `F_q`-structure of `Γ(Spec A, ⊤)`. -/
def ιA : Fq →+* Γ(Spec (CommRingCat.of A), ⊤) := (γA A).comp (algebraMap Fq A)

/-- The generic geometric point `η̄` of `Spec A`. -/
abbrev etaA : GeomPt (Spec (CommRingCat.of A)) := geomPtAt (genPt A)

theorem topHom_gen (a : A) :
    topHom (etaA A).pt (γA A a) = algebraMap (genField A) (SeparableClosure (genField A)) (Plumb.toGen A a) :=
  letI := Plumb.genAlgA A
  topHom_eq_of (Plumb.spec_algebraMap A) a

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra Fq K] [IsScalarTower Fq A K]

theorem topHom_gen' (a : A) :
    topHom (etaA A).pt (γA A a) = genEmb A K (algebraMap K (maxUnram A K) (algebraMap A K a)) := by
  rw [topHom_gen, genEmb_algebraMap, UnramMain.fracIso_algebraMap']

theorem autHom_galSpec (σ : Gal (genPt A)) (y : (etaA A).Ω) : autHom (galSpec (genPt A) σ) y = σ y := by
  show (Spec.preimage (Spec.map (CommRingCat.ofHom (σ : SeparableClosure (genField A) →+* SeparableClosure (genField A))))).hom y = σ y
  rw [Spec.preimage_map]
  rfl

end Gen

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtLpsi_BrH1c =====
section

/-!
# S4-EtLpsi, part 14: `fibRep (L_ψ(f)) ≅ lpsi f` and `H¹_c(U, L_ψ(f)) ≃ₗ H1c(lpsi f)` on `CurveHn.P1.cptOf j`

* **`mapH1cEquiv`**: an equivariant linear equivalence `M ≃ₗ N` gives `H1c ρ Γ I ≃ₗ H1c ρ' Γ I`
  (`mapH1c` both ways).
* **`bridgeEquiv`** `: L_ψ(f)_η̄ ≃ₗ[Λ] Λ` (from `bridgeStalk`) intertwines the fibre representation with
  S4-ArtinSchreier's `lpsi f` (**`fibRep_eq_of_aut`**, **`isEquivariant_of_aut`**, generic in the sheaf and the
  stalk isomorphism; **`isEquivariant_bridge`**).
* **`h1cLpsiEquiv`**: for an open `j : U = Spec A ⟶ P¹_k` (`A` noetherian, integrally closed, an `F_q`-algebra,
  `K = Frac A`), `H¹_c(U, L_ψ(f)) ≃ₗ[Λ] H1c(lpsi f, ⊤, inertia at the boundary)` through S4-EtLin's `h1cEquivL`
  on `CurveHn.P1.cptOf j`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0
  RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.ArtinSchreier RamanujanPetersson.EtCompact

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section MapEquiv

end MapEquiv

section Bridge

variable (Fq : Type) [Field Fq] [Fintype Fq] (A : Type) [CommRing A] [IsDomain A] [Algebra Fq A] (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra Fq K] [IsScalarTower Fq A K] [IsIntegrallyClosed A] (Λ : Type) [CommRing Λ]

/-- Generic in `F` and `e`: a stalk isomorphism `F_η̄ ≅ Λ` on which `Gal(Ω/κ(η))` acts through
`χ ∘ genToPi1` turns `fibRep F` into `χ`. -/
theorem fibRep_eq_of_aut {F : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F)
    (e : stalk Λ F (genPt A) ≅ ModuleCat.of Λ Λ) (χ : Pi1 A K →* Λ)
    (h : ∀ σ : Gal (genPt A), ((geomPtAt (genPt A)).stalkAut Λ (galSpec (genPt A) σ) (galSpec_comp (genPt A) σ)).app F ≫
      e.hom = e.hom ≫ smulHom Λ (χ (genToPi1 A K σ)))
    (σ : Pi1 A K) (v : stalk Λ F (genPt A)) : e.hom.hom (EssSurj.fibRep A K F hF σ v) = χ σ * e.hom.hom v := by
  obtain ⟨τ, rfl⟩ := genToPi1_surjective A K σ
  rw [EssSurj.fibRep_genToPi1, galRep_apply]
  exact apply_of_aut e (h τ) v

end Bridge

section H1c

end H1c

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_GOS_A_Ord =====
section

/-!
# S4-GOS-A, part 1: the exponent of a height-one prime in an ideal

For a height-one prime `Q` of a Dedekind domain `S`, `ordI Q J` is the exponent of `Q` in the factorization of
the ideal `J` (the exponent in Mathlib's `Q.intValuation`). Multiplicativity, the membership criterion
`n ≤ ordI Q (span {x}) ↔ x ∈ Q ^ n`, products of principal ideals, uniformizers (`ordI = 1`), and one step of
`Q`-adic approximation by multiples of `ϖ ^ n`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero
open scoped Classical

namespace RamanujanPetersson.GOS

section Ord

variable {S : Type*} [CommRing S] [IsDedekindDomain S] (Q : HeightOneSpectrum S)

/-- The exponent of `Q` in the factorization of an ideal `J`. -/
def ordI (J : Ideal S) : ℕ := (Associates.mk Q.asIdeal).count (Associates.mk J).factors

theorem ordI_mul {J J' : Ideal S} (hJ : J ≠ ⊥) (hJ' : J' ≠ ⊥) :
    ordI Q (J * J') = ordI Q J + ordI Q J' := by
  unfold ordI
  rw [← Associates.mk_mul_mk]
  exact Associates.count_mul (Associates.mk_ne_zero.2 hJ) (Associates.mk_ne_zero.2 hJ')
    (Associates.irreducible_mk.2 Q.irreducible)

theorem ordI_eq_zero_iff {J : Ideal S} (hJ : J ≠ ⊥) : ordI Q J = 0 ↔ ¬ J ≤ Q.asIdeal := by
  rw [← Ideal.dvd_iff_le, ← Associates.count_ne_zero_iff_dvd hJ Q.irreducible, not_not]
  rfl

theorem le_ordI_iff {J : Ideal S} (hJ : J ≠ ⊥) (n : ℕ) : n ≤ ordI Q J ↔ J ≤ Q.asIdeal ^ n := by
  unfold ordI
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.2 hJ)
    (Associates.irreducible_mk.2 Q.irreducible), ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd,
    Ideal.dvd_iff_le]

theorem ordI_top : ordI Q ⊤ = 0 :=
  (ordI_eq_zero_iff Q top_ne_bot).2 fun h => Q.isPrime.ne_top (top_le_iff.1 h)

omit [IsDedekindDomain S] in
theorem span_ne_bot {x : S} (hx : x ≠ 0) : Ideal.span {x} ≠ ⊥ := by
  rwa [ne_eq, Ideal.span_singleton_eq_bot]

theorem le_ordI_span_iff {x : S} (hx : x ≠ 0) (n : ℕ) :
    n ≤ ordI Q (Ideal.span {x}) ↔ x ∈ Q.asIdeal ^ n := by
  rw [le_ordI_iff Q (span_ne_bot hx), Ideal.span_singleton_le_iff_mem]

theorem ordI_span_prod {ι : Type*} (s : Finset ι) (f : ι → S) (hf : ∀ i ∈ s, f i ≠ 0) :
    ordI Q (Ideal.span {∏ i ∈ s, f i}) = ∑ i ∈ s, ordI Q (Ideal.span {f i}) := by
  induction s using Finset.induction_on with
  | empty => simp [Ideal.span_singleton_one, ordI_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← Ideal.span_singleton_mul_span_singleton,
      ordI_mul Q (span_ne_bot (hf a (Finset.mem_insert_self a s)))
        (span_ne_bot (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem intValuation_eq_exp_ordI {x : S} (hx : x ≠ 0) :
    Q.intValuation x = exp (-(ordI Q (Ideal.span {x}) : ℤ)) :=
  Q.intValuation_if_neg hx

theorem ordI_span_eq_one {ϖ : S} (h1 : ϖ ∈ Q.asIdeal) (h2 : ϖ ∉ Q.asIdeal ^ 2) :
    ordI Q (Ideal.span {ϖ}) = 1 := by
  have hϖ : ϖ ≠ 0 := by rintro rfl; exact h2 (Ideal.zero_mem _)
  have a := (le_ordI_span_iff Q hϖ 1).2 (by rwa [pow_one])
  have b := mt (le_ordI_span_iff Q hϖ 2).1 h2
  omega

theorem ordI_span_pow {ϖ : S} (h1 : ϖ ∈ Q.asIdeal) (h2 : ϖ ∉ Q.asIdeal ^ 2) (n : ℕ) :
    ordI Q (Ideal.span {ϖ ^ n}) = n := by
  have hϖ : ϖ ≠ 0 := by rintro rfl; exact h2 (Ideal.zero_mem _)
  have := ordI_span_prod Q (Finset.range n) (fun _ => ϖ) (fun _ _ => hϖ)
  simpa [Finset.prod_const, ordI_span_eq_one Q h1 h2] using this

theorem exists_unif : ∃ ϖ : S, ϖ ∈ Q.asIdeal ∧ ϖ ∉ Q.asIdeal ^ 2 := by
  obtain ⟨π, hπ⟩ := Q.intValuation_exists_uniformizer
  refine ⟨π, ?_, ?_⟩
  · rw [← pow_one Q.asIdeal, ← Q.intValuation_le_pow_iff_mem, hπ]; simp
  · rw [← Q.intValuation_le_pow_iff_mem, hπ, exp_le_exp]; norm_num

/-- One step of `Q`-adic approximation by multiples of `ϖ ^ n`. -/
theorem exists_sub_mul_pow_mem {ϖ : S} (h1 : ϖ ∈ Q.asIdeal) (h2 : ϖ ∉ Q.asIdeal ^ 2) {x : S}
    {n : ℕ} (hx : x ∈ Q.asIdeal ^ n) : ∃ y : S, x - y * ϖ ^ n ∈ Q.asIdeal ^ (n + 1) := by
  have hϖ : ϖ ≠ 0 := by rintro rfl; exact h2 (Ideal.zero_mem _)
  have hv : Q.intValuation x ≤ Q.intValuation (ϖ ^ n) :=
    ((Q.intValuation_le_pow_iff_mem x n).2 hx).trans_eq
      (by rw [intValuation_eq_exp_ordI Q (pow_ne_zero n hϖ), ordI_span_pow Q h1 h2])
  obtain ⟨y, hy⟩ := Q.exists_intValuation_mul_sub_lt hv (Multiplicative.ofAdd (-((n + 1 : ℕ) : ℤ)))
  exact ⟨y, (Q.intValuation_le_pow_iff_mem _ _).1 hy.le⟩

end Ord

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Loc =====
section

/-!
# S4-GOS-B, part Loc: local trace bounds from the different (Riemann-Hurwitz input F2)

For a Dedekind extension `A → B` (`B` the integral closure of `A` in `L`, `L / K` finite separable):
* `mul_mem_of_val_le`, `val_le_of_mul_mem`: `x · I ⊆ B` iff `v_Q(x) ≤ exp (ord_Q I)` for all `Q`;
* `mem_dual_one_iff`, `mem_dual_one_of_val`, `val_le_of_mem_dual_one`: the trace dual of `B` is `𝔇⁻¹`
  in valuation form (`d_Q = ordI Q (differentIdeal A B)`);
* **`val_trace_le`** (F2): if `v_Q(y) ≤ exp (e_Q n + d_Q)` for every `Q` over `P`, then `v_P(Tr y) ≤ exp n`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero
open scoped nonZeroDivisors

namespace RamanujanPetersson.GOS

section ValCrit

variable {B : Type*} (L : Type*) [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L]

theorem mul_mem_of_val_le {I : Ideal B} {x : L}
    (hx : ∀ Q : HeightOneSpectrum B, Q.valuation L x ≤ exp (ordI Q I : ℤ)) {δ : B} (hδ : δ ∈ I) :
    x * algebraMap B L δ ∈ (algebraMap B L).range := by
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro Q
  rw [map_mul, HeightOneSpectrum.valuation_of_algebraMap]
  have h1 : Q.intValuation δ ≤ exp (-(ordI Q I : ℤ)) := by
    by_cases hI : I = ⊥
    · subst hI; rw [Ideal.mem_bot.1 hδ, map_zero]; exact zero_le
    · rw [HeightOneSpectrum.intValuation_le_pow_iff_mem]
      exact (le_ordI_iff Q hI _).1 le_rfl hδ
  calc Q.valuation L x * Q.intValuation δ ≤ exp (ordI Q I : ℤ) * exp (-(ordI Q I : ℤ)) :=
        mul_le_mul' (hx Q) h1
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

theorem val_le_of_mul_mem {I : Ideal B} (hI : I ≠ ⊥) {x : L}
    (hx : ∀ δ ∈ I, x * algebraMap B L δ ∈ (algebraMap B L).range) (Q : HeightOneSpectrum B) :
    Q.valuation L x ≤ exp (ordI Q I : ℤ) := by
  obtain ⟨δ, hδI, hδ⟩ : ∃ δ ∈ I, δ ∉ Q.asIdeal ^ (ordI Q I + 1) := by
    by_contra h
    push Not at h
    have := (le_ordI_iff Q hI (ordI Q I + 1)).2 h
    omega
  have hδ0 : δ ≠ 0 := by rintro rfl; exact hδ (Submodule.zero_mem _)
  have ho : ordI Q (Ideal.span {δ}) ≤ ordI Q I := by
    by_contra h
    push Not at h
    exact hδ ((le_ordI_span_iff Q hδ0 _).1 (Nat.succ_le_of_lt h))
  obtain ⟨b, hb⟩ := hx δ hδI
  have h1 : Q.valuation L x * Q.valuation L (algebraMap B L δ) ≤ 1 := by
    rw [← map_mul, ← hb, HeightOneSpectrum.valuation_of_algebraMap]; exact Q.intValuation_le_one b
  rw [HeightOneSpectrum.valuation_of_algebraMap, intValuation_eq_exp_ordI Q hδ0] at h1
  calc Q.valuation L x
      = Q.valuation L x * exp (-(ordI Q (Ideal.span {δ}) : ℤ)) * exp (ordI Q (Ideal.span {δ}) : ℤ) := by
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ ≤ 1 * exp (ordI Q (Ideal.span {δ}) : ℤ) := mul_le_mul' h1 le_rfl
    _ ≤ exp (ordI Q I : ℤ) := by rw [one_mul]; exact exp_le_exp.2 (by exact_mod_cast ho)

end ValCrit

section Dual

variable (A K : Type*) {L : Type*} (B : Type*)
variable [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
  [Module.IsTorsionFree A B]
variable [Field K] [Field L] [Algebra K L]
variable [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
variable [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
variable [Module.Finite A B] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]

include K L in
theorem differentIdeal_ne_bot' : differentIdeal A B ≠ ⊥ := by
  rw [ne_eq, ← FractionalIdeal.coeIdeal_inj (K := L), coeIdeal_differentIdeal A K L B]
  simp

variable {A K B}

theorem trace_mem_of_mem_dual_one {x : L} (hx : x ∈ FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L)) :
    Algebra.trace K L x ∈ (algebraMap A K).range := by
  have h1 : (1 : L) ∈ (1 : FractionalIdeal B⁰ L) := (FractionalIdeal.mem_one_iff B⁰).2 ⟨1, map_one _⟩
  have := (FractionalIdeal.mem_dual (one_ne_zero : (1 : FractionalIdeal B⁰ L) ≠ 0)).1 hx 1 h1
  simpa [Algebra.traceForm_apply] using this

end Dual

section Trace

end Trace

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Loc2 =====
section

/-!
# S4-GOS-B, part Loc2: sharpness of the trace bound (F4) and residue approximation (R)

Same setting as `Def_RP_GOS_B_Loc` (`A → B` Dedekind, `B` integral closure of `A` in `L`, `L / K` separable).
* `exists_mul_mem_not_mem`: for `v_P(x) ≤ 1` there is `s ∈ A \ P` with `s x ∈ A`;
* `exists_sub_mul_val_le` (R): if `v_P(z) ≤ exp (n+1) = v_P(w)` then `v_P(z - c w) ≤ exp n` for some `c ∈ A`;
* **`exists_val_trace_eq`** (F4): for `Q0` over `P` there is `y` with `v_Q(y) ≤ exp (e_Q n + d_Q)` over `P`
  (one more at `Q0`) and `v_P(Tr y) = exp (n + 1)`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero
open scoped nonZeroDivisors

namespace RamanujanPetersson.GOS

section Resid

variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

theorem exists_mul_mem_not_mem (P : HeightOneSpectrum A) {x : K} (hx : P.valuation K x ≤ 1) :
    ∃ s : A, s ∉ P.asIdeal ∧ algebraMap A K s * x ∈ (algebraMap A K).range := by
  classical
  have := P.isMaximal
  obtain ⟨a1, a2, ha2, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have ha20 : a2 ≠ 0 := nonZeroDivisors.ne_zero ha2
  have hsa : Ideal.span {a2} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨J, hPJ, hspan⟩ := Ideal.eq_prime_pow_mul_coprime hsa P.asIdeal
  set k := Multiset.count P.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a2}))
  have hJ0 : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at hspan; exact hsa hspan
  obtain ⟨s0, hs0J, hs0P⟩ : ∃ s0 ∈ J, s0 ∉ P.asIdeal := by
    by_contra h
    push Not at h
    have h2 : P.asIdeal ⊔ J ≤ P.asIdeal := sup_le le_rfl h
    rw [hPJ] at h2
    exact P.isPrime.ne_top (top_le_iff.1 h2)
  have hs00 : s0 ≠ 0 := by rintro rfl; exact hs0P (Submodule.zero_mem _)
  have ha2K : algebraMap A K a2 ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective A K)]
  refine ⟨s0, hs0P, HeightOneSpectrum.mem_integers_of_valuation_le_one _ _ fun P' => ?_⟩
  by_cases hP : P' = P
  · subst hP
    rw [map_mul, HeightOneSpectrum.valuation_of_algebraMap]
    exact mul_le_one' (P'.intValuation_le_one s0) hx
  · have hne : ¬ P.asIdeal ^ k ≤ P'.asIdeal := by
      intro h
      have h1 : P.asIdeal ≤ P'.asIdeal := P'.isPrime.le_of_pow_le h
      exact hP (HeightOneSpectrum.ext (P.isMaximal.eq_of_le P'.isPrime.ne_top h1).symm)
    have hord : ordI P' J ≤ ordI P' (Ideal.span {s0}) :=
      (le_ordI_iff P' (by rwa [Ne, Ideal.span_singleton_eq_bot]) _).2
        (((Ideal.span_singleton_le_iff_mem _).2 hs0J).trans ((le_ordI_iff P' hJ0 _).1 le_rfl))
    have hordA : ordI P' (Ideal.span {a2}) = ordI P' J := by
      rw [hspan, ordI_mul P' (pow_ne_zero _ P.ne_bot) hJ0,
        (ordI_eq_zero_iff P' (pow_ne_zero _ P.ne_bot)).2 hne, zero_add]
    have hle : P'.valuation K (algebraMap A K s0) ≤ P'.valuation K (algebraMap A K a2) := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
        intValuation_eq_exp_ordI P' hs00, intValuation_eq_exp_ordI P' ha20, hordA]
      exact exp_le_exp.2 (neg_le_neg (by exact_mod_cast hord))
    have hv2 : P'.valuation K (algebraMap A K a2) ≠ 0 := by rwa [Ne, map_eq_zero]
    rw [map_mul, map_div₀]
    calc P'.valuation K (algebraMap A K s0) *
          (P'.valuation K (algebraMap A K a1) / P'.valuation K (algebraMap A K a2))
        ≤ P'.valuation K (algebraMap A K a2) *
          (P'.valuation K (algebraMap A K a1) / P'.valuation K (algebraMap A K a2)) :=
          mul_le_mul' hle le_rfl
      _ = P'.valuation K (algebraMap A K a1) := mul_div_cancel₀ _ hv2
      _ ≤ 1 := by rw [HeightOneSpectrum.valuation_of_algebraMap]; exact P'.intValuation_le_one a1

end Resid

section OrdLemmas

variable {S : Type*} [CommRing S] [IsDedekindDomain S]

theorem ordI_self (Q : HeightOneSpectrum S) : ordI Q Q.asIdeal = 1 := by
  apply le_antisymm
  · by_contra h
    push Not at h
    have h2 : Q.asIdeal ≤ Q.asIdeal ^ 2 := (le_ordI_iff Q Q.ne_bot 2).1 h
    have h3 : Q.asIdeal ^ 2 < Q.asIdeal ^ 1 :=
      Ideal.pow_right_strictAnti Q.asIdeal Q.ne_bot Q.isPrime.ne_top (by norm_num)
    rw [pow_one] at h3
    exact absurd h2 (not_le_of_gt h3)
  · exact (le_ordI_iff Q Q.ne_bot 1).2 (by rw [pow_one])

theorem ordI_of_ne {Q Q' : HeightOneSpectrum S} (h : Q' ≠ Q) : ordI Q Q'.asIdeal = 0 := by
  rw [ordI_eq_zero_iff Q Q'.ne_bot]
  intro hle
  exact h (HeightOneSpectrum.ext (Q'.isMaximal.eq_of_le Q.isPrime.ne_top hle))

theorem ordI_mul_asIdeal_self (Q : HeightOneSpectrum S) {J : Ideal S} (hJ : J ≠ ⊥) :
    ordI Q (J * Q.asIdeal) = ordI Q J + 1 := by
  rw [ordI_mul Q hJ Q.ne_bot, ordI_self]

theorem ordI_mul_asIdeal_of_ne {Q Q' : HeightOneSpectrum S} {J : Ideal S} (hJ : J ≠ ⊥) (h : Q' ≠ Q) :
    ordI Q (J * Q'.asIdeal) = ordI Q J := by
  rw [ordI_mul Q hJ Q'.ne_bot, ordI_of_ne h, add_zero]

end OrdLemmas

section ValOne

end ValOne

section Sharp

end Sharp

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Chart =====
section

/-!
# S4-GOS-B, part Chart: chart-level inputs for `Cotrace` (approximation, fibres, valuations)

* `exists_approx` (B Dedekind, fraction field `L`): for finitely many `Q`, `α : HOS B → L`, `E`,
  there is `y` with `v_Q(α Q - y) ≤ exp (E Q)` for `Q ∈ s`;
* for `A → B` as in `Def_RP_GOS_B_Loc`: `algebraMap_injective'`, `exists_under_eq` (going up),
  `finite_under_eq` (finite fibres), `liesOver_iff_under_eq`, `valuation_algebraMap_under`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero
open scoped nonZeroDivisors

namespace RamanujanPetersson.GOS

section Approx

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L]

/-- Approximation at finitely many places of a Dedekind domain. -/
theorem exists_approx (s : Finset (HeightOneSpectrum B)) (α : HeightOneSpectrum B → L)
    (E : HeightOneSpectrum B → ℤ) : ∃ y : L, ∀ Q ∈ s, Q.valuation L (α Q - y) ≤ exp (E Q) := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples B⁰ s α
  choose! a ha using hb
  have hb0 : (b : B) ≠ 0 := nonZeroDivisors.ne_zero b.2
  set n : HeightOneSpectrum B → ℕ := fun Q => ((ordI Q (Ideal.span {(b : B)}) : ℤ) - E Q).toNat with hn
  obtain ⟨β, hβ⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) (fun Q => Q.asIdeal) n
    (fun Q _ => Q.prime) (fun Q _ Q' _ h h' => h (HeightOneSpectrum.ext h')) (fun Q => a Q)
  have hbL : algebraMap B L b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).2 hb0
  refine ⟨algebraMap B L β / algebraMap B L b, fun Q hQ => ?_⟩
  have hαQ : α Q = algebraMap B L (a Q) / algebraMap B L b := by
    rw [ha Q hQ, Algebra.smul_def, mul_div_cancel_left₀ _ hbL]
  rw [hαQ, ← sub_div, ← map_sub, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intValuation_eq_exp_ordI Q hb0]
  have h1 : Q.intValuation (a Q - β) ≤ exp (-(n Q : ℤ)) := by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem]
    have := hβ Q hQ
    rw [← neg_sub]
    exact (Ideal.neg_mem_iff _).2 this
  calc Q.intValuation (a Q - β) / exp (-(ordI Q (Ideal.span {(b : B)}) : ℤ))
      ≤ exp (-(n Q : ℤ)) / exp (-(ordI Q (Ideal.span {(b : B)}) : ℤ)) := by
        gcongr; exact zero_le
    _ = exp ((ordI Q (Ideal.span {(b : B)}) : ℤ) - n Q) := by rw [← exp_sub]; congr 1; ring
    _ ≤ exp (E Q) := exp_le_exp.2 (by
        have := Int.self_le_toNat ((ordI Q (Ideal.span {(b : B)}) : ℤ) - E Q)
        simp only [hn] at this ⊢
        omega)

end Approx

section Fibre

variable (A : Type*) {K L : Type*} {B : Type*}
variable [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
variable [Field K] [Field L] [Algebra K L]
variable [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
variable [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]

omit [IsDedekindDomain A] [IsDedekindDomain B] [IsFractionRing B L] in
include K L in
theorem algebraMap_injective' : Function.Injective (algebraMap A B) := by
  intro x y h
  have h2 : algebraMap A L x = algebraMap A L y := by
    rw [IsScalarTower.algebraMap_apply A B L, h, ← IsScalarTower.algebraMap_apply]
  rw [IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A K L] at h2
  exact IsFractionRing.injective A K ((algebraMap K L).injective h2)

variable [Algebra.IsIntegral A B] [Module.IsTorsionFree A B]

omit [Module.IsTorsionFree A B] in
theorem liesOver_iff_under_eq (P : HeightOneSpectrum A) (Q : HeightOneSpectrum B) :
    Q.asIdeal.LiesOver P.asIdeal ↔ Q.under A = P := by
  constructor
  · intro h; exact HeightOneSpectrum.ext h.over.symm
  · rintro rfl; exact ⟨rfl⟩

omit [IsFractionRing B L] [Module.IsTorsionFree A B] in
include K L in
theorem exists_under_eq (P : HeightOneSpectrum A) : ∃ Q : HeightOneSpectrum B, Q.under A = P := by
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).2 (algebraMap_injective' A (K := K) (L := L))
  have := P.isMaximal
  obtain ⟨Q, hQm, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) P.asIdeal
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    apply P.ne_bot
    rw [hQ.over]
    exact Ideal.comap_bot_of_injective _ (algebraMap_injective' A (K := K) (L := L))
  exact ⟨⟨Q, hQm.isPrime, hQ0⟩, (liesOver_iff_under_eq A P _).1 hQ⟩

theorem finite_under_eq (P : HeightOneSpectrum A) : {Q : HeightOneSpectrum B | Q.under A = P}.Finite := by
  have := P.isMaximal
  apply ((IsDedekindDomain.primesOver_finite P.asIdeal B).preimage
    (f := fun Q : HeightOneSpectrum B => Q.asIdeal)
    (fun Q _ Q' _ h => HeightOneSpectrum.ext h)).subset
  intro Q hQ
  exact ⟨Q.isPrime, (liesOver_iff_under_eq A P Q).2 hQ⟩

theorem valuation_algebraMap_under (Q : HeightOneSpectrum B) (c : K) :
    Q.valuation L (algebraMap K L c) =
      (Q.under A).valuation K c ^ (Q.under A).asIdeal.ramificationIdx' Q.asIdeal := by
  have : Q.asIdeal.LiesOver (Q.under A).asIdeal := ⟨rfl⟩
  exact (HeightOneSpectrum.valuation_liesOver L (Q.under A) Q c).symm

end Fibre

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Inst =====
section

/-!
# S4-GOS-B, part Inst: the cotrace data of a two-chart extension

`ordDiv J`: the divisor `Q ↦ ord_Q J` of an ideal (`0` for `J = ⊥`).
`Cotrace.ofCharts`: for `Data` on `HOS A1 ⊕ HOS A2` (field `K`) and `HOS B1 ⊕ HOS B2` (field `L`) whose
valuations are the adic ones, and Dedekind charts `A_i → B_i` as in `Def_RP_GOS_B_Loc`, the `Cotrace` with
`pr = under`, `e = ramificationIdx'`, `d = ord (differentIdeal A_i B_i)`, `tr = Algebra.trace K L`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero
open scoped nonZeroDivisors

namespace RamanujanPetersson.GOS

section OrdDiv

variable {S : Type*} [CommRing S] [IsDedekindDomain S]

theorem finite_ordI_ne_zero {J : Ideal S} (hJ : J ≠ ⊥) :
    {Q : HeightOneSpectrum S | ordI Q J ≠ 0}.Finite := by
  apply (Ideal.finite_factors hJ).subset
  intro Q hQ
  have h : J ≤ Q.asIdeal := by
    by_contra h'
    exact hQ ((ordI_eq_zero_iff Q hJ).2 h')
  exact Ideal.dvd_iff_le.2 h

open Classical in
/-- The divisor `Q ↦ ord_Q J` of an ideal (`0` for `J = ⊥`). -/
def ordDiv (J : Ideal S) : HeightOneSpectrum S →₀ ℤ :=
  if hJ : J = ⊥ then 0 else
    Finsupp.ofSupportFinite (fun Q => (ordI Q J : ℤ)) ((finite_ordI_ne_zero hJ).subset fun Q hQ => by
      simp only [Function.mem_support, ne_eq, Nat.cast_eq_zero] at hQ
      exact hQ)

theorem ordDiv_apply {J : Ideal S} (hJ : J ≠ ⊥) (Q : HeightOneSpectrum S) : ordDiv J Q = ordI Q J := by
  classical
  rw [ordDiv, dif_neg hJ]
  rfl

theorem ordDiv_nonneg (J : Ideal S) : 0 ≤ ordDiv J := by
  classical
  intro Q
  by_cases hJ : J = ⊥
  · subst hJ; simp [ordDiv]
  · rw [ordDiv_apply hJ]; exact Int.natCast_nonneg _

end OrdDiv

section Builder

end Builder

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_FF =====
section

/-!
# S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`

For function fields `K → L` over `Fq` (both with the `Fq[X] ⊆ RatFunc Fq` package, compatible towers):
the chart instances (`Rfin`, `Rinf`), the cotrace `ffCotrace`, the different divisor `diffDiv` and
**`riemannHurwitz`**: `2 g_L - 2 ℓ_L(0) = [L:K] (2 g_K - 2 ℓ_K(0)) + deg Diff(L/K)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

section FF

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]

include Fq in
theorem finiteDimensional_ff : FiniteDimensional K L :=
  Module.Finite.of_restrictScalars_finite (RatFunc Fq) K L

include Fq in
theorem isSeparable_ff : Algebra.IsSeparable K L :=
  Algebra.isSeparable_tower_top_of_isSeparable (RatFunc Fq) K L

end FF

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_A_Gen =====
section

/-!
# S4-GOS-A, part 2: the conductor of `A[ϖ]` in a totally ramified extension

`S / A` is a finite torsion-free extension of Dedekind domains with Galois group `G` (`IsGaloisGroup G A S`) and
`Q` is a height-one prime of `S` with finite residue field whose inertia group is all of `G` (`hI`). Then `Q` is the
only prime of `S` over `q = Q ∩ A` (`eq_of_map_le`), so `Q ^ k ⊆ q S` for some `k`; every element of `S` is
`Q`-adically approximated by `A[ϖ]` for a uniformizer `ϖ` (`exists_adjoin_sub_mem`, residue field of `S` = that of
`A` by `Swan.exists_inertia_fixed_sub_mem`), and Nakayama over `q` gives `t ∈ A \ q` with `t S ⊆ A[ϖ]`, i.e. the
conductor of `A[ϖ]` is prime to `Q` (`exists_mem_conductor_not_mem`). No completion is used.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero
open scoped Classical Pointwise

namespace RamanujanPetersson.GOS

section Tot

variable {A S : Type*} [CommRing A] [IsDedekindDomain A] [CommRing S] [IsDedekindDomain S]
  [Algebra A S] [Module.Finite A S] [Module.IsTorsionFree A S]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G A S]
  (Q : HeightOneSpectrum S) (hI : ∀ σ : G, σ ∈ Q.asIdeal.inertia G)

omit [Module.IsTorsionFree A S] in
include hI in
/-- In the totally ramified case `Q` is the only prime of `S` over `Q ∩ A`. -/
theorem eq_of_map_le (P : Ideal S) [P.IsPrime]
    (hP : (Q.under A).asIdeal.map (algebraMap A S) ≤ P) : P = Q.asIdeal := by
  have hq := (Q.under A).isMaximal
  have hle : (Q.under A).asIdeal ≤ P.under A := Ideal.map_le_iff_le_comap.1 hP
  have heq : P.under A = (Q.under A).asIdeal :=
    (hq.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
  have : P.LiesOver (Q.under A).asIdeal := ⟨heq.symm⟩
  have : Q.asIdeal.LiesOver (Q.under A).asIdeal := ⟨rfl⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.under A).asIdeal Q.asIdeal P G
  rw [← hσ]
  exact MulAction.mem_stabilizer_iff.1 (Ideal.inertia_le_stabilizer Q.asIdeal (hI σ))

end Tot

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_A_Min =====
section

/-!
# S4-GOS-A, part 3: the minimal polynomial of an element with trivial stabilizer

`S / A` is a finite torsion-free extension of Dedekind domains with Galois group `G`. If `σ ϖ = ϖ` only for
`σ = 1`, then `minpoly A ϖ` maps to `∏_σ (X - σ ϖ)` (`minpoly_map_eq_charpoly`), has degree `|G|`,
`f'(ϖ) = ∏_{σ ≠ 1} (ϖ - σ ϖ)` (`aeval_derivative_minpoly`), and `ϖ` generates `Frac S` over `Frac A`
(`adjoin_eq_top`), the hypothesis of Mathlib's `conductor_mul_differentIdeal`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial IntermediateField
open scoped Classical nonZeroDivisors

namespace RamanujanPetersson.GOS

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

section Min

variable {A S : Type*} [CommRing A] [IsDedekindDomain A] [CommRing S] [IsDedekindDomain S]
  [Algebra A S] [Module.Finite A S] [Module.IsTorsionFree A S]
  {G : Type*} [Group G] [Fintype G] [MulSemiringAction G S] [IsGaloisGroup G A S]

omit [IsDedekindDomain A] [IsDedekindDomain S] [Module.Finite A S] [Module.IsTorsionFree A S]
  [Fintype G] in
theorem aeval_smul (σ : G) (f : A[X]) (x : S) : aeval (σ • x) f = σ • aeval x f := by
  have := IsGaloisGroup.commutes (G := G) (A := A) (B := S)
  have h := aeval_algHom_apply (MulSemiringAction.toAlgHom A S σ) x f
  simpa using h

variable {ϖ : S} (hst : ∀ σ : G, σ • ϖ = ϖ → σ = 1)

include hst in
/-- An element with trivial stabilizer has minimal polynomial `∏_σ (X - σ ϖ)`. -/
theorem minpoly_map_eq_charpoly :
    (minpoly A ϖ).map (algebraMap A S) = MulSemiringAction.charpoly G ϖ := by
  obtain ⟨p, hp, hdeg, hmon⟩ := lifts_and_natDegree_eq_and_monic
    (Algebra.IsInvariant.charpoly_mem_lifts A S G ϖ) (MulSemiringAction.monic_charpoly G ϖ)
  have hint : IsIntegral A ϖ := Algebra.IsIntegral.isIntegral ϖ
  have hev : aeval ϖ p = 0 := by
    rw [aeval_def, ← eval_map, hp, MulSemiringAction.eval_charpoly]
  have hdvd : minpoly A ϖ ∣ p := minpoly.isIntegrallyClosed_dvd hint hev
  have hroot : ∀ σ : G, aeval (σ • ϖ) (minpoly A ϖ) = 0 := by
    intro σ; rw [aeval_smul, minpoly.aeval, smul_zero]
  have hinj : Function.Injective fun σ : G => σ • ϖ := by
    intro σ τ h
    have h' : (τ⁻¹ * σ) • ϖ = ϖ := by
      simp only at h
      rw [mul_smul, h, inv_smul_smul]
    exact (inv_mul_eq_one.1 (hst _ h')).symm
  have hf0 : (minpoly A ϖ).map (algebraMap A S) ≠ 0 := ((minpoly.monic hint).map _).ne_zero
  have hsub : (Finset.univ.image fun σ : G => σ • ϖ) ⊆
      ((minpoly A ϖ).map (algebraMap A S)).roots.toFinset := by
    intro y hy
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hy
    rw [Multiset.mem_toFinset, mem_roots hf0, IsRoot, eval_map, ← aeval_def]
    exact hroot σ
  have hcard : Fintype.card G ≤ (minpoly A ϖ).natDegree := by
    calc Fintype.card G = (Finset.univ.image fun σ : G => σ • ϖ).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ ((minpoly A ϖ).map (algebraMap A S)).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card ((minpoly A ϖ).map (algebraMap A S)).roots := Multiset.toFinset_card_le _
      _ ≤ ((minpoly A ϖ).map (algebraMap A S)).natDegree := card_roots' _
      _ = (minpoly A ϖ).natDegree := (minpoly.monic hint).natDegree_map _
  have hdegp : p.natDegree = Fintype.card G := by
    rw [hdeg, MulSemiringAction.charpoly_eq, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ]
  have heq : p = minpoly A ϖ :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon hdvd (hdegp ▸ hcard)
  rw [← heq, hp]

include hst in
theorem natDegree_minpoly : (minpoly A ϖ).natDegree = Fintype.card G := by
  have hint : IsIntegral A ϖ := Algebra.IsIntegral.isIntegral ϖ
  rw [← (minpoly.monic hint).natDegree_map (algebraMap A S), minpoly_map_eq_charpoly hst,
    MulSemiringAction.charpoly_eq, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ]

end Min

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_A_Tot =====
section

/-!
# S4-GOS-A, part 4: Hilbert's different formula in the totally ramified case

`S / A` finite torsion-free extension of Dedekind domains with Galois group `G`, `Q` a height-one prime of `S` with
finite residue field and inertia group all of `G`. For a uniformizer `ϖ` of `Q`, the conductor of `A[ϖ]` is prime
to `Q` (part 2), `ϖ` has trivial stabilizer and generates `Frac S` (part 3), so Mathlib's
`conductor_mul_differentIdeal` gives `v_Q(𝔇_{S/A}) = v_Q(f'(ϖ)) = ∑_{σ ≠ 1} v_Q(ϖ - σ ϖ)`
(`ordI_differentIdeal_of_totally`).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain Polynomial
open scoped Classical Pointwise nonZeroDivisors

namespace RamanujanPetersson.GOS

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

section Tot

variable {A S : Type*} [CommRing A] [IsDedekindDomain A] [CommRing S] [IsDedekindDomain S]
  [Algebra A S] [Module.Finite A S] [Module.IsTorsionFree A S]
  {G : Type*} [Group G] [Fintype G] [MulSemiringAction G S] [IsGaloisGroup G A S]

variable (A S) in
theorem isSeparable_frac (H : Type*) [Group H] [Finite H] [MulSemiringAction H S]
    [IsGaloisGroup H A S] : Algebra.IsSeparable (FractionRing A) (FractionRing S) := by
  let := IsFractionRing.mulSemiringAction H S (FractionRing S)
  have := IsGaloisGroup.isGalois H (FractionRing A) (FractionRing S)
  infer_instance

omit [IsDedekindDomain A] [Module.Finite A S] [Module.IsTorsionFree A S] [Fintype G] in
/-- An element of `G` fixing `ϖ` fixes `A[ϖ]`, hence (through a nonzero conductor element) all of `S`. -/
theorem eq_one_of_smul_eq {ϖ t : S} (ht : t ∈ conductor A ϖ) (ht0 : t ≠ 0) (σ : G)
    (hσ : σ • ϖ = ϖ) : σ = 1 := by
  have := IsGaloisGroup.commutes (G := G) (A := A) (B := S)
  have hfix : ∀ y ∈ Algebra.adjoin A {ϖ}, σ • y = y := by
    intro y hy
    have hle : Algebra.adjoin A {ϖ} ≤
        AlgHom.equalizer (MulSemiringAction.toAlgHom A S σ) (AlgHom.id A S) :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 (by simpa [AlgHom.mem_equalizer] using hσ))
    simpa [AlgHom.mem_equalizer] using hle hy
  have := IsGaloisGroup.faithful (G := G) (A := A) (B := S)
  apply eq_of_smul_eq_smul (α := S)
  intro b
  rw [one_smul]
  have h1 := hfix _ (mem_conductor_iff.1 ht b)
  have h2 := hfix _ (mem_conductor_iff.1 ht 1)
  rw [mul_one] at h2
  rw [smul_mul', h2] at h1
  exact mul_left_cancel₀ ht0 h1

end Tot

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Gal =====
section

/-!
# S4-GOS-B, part Gal: the charts of a Galois extension of function fields

For function fields `K → L` over `Fq` and a finite group `G` with `IsGaloisGroup G K L`: the action of `G` on
the charts `Rfin Fq L`, `Rinf Fq L`, and `IsGaloisGroup G (Rfin Fq K) (Rfin Fq L)`, `IsGaloisGroup G (Rinf Fq K) (Rinf Fq L)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

section Gal

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L]

include K in
theorem smulCommClass_poly_gal : SMulCommClass G Fq[X] L :=
  ⟨fun g p x => by
    rw [← algebraMap_smul K p x, ← algebraMap_smul K p (g • x), smul_comm]⟩

end Gal

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_MASCH =====
section

/-!
# S4-GOS-C, part MASCH: coinvariants and invariants for groups of invertible order

For a finite group `G` with `|G|` invertible in the field `k`: the averaging map kills exactly the coinvariant kernel
(`coinvariantsKer_eq_ker_averageMap`), so **`finrank_coinvariants_eq_invariants`**: `dim V_G = dim V^G`.
Also `invariants_comp_map`: the invariants of `H ≤ G` acting through `f : G →* Gf` are those of `f(H)`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.GOS

open Representation Module

section Masch

variable {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G] {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

theorem averageMap_comp_apply [Invertible (Fintype.card G : k)] (g : G) (v : V) :
    ρ.averageMap (ρ g v) = ρ.averageMap v := by
  rw [averageMap, ← asAlgebraHom_single_one, ← Module.End.mul_apply, ← map_mul (asAlgebraHom ρ),
    GroupAlgebra.mul_average_right]

theorem averageMap_eq_smul_sum [Invertible (Fintype.card G : k)] (v : V) :
    ρ.averageMap v = ⅟(Fintype.card G : k) • ∑ g : G, ρ g v := by
  rw [averageMap, GroupAlgebra.average, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply]
  simp only [asAlgebraHom_of]

theorem range_averageMap [Invertible (Fintype.card G : k)] :
    LinearMap.range ρ.averageMap = ρ.invariants := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact ρ.averageMap_invariant v
  · intro v hv
    exact ⟨v, ρ.averageMap_id v hv⟩

end Masch

section Sub

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {G Gf : Type*} [Group G] [Group Gf]

theorem invariants_comp_map (τ : Representation k Gf V) (f : G →* Gf) (H : Subgroup G) :
    Representation.invariants ((τ.comp f).comp H.subtype) =
      Representation.invariants (τ.comp (H.map f).subtype) := by
  ext v
  rw [mem_invariants, mem_invariants]
  constructor
  · intro h g
    obtain ⟨y, x, hx, rfl⟩ := g
    exact h ⟨x, hx⟩
  · intro h x
    exact h ⟨f x, Subgroup.mem_map_of_mem f x.2⟩

end Sub

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_Swan_GlobPc =====
section

/-!
# S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place

If `τ • P = P'` for two height-one primes of a Dedekind domain with a Galois action, then
`v_{P'}(τ x) = v_P(x)` (`adicAdd_smul_eq`), conjugation `σ ↦ τ⁻¹ σ τ` maps the inertia group of `P'` onto that
of `P` (`conjInertia`), and the two inertia local data form a `LocData.Tower` along `τ` with trivial kernel
(`conjTower`). Isomorphic representations have equal Swan conductors and breaks (`RamFn.swan_equiv`,
`RamFn.allBrk_equiv`), so the Swan conductor and breaks of `ρ` restricted to inertia agree at `P` and `P'`.
At `∞` the base `O_∞` is local, so the cover group acts transitively on the places over `∞`
(`GalCover.exists_smul_inf`), giving `GalCover.swanInf_eq` and `GalCover.allBrkInf_eq`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson

namespace Swan

section AdicConj

end AdicConj

section ConjInertia

variable {S : Type*} [CommRing S] {G : Type*} [Group G] [MulSemiringAction G S]

theorem conj_mem_inertia (τ : G) {Q Q' : Ideal S} (h : τ • Q = Q') {σ : G} (hσ : σ ∈ Q'.inertia G) :
    τ⁻¹ * σ * τ ∈ Q.inertia G := by
  rw [Ideal.inertia, AddSubgroup.mem_inertia] at hσ ⊢
  intro x
  have hx : σ • τ • x - τ • x ∈ τ • Q := by rw [h]; exact hσ (τ • x)
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, inv_smul_smul] at hx
  rw [mul_smul, mul_smul]
  exact hx

/-- Conjugation `σ ↦ τ⁻¹ σ τ` from the inertia group of `τ • Q` to the inertia group of `Q`. -/
def conjInertia (τ : G) {Q Q' : Ideal S} (h : τ • Q = Q') : Q'.inertia G →* Q.inertia G where
  toFun σ := ⟨τ⁻¹ * σ * τ, conj_mem_inertia τ h σ.2⟩
  map_one' := Subtype.ext (by show τ⁻¹ * 1 * τ = 1; group)
  map_mul' a b := Subtype.ext (by show τ⁻¹ * ((a : G) * b) * τ = (τ⁻¹ * a * τ) * (τ⁻¹ * b * τ); group)

theorem conjInertia_coe (τ : G) {Q Q' : Ideal S} (h : τ • Q = Q') (σ : Q'.inertia G) :
    (conjInertia τ h σ : G) = τ⁻¹ * σ * τ := rfl

end ConjInertia

section ConjTower

end ConjTower

section RepEquiv

namespace RamFn

end RamFn

end RepEquiv

section ConjRep

variable {G : Type*} [Group G] {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- `ρ τ` as a linear automorphism. -/
def repEquiv (τ : G) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap (ρ τ) (ρ τ⁻¹) (LinearMap.ext fun v => ρ.self_inv_apply τ v)
    (LinearMap.ext fun v => ρ.inv_self_apply τ v)

end ConjRep

section ConjSwan

end ConjSwan

end Swan

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Place

end Place

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Swan_AS =====
section

/-!
# S4-Swan (K2), part 11: Artin-Schreier elements have one ramification jump

`LocData.ramFn_i_of_as`: if `σ y = y + c` with `v c = 0`, `v y = -N` (`N ≥ 1`), and `x y^b` is a uniformizer
for some `σ`-fixed `x` and some `b` with `v b = 0` (`p ∤ b`), then `i(σ) = N + 1` (the `L_ψ(f)` computation at
`∞`, `N = deg f`). `RamFn.ConstI R N` (every `σ ≠ 1` has `i σ = N + 1`) gives `G_u = G` for `u ≤ N`,
`G_{N+1} = 1`, `φ(m) = m` for `m ≤ N`, `G^v = G` exactly for `v ≤ N`, `Sw(ρ) = N codim V^G`, and every character
nontrivial on `G` has all breaks `N` (`ConstI.chiAllBrk`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Swan

noncomputable section

section Val

variable {L : Type*} [Field L] (v : AddValuation L (WithTop ℤ))

theorem v_natCast_nonneg (n : ℕ) : 0 ≤ v (n : L) := by
  induction n with
  | zero => rw [Nat.cast_zero, AddValuation.map_zero]; exact le_top
  | succ n ih => rw [Nat.cast_succ]; exact v.map_le_add ih (by rw [AddValuation.map_one])

theorem coe_lt_coe_add {a : ℤ} {t : WithTop ℤ} (ht : 1 ≤ t) : (a : WithTop ℤ) < a + t := by
  induction t with
  | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top a
  | coe m =>
    have hm : 1 ≤ m := by exact_mod_cast ht
    rw [← WithTop.coe_add]; exact_mod_cast (by omega : a < a + m)

theorem exists_one_add_pow {u : L} (hu : 0 ≤ v u) :
    ∀ b : ℕ, ∃ w : L, 0 ≤ v w ∧ (1 + u) ^ b = 1 + (b : L) * u + u ^ 2 * w
  | 0 => ⟨0, by rw [AddValuation.map_zero]; exact le_top, by simp⟩
  | b + 1 => by
    obtain ⟨w, hw, h⟩ := exists_one_add_pow hu b
    refine ⟨b + w + u * w, v.map_le_add (v.map_le_add (v_natCast_nonneg v b) hw) ?_, ?_⟩
    · rw [AddValuation.map_mul]; exact add_nonneg hu hw
    · rw [pow_succ, h]; push_cast; ring

/-- `v((1 + u)^b - 1) = v(u)` when `v u ≥ 1` and `v b = 0`. -/
theorem v_one_add_pow_sub_one {u : L} {N b : ℕ} (hu : v u = ((N : ℤ) : WithTop ℤ)) (hN : 1 ≤ N)
    (hb : v (b : L) = 0) : v ((1 + u) ^ b - 1) = ((N : ℤ) : WithTop ℤ) := by
  have hu0 : 0 ≤ v u := by rw [hu]; exact_mod_cast Int.natCast_nonneg N
  obtain ⟨w, hw, h⟩ := exists_one_add_pow v hu0 b
  have h1 : (1 + u) ^ b - 1 = (b : L) * u + u * (u * w) := by rw [h]; ring
  have h2 : v ((b : L) * u) = ((N : ℤ) : WithTop ℤ) := by rw [AddValuation.map_mul, hb, hu, zero_add]
  have h3 : (1 : WithTop ℤ) ≤ v (u * w) := by
    rw [AddValuation.map_mul, hu]
    calc (1 : WithTop ℤ) ≤ ((N : ℤ) : WithTop ℤ) := by exact_mod_cast hN
      _ ≤ ((N : ℤ) : WithTop ℤ) + v w := le_add_of_nonneg_right hw
  have h4 : v ((b : L) * u) < v (u * (u * w)) := by
    rw [h2, AddValuation.map_mul v u, hu]; exact coe_lt_coe_add h3
  rw [h1, AddValuation.map_add_eq_of_lt_left v h4, h2]

end Val

namespace LocData

end LocData

namespace RamFn

end RamFn

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_GlobAS2 =====
section

/-!
# S4-Swan (K2), part 23: Artin-Schreier covers at `∞`

For a Galois cover `C` whose function field `L` is generated over `Fq(X)` by `y` with `y^q = y - f`,
`deg f = N ≥ 1`, `p ∤ N`, and a place `P` of `L` over `∞`: every `σ` moves `y` by a constant of `Fq`, so
`|G| ≤ q`; the valuation `v_P(y^q) = v_P(f) = -e N` forces `q ∣ e`, hence the inertia group at `P` is all of
`G` (`e = |G| = q`) and `v_P(y) = -N`; with `q m = 1 + N b` the element `π^m y^b` is a uniformizer and
`LocData.ramFn_i_of_as` gives one ramification jump at `N` (`infRamFn_constI_as`). Headlines:
`swanInf_as` (`Sw_∞(ρ) = N · codim V^G`) and `chiAllBrk_as` (a nontrivial character has all breaks `N`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

/-- Frobenius is additive in an `Fq`-algebra. -/
theorem sub_pow_card_Fq (Fq : Type) [Field Fq] [Fintype Fq] {R : Type*} [CommRing R] [Algebra Fq R]
    (a b : R) : (a - b) ^ Fintype.card Fq = a ^ Fintype.card Fq - b ^ Fintype.card Fq := by
  have hF : ∀ x : R, FiniteField.frobeniusAlgHom Fq R x = x ^ Fintype.card Fq := fun _ => rfl
  rw [← hF, map_sub, hF, hF]

/-- Bezout for coprime `N, q`: `q m = 1 + N b`. -/
theorem exists_bezout {N q : ℕ} (hcop : Nat.Coprime N q) (hq : 1 < q) :
    ∃ b m : ℕ, q * m = 1 + N * b := by
  obtain ⟨t, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hq
  have hd := Nat.div_add_mod (N * t) q
  rw [ht.2] at hd
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  generalize N * t / (r + 1) = k at hd
  refine ⟨r * t, r * k + 1, ?_⟩
  have h2 : N * (r * t) = r * (N * t) := by ring
  rw [h2, ← hd]; ring

section ASVal

end ASVal

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Swan_GlobK4 =====
section

/-!
# S4-Swan (K2), part 24: Katz's K4 at `∞` for an Artin-Schreier cover (cover level)

`IsASGen C Fq L y f N` bundles the Artin-Schreier hypotheses (`y^q = y - f`, `deg f = N ≥ 1`, `p ∤ N`, `y`
generates). For a representation `ρ` of the cover group with `Sw_∞(ρ) < N` and a nontrivial character `χ`
(e.g. `L_ψ(f)`): `ρ ⊗ χ` has all breaks `N` (`allBrkInf_twist_as`), `Sw_∞(ρ ⊗ χ) = N · dim V`
(`swanInf_twist_as`), and no invariants under the (wild) inertia (`fixd_twist_as`); a nontrivial character has
`Sw_∞ = N` (`swanInf_char_as`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson

namespace Swan

end Swan

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

/-- Artin-Schreier generator data for a cover: `y^q = y - f`, `deg f = N ≥ 1`, `p ∤ N`, only `1` fixes `y`. -/
structure IsASGen {A : Type} [CommRing A] [IsDomain A] (C : GalCover A) (Fq : Type) [Field Fq] [Fintype Fq]
    (L : Type) [Field L] [Algebra (RatFunc Fq) L] [MulSemiringAction C.G L] (y : L) (f : RatFunc Fq) (N : ℕ) :
    Prop where
  eq : y ^ Fintype.card Fq = y - algebraMap (RatFunc Fq) L f
  ne_zero : f ≠ 0
  deg : f.intDegree = N
  one_le : 1 ≤ N
  coprime : Nat.Coprime N (Fintype.card Fq)
  gen : ∀ σ : C.G, σ • y = y → σ = 1

section K4

end K4

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Lefschetz_OinfInt =====
section

/-!
# S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`

* `frobK`, `mem_range_of_pow_card`: the elements of `k` fixed by `x ↦ x^q` are those of `𝔽_q`.
* `conjPoly`, `exists_rationalize`: every `Q ≠ 0` in `k[X]` has a multiple `Q N = R` with `R ∈ 𝔽_q[X]`
  (`R = ∏_j Q^{σ^j}`, the norm).
* `isIntegral_of_mem_Oinf`: for any algebra `𝔽_q(X) → k(X)` extending `𝔽_q[X] → k[X]`, every `f ∈ O_∞(k)`
  is integral over `O_∞(𝔽_q)` (`f = P N / R` with `deg (P N) ≤ deg R`, a sum of constants times `X^n / R`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section Frob

variable (Fq k : Type) [Field Fq] [Fintype Fq] [Field k] [Fintype k] [Algebra Fq k]

/-- The `q`-Frobenius of `k / 𝔽_q`. -/
def frobK : k ≃ₐ[Fq] k := FiniteField.frobeniusAlgEquivOfAlgebraic Fq k

theorem mem_range_of_pow_card (x : k) (hx : x ^ Fintype.card Fq = x) :
    x ∈ Set.range (algebraMap Fq k) := by
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  intro f
  obtain ⟨n, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (K := Fq) (L := k)).2 f
  show (FiniteField.frobeniusAlgEquivOfAlgebraic Fq k ^ n.1) x = x
  generalize n.1 = m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, AlgEquiv.mul_apply, show FiniteField.frobeniusAlgEquivOfAlgebraic Fq k x = x from hx, ih]

end Frob

section OinfInt

end OinfInt

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_UnrExt =====
section

/-!
# S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`

Easy direction of "`K_U` is the maximal unramified extension of `E` too": for `E ≤ M` with `M` unramified finite
Galois over `K`, `M` viewed over `E` (`IntermediateField.extendScalars h`) is unramified finite Galois over `E`
(`unrIn_extendScalars`): `Gal(M/E) → Gal(M/K)` is injective and maps inertia into inertia (`mem_inertia_comap`,
`inertia_eq_bot_of_injective`). Hence every point of `K_U` lies in an `E`-unramified finite Galois subextension
(`exists_unrIn_of_mem`), when `E ⊆ K_U` is finite over `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

section InertiaHom

variable {G G' B B' : Type} [Group G] [Group G'] [CommRing B] [CommRing B'] [MulSemiringAction G B]
  [MulSemiringAction G' B']

/-- A compatible pair (ring map `f`, group map `r`) maps inertia into inertia. -/
theorem mem_inertia_comap (f : B →+* B') (r : G' → G) (hf : ∀ (σ : G') (b : B), f (r σ • b) = σ • f b)
    (Q' : Ideal B') {σ : G'} (hσ : σ ∈ Q'.inertia G') : r σ ∈ (Q'.comap f).inertia G := by
  intro y
  show f (r σ • y - y) ∈ Q'
  rw [map_sub, hf]
  exact hσ (f y)

end InertiaHom

section Ext

variable (A : Type) {K Ω : Type} [CommRing A] [Field K] [Algebra A K] [Field Ω] [Algebra K Ω] [Algebra A Ω]
  [IsScalarTower A K Ω]
instance isScalarTower_A_E (E : IntermediateField K Ω) : IsScalarTower A E Ω :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

end Ext

section Mem

end Mem

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_UnrFix =====
section

/-!
# S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"

* `conj_mem_inertia`: inertia is stable under conjugation (translate the prime by the conjugating element).
* `mem_fixingSubgroup_iSup`: an automorphism fixes a compositum iff it fixes every piece.
* `exists_unramSet_ge`: a finite `E ⊆ K_U` lies in one unramified finite Galois `N`.
* `fix_of_unram`, `fix_of_unrIn`: an automorphism of `K̄` whose restriction to `M` is inertial fixes every unramified
  Galois `L ⊆ M` over `K`, and (if it fixes `E`) every unramified Galois `L' ⊆ M` over `E`.
* `le_sepCl_of_unrIn`: a Galois extension `L'` of `E ⊆ N` is separable over `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

section Conj

end Conj

theorem mem_fixingSubgroup_iSup {F E : Type} [Field F] [Field E] [Algebra F E] {ι : Type}
    (t : ι → IntermediateField F E) (σ : E ≃ₐ[F] E) :
    σ ∈ (⨆ i, t i).fixingSubgroup ↔ ∀ i, σ ∈ (t i).fixingSubgroup := by
  rw [← Subgroup.zpowers_le, ← IntermediateField.le_iff_le, iSup_le_iff]
  simp only [IntermediateField.le_iff_le, Subgroup.zpowers_le]

section Fix

end Fix

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Pi1Geo =====
section

/-!
# S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`

* `fixConst_iff_of_conj` / `frobConst_iff_of_conj`: "fixes the constants" and "acts as `x ↦ x^q` on the constants"
  are invariant under conjugation by a ring isomorphism.
* `kE : K_U ≃+* K_U(E)` with `theta σ = kE⁻¹ σ kE`; `theta_mem_pi1geo_iff`, `theta_isFrobLift_iff`.
* `isConst_pow_iff`, `pi1geo_pow`: the constants of level `q^d` are those of level `q` (`d ≥ 1`);
  `IsFrobLift.pow'`: `φ^d` is a `q^d`-Frobenius lift.
* `pi1Congr h : π₁(A) ≃ₜ* π₁(B)` for `h : K_U(A) = K_U(B)`, compatible with `pi1geo` and `IsFrobLift`.
* `pi1Kc : π₁(Rfin k' E) ≃ₜ* π₁(𝔽_q[X], E)` for the full constant field `k' = Kc 𝔽_q E`, with
  `pi1Kc_mem_pi1geo_iff` (level `#k'` on the left, `q` on the right) and `pi1Kc_isFrobLift_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open GalCover CurveCoh Topology

noncomputable section

/-! ### Conjugation invariance -/

section Conj

end Conj

/-! ### Levels `q^d` versus `q` -/

section Pow

theorem pow_pow_mul_self {L : Type} [Monoid L] {x : L} {Q n : ℕ} (h : x ^ Q ^ n = x) (k : ℕ) :
    x ^ Q ^ (n * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

end Pow

/-! ### `theta` -/

section Theta

end Theta

/-! ### Changing `A` with the same `K_U` -/

section Congr

variable {A B K : Type} [CommRing A] [CommRing B] [Field K] [Algebra A K] [Algebra B K]

/-- Conjugation by `equivOfEq` is continuous (after `subst` it is the identity). -/
theorem autCongr_equivOfEq_continuous {M₁ M₂ : IntermediateField K (AlgebraicClosure K)} (h : M₁ = M₂) :
    Continuous (IntermediateField.equivOfEq h).autCongr := by
  subst h
  rw [IntermediateField.equivOfEq_rfl, AlgEquiv.autCongr_refl]
  exact continuous_id

end Congr

/-! ### The full constant field -/

section KcPi1

end KcPi1

end

end Lefschetz
end RamanujanPetersson


end


