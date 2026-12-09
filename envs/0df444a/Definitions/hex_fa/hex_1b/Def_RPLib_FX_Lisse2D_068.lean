-- Prove2me | Definitions.hex_fa.hex_1b.Def_RPLib_FX_Lisse2D_068
-- name    : RPLib_FX_Lisse2D_068
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:33:23.642353+00:00
-- url     : https://prove2.me/theorems/fa1b0375-9749-5c4e-a280-2e91a0008ee5
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 068
-- statement:
--   File 068 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_PicDescent_D3`: S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`
--   * `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
--   * `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
--   * `S4.Def_RP_JacRRFam_E`: Places over an arbitrary field, part E: function fields over `K` and the product formula
--   * `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
--   * `S4.Def_RP_JacChunkB_Ext`: Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise
--   * `S4.Def_RP_JacChunkB_R`: Group chunk B2 (unit S4-JacChunkB): right translations of `G`
--   * `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
--   * `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
--   * `S4.Def_RP_JacDivisors_S`: S4-JacDivisors S (O10, scheme part, and the smooth form of Weil's extension theorem)
--   * `S4.Def_RP_IntersectC_Pos`: S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)
--   * `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_JacAlg_Zeta`: Core B algebra, part 4: the zeta link (A5) and the roots of `P_π` (A6 applied)
--   * `S4.Def_RP_Cone_E4SEq`: S4-PD E4S, part 3: the top term of the cone is `A_Γ`
--   * `S4.Def_RP_Cone_E4SFrob`: S4-PD E4frob (generic): the Frobenius on the top term of the cone
--   * `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
--   * `S4.Def_RP_Cone_H3`: S4-PD (4), E4H3: the cone's `H³` vanishes
--   * `S4.Def_RP_GOS_B_Hil`: S4-GOS-B, part Hil: Hilbert's formula and `e = |I|` on the charts of a Galois extension
--   * `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
--   * `S4.Def_RP_EtOrth_AsVan`: S4-EtOrth, part 18 (COUNT, C7 for `N = 1`): `H¹_c(L_ψ(f)) = 0` in the `π₁` model
--   * `S4.Def_RP_Lisse2D_TrL`: S4-Lisse2D, part 1a: `hcTr` is `Λ`-linear
--   * `S4.Def_RP_Lisse2D_StkA`: S4-Lisse2D, part 1c: `Λ`-linear stalks of `R^q pr_!` on `A^1_S ⟶ S`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_ea.hex_95.Def_RPLib_FX_Lisse2D_064
import Definitions.hex_58.hex_c2.Def_RPLib_FX_Lisse2D_066

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 068

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_PicDescent_D3`: S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`
* `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
* `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
* `S4.Def_RP_JacRRFam_E`: Places over an arbitrary field, part E: function fields over `K` and the product formula
* `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
* `S4.Def_RP_JacChunkB_Ext`: Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise
* `S4.Def_RP_JacChunkB_R`: Group chunk B2 (unit S4-JacChunkB): right translations of `G`
* `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
* `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
* `S4.Def_RP_JacDivisors_S`: S4-JacDivisors S (O10, scheme part, and the smooth form of Weil's extension theorem)
* `S4.Def_RP_IntersectC_Pos`: S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)
* `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_JacAlg_Zeta`: Core B algebra, part 4: the zeta link (A5) and the roots of `P_π` (A6 applied)
* `S4.Def_RP_Cone_E4SEq`: S4-PD E4S, part 3: the top term of the cone is `A_Γ`
* `S4.Def_RP_Cone_E4SFrob`: S4-PD E4frob (generic): the Frobenius on the top term of the cone
* `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
* `S4.Def_RP_Cone_H3`: S4-PD (4), E4H3: the cone's `H³` vanishes
* `S4.Def_RP_GOS_B_Hil`: S4-GOS-B, part Hil: Hilbert's formula and `e = |I|` on the charts of a Galois extension
* `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
* `S4.Def_RP_EtOrth_AsVan`: S4-EtOrth, part 18 (COUNT, C7 for `N = 1`): `H¹_c(L_ψ(f)) = 0` in the `π₁` model
* `S4.Def_RP_Lisse2D_TrL`: S4-Lisse2D, part 1a: `hcTr` is `Λ`-linear
* `S4.Def_RP_Lisse2D_StkA`: S4-Lisse2D, part 1c: `Λ`-linear stalks of `R^q pr_!` on `A^1_S ⟶ S`
-/

set_option autoImplicit false

-- ===== S3.Places_B =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 4. Function fields over `Fq`: the two rings of places -/

section FunctionFieldSetup

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-! ### Norm bridge -/

theorem norm_bridge_fin (a : Rfin Fq F) :
    algebraMap Fq[X] (RatFunc Fq) (Algebra.norm Fq[X] a) =
      Algebra.norm (RatFunc Fq) (algebraMap (Rfin Fq F) F a) := by
  have := IsIntegralClosure.isLocalization Fq[X] (RatFunc Fq) F (Rfin Fq F)
  exact (Algebra.norm_localization Fq[X] (nonZeroDivisors Fq[X]) (Rₘ := RatFunc Fq) (Sₘ := F) a).symm

theorem norm_bridge_inf (c : Rinf Fq F) :
    ((Algebra.norm (Oinf Fq) c : Oinf Fq) : RatFunc Fq) =
      Algebra.norm (RatFunc Fq) (algebraMap (Rinf Fq F) F c) := by
  have := IsIntegralClosure.isLocalization (Oinf Fq) (RatFunc Fq) F (Rinf Fq F)
  exact (Algebra.norm_localization (Oinf Fq) (nonZeroDivisors (Oinf Fq)) (Rₘ := RatFunc Fq) (Sₘ := F) c).symm

theorem two_le_card : 2 ≤ Fintype.card Fq := Fintype.one_lt_card

end FunctionFieldSetup

/-! ## 5. Places, divisors, principal divisors -/

section Divisors

end Divisors

/-! ## 6. The full constant field -/

section ConstantField

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The full constant field of `F`: the algebraic closure of `Fq` in `F`. -/
abbrev constField : IntermediateField Fq F := algebraicClosure Fq F

theorem isIntegral_of_mem_constField (c : constField Fq F) : IsIntegral Fq (c : F) :=
  (mem_algebraicClosure_iff.mp c.2).isIntegral

end ConstantField

/-! ## 7. Places of bounded degree; points with values in finite extensions of `Fq` -/

section FiniteFields

end FiniteFields

section PointCount

end PointCount

section FunctionFieldCount

end FunctionFieldCount

end RamanujanPetersson.Places

end

end

-- ===== S4.Def_RP_EtCompact_PushSec =====
section

/-!
# S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)

`j : U ⟶ X` an open immersion, `u0` generic in `U`, `G` locally constant on `U` with charts at `u0`.

* `pushTr`: the transport `(j_* G)_{x̄} → G_{ū₀}` (`x = j u0`) through `openPtIso j u0`; `pushTr_germ`.
* **`exists_push_sec`**: if every lift of `x̄` shrinks to an etale `W₂` with at most one point over `x`, then for a lift
  `b` of `x̄` to `W` and `m ∈ (j_* G)_{x̄}` fixed by the stabilizer of `b` there is a section of `j_* G` over `W` with
  germ `m` at `b`. No comparison of `Gal(u0)` with `Gal(x)` is needed: a `Gal(u0)`-element fixing the transported `b`
  is matched by a `Gal(x)`-element through the one-point chart, and the final germ identity is checked on `U`.
* `hChart_open`: lisse sheaves on an open of `Spec A` have charts at the generic point (`ChartSch.hChart` with `j`).
* **`fixed_mem_range`** (C4): for `G` lisse on `U ⊆ Spec A`, every `m ∈ (j_* G)_η̄` fixed by `II A t` is the
  specialization of a germ at `t̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.Cech

universe u

section Push

end Push

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A] [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A))
  (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

/-- **C4**: for `G` lisse on a nonempty open `U ⊆ Spec A`, every element of `(j_* G)_η̄` fixed by the inertia
group `II A t` is the specialization of a germ at `t̄`. -/
theorem fixed_mem_range {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j] [Nonempty U]
    (G : EtSh Λ U) (hG : IsLisse Λ G) (m : stalk Λ ((push j Λ).obj G) (GenBr.genPt A))
    (hm : ∀ σ ∈ II A t, galRep Λ ((push j Λ).obj G) (GenBr.genPt A) σ m = m) :
    ∃ v : stalk Λ ((push j Λ).obj G) t,
      ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app
        ((push j Λ).obj G)).hom v = m := by
  obtain ⟨x, hd, hfix⟩ := exists_sepNbd k A t ht ((push j Λ).obj G) m hm
  obtain ⟨y, hy⟩ := exists_push_sec_spec A j G hG _ _ m hfix
  exact ⟨_, (spEta_germ k A t ht _ _ _ y).trans hy⟩

end Spec

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_PicDescent_D3 =====
section

/-!
# S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`

Setting of D1 section `Rings` plus an algebra `A → A'` compatible with `F → F'`.
* `algebraMap_A_A'`: `algebraMap A A' = toA'`; `eAB : A ⊗[Fq] L ≃ₐ[A] A'`.
* `moduleFree`, `moduleFinite`, `finrank_A_A'` (`= [L : Fq]`), `formallyUnramified`, `isTorsionFree`.
* `galAct`: `Gal(L/Fq)` acts on `A'` by `galA'`; `smulCommClass`, `isInvariant` (fixed ring `A`),
  `exists_pullH_of_under_eq`: `Gal(L/Fq)` is transitive on the places of `A'` over a place of `A`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct Pointwise
open IsDedekindDomain

namespace RamanujanPetersson.PicDescent

section Pair

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))
  {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']
  (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)
  [Algebra A A'] [Algebra A F'] [IsScalarTower A F F'] [IsScalarTower A A' F']

include hli hsp hA hA' hc in
theorem moduleFree : Module.Free A A' :=
  Module.Free.of_equiv (eAB hli hsp hA hA' hc).toLinearEquiv

include hli hsp hA hA' hc in
theorem moduleFinite [Module.Finite Fq L] : Module.Finite A A' :=
  Module.Finite.equiv (eAB hli hsp hA hA' hc).toLinearEquiv

include hli hsp hA hA' hc in
theorem finrank_A_A' [Nontrivial A] : Module.finrank A A' = Module.finrank Fq L :=
  (eAB hli hsp hA hA' hc).toLinearEquiv.finrank_eq.symm.trans Module.finrank_baseChange

include hli hsp hA hA' hc in
theorem formallyUnramified [Algebra.IsSeparable Fq L] : Algebra.FormallyUnramified A A' := by
  haveI := Algebra.FormallyUnramified.of_isSeparable Fq L
  exact Algebra.FormallyUnramified.of_equiv (eAB hli hsp hA hA' hc)

end Pair

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_CP4a_Bdry =====
section

/-!
# S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)

* `trueTau D ψ`, `trueH D ψ`, `trueTau_spec` (`ψ⁻¹ • P s = h_s • P (τ s)`), `trueCompat`: the boundary permutation of
  `ψ` WITH its defining property (`BdryData.frobTau` is a bare choice without it).
* `sres D s := bres (P s)`: injective (`sres_injective`); `sres (τ s) = (sres s)^q` for `ψ = φ⁻¹` (`sres_trueTau`).
* `iterate_trueTau_eq_iff`: `τ^m s = s ↔ sres s` has values in `𝔽_{q^m}`.
* `levelField k0 M m` (`x^{q^m} = x`), `card_levelField`, `finrank_levelField` (`= m`).
* `card_fix_eq`: `#{s | τ^m s = s} = #Hom_{k0}(R0, 𝔽_{q^m})`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

open scoped Pointwise

noncomputable section

section True

end True

section Level

end Level

section Sres

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K]
  {p e : ℕ} [Fact p.Prime] [CharP K p] (he : 0 < e)
  (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
  (hgood : ∀ Q : Ideal (proChart A K R0), IsBdryPrime A K R0 Q →
    Finite (R0 ⧸ Q.under R0) ∧ ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d)
  {q : ℕ} {S : Type} (D : BdryData A K q R0 S) (hDB : ∀ Q, D.B Q ↔ IsBdryPrime A K R0 Q)

set_option synthInstance.maxHeartbeats 200000 in
/-- `sres (τ s) = Frob_q ∘ sres s` for the true boundary permutation of `φ⁻¹`. -/
theorem sres_trueTau (hq : q = p ^ e) {φ : Pi1 A K} (hφ : IsFrobLift A K q φ) (s : S) (r : R0) :
    sres he hζ hgood D hDB (trueTau D φ⁻¹ s) r = sres he hζ hgood D hDB s r ^ q := by
  subst hq
  have hs := (hDB _).1 (D.mem s)
  have ht := (hDB _).1 (D.mem (trueTau D φ⁻¹ s))
  have h1 := bres_geo he hζ hgood (trueH D φ⁻¹ s).2 (D.P (trueTau D φ⁻¹ s)) ht
  have h2 : ((trueH D φ⁻¹ s : pi1geo A K (p ^ e)) : Pi1 A K) • D.P (trueTau D φ⁻¹ s) = φ • D.P s :=
    (trueTau_spec D φ⁻¹ s).symm.trans (congrArg (fun g : Pi1 A K => g • D.P s) (inv_inv φ))
  have h3 := bres_congr he hζ hgood h2 (isBdryPrime_smul A K R0 _ ht) (isBdryPrime_smul A K R0 φ hs)
  show bres he hζ hgood (D.P (trueTau D φ⁻¹ s)) ht r = bres he hζ hgood (D.P s) hs r ^ (p ^ e)
  rw [← h1, h3, bres_frob he hζ hgood hφ (D.P s) hs]

end Sres

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_PicDescent_D5 =====
section

/-!
# S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension

For `h : RR.IsConstExt Fq F L F' c` with `constField Fq F = ⊥`, `π = frobL Fq L` the ARITHMETIC Frobenius `x ↦ x ^ q`
of `L / Fq` (review R4), acting on `F' = L ⊗ F` by `frobF h = π ⊗ id`, on divisors by `actD h π` and on classes by
`actPic h π`:
* `conormPic h : Pic Fq F →+ Pic L F'`, `degPic_conormPic` (degree preserved), `actPic_conormPic` (image is fixed);
* `conormPic_injective` (Hilbert 90 for `L / Fq`, `hilbert90_cyclic`);
* `exists_conormPic_eq`: every `π`-fixed class comes from `F` (Hilbert 90 for `F' / F` plus surjectivity of the norm
  `L^× → Fq^×`, i.e. `Br(Fq) = 0`, `exists_pnorm_frob_eq`);
* **`picEquiv h hk : Pic Fq F ≃+ fixedPic h`** (`Pic(F) = Pic(F')^π`) and
  **`pic0Equiv h hk : Pic0 Fq F ≃+ (fixedPic h ⊓ Pic0 L F')`** (`Pic⁰(F) = Pic⁰(F')^π`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Toolkit

end Toolkit

section Frob

end Frob

section Descent

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
variable {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
variable (h : RR.IsConstExt Fq F L F' c)

/-! ### Places and divisors -/

/-! ### The Frobenius on `F'` -/

/-- The arithmetic Frobenius `π ⊗ id` on `F' = L ⊗ F`. -/
noncomputable def frobF : F' ≃ₐ[F] F' := gal h.linearIndependent h.span (frobL Fq L)

theorem frobF_apply (x : F') : frobF h x = gal h.linearIndependent h.span (frobL Fq L) x := rfl

theorem frobF_algebraMap_L (l : L) : frobF h (algebraMap L F' l) = algebraMap L F' (frobL Fq L l) :=
  gal_algebraMap_L h.linearIndependent h.span (frobL Fq L) l

/-! ### `Pic` -/

end Descent

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_JacRRFam_E =====
section

/-!
# Places over an arbitrary field, part E: function fields over `K` and the product formula

For a function field `F / K(x)` over an arbitrary field `K`: the rings `Rfin`, `Rinf` of S3-Places have
finite-dimensional quotients (`FDQ`), `dim_K Rfin/(a) = deg_x N(a)`, `dim_K Rinf/(c) = -deg_x N(c)`
(Smith normal form over the PIDs `K[X]` and `Oinf K`), hence the product formula
`degS_fin_add_degS_inf` with no finiteness assumption on `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' Rfin Rinf)

section Smith

end Smith

section FunctionFieldSetup

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

instance fdq_Rinf : FDQ K (Rinf K F) where
  finite _ hc := (dq_span_eq_dq_norm K (R := Oinf K) (fun _ hd => (finrank_quot_Oinf hd).1) hc).1

end FunctionFieldSetup

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacSymB_Map =====
section

/-!
# S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants

`xMap f : X^g → Y^g` and `symMap f : Sym^g → Sym^g` for an algebra map `f : B → B'`. Over a field, a surjective `f` has a
linear section `s`, and `s^⊗g` is `S_g`-equivariant, so `symMap f` is surjective in every characteristic.
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section Map

end Map

section Section

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

theorem secMap_smul (s : B' →ₗ[k] B) (σ : Equiv.Perm (Fin g)) (x : XPow k B' g) :
    secMap s (σ • x) = σ • secMap s x := by
  rw [perm_smul_def, perm_smul_def]
  change ((secMap s).comp (permHom σ).toLinearMap) x = ((permHom σ).toLinearMap.comp (secMap s)) x
  congr 1
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro b
  simp [secMap, PiTensorProduct.map_tprod]

theorem xMap_secMap (f : B →ₐ[k] B') (s : B' →ₗ[k] B) (hs : ∀ b, f (s b) = b) (x : XPow k B' g) :
    xMap f (secMap s x) = x := by
  change ((xMap f).toLinearMap.comp (secMap s)) x = (LinearMap.id : XPow k B' g →ₗ[k] XPow k B' g) x
  congr 1
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro b
  simp [secMap, PiTensorProduct.map_tprod, hs]

end Section

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacChunkB_Ext =====
section

/-!
# Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise

* `G_ext`: two `k`-morphisms from a reduced `k`-scheme locally of finite type into `G H` that agree on closed
  points are equal (the charts of `G H` are separated, `G H` itself need not be known separated);
* `glueG`: morphisms into `G H` on the members of a family of open immersions covering the closed points glue,
  once they agree on closed points;
* `PtT`, `lamT`: total versions of `Pt` and `lamB` (value `1` away from closed points).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

section Ext

end Ext

section Glue

end Glue

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- `G_ext` in terms of `PtT` values. -/
theorem G_ext_Pt {T : Scheme.{u}} [IsReduced T] (sT : T ⟶ Spec (.of k)) [LocallyOfFiniteType sT]
    (f g : T ⟶ G C.H) (hf : f ≫ sG C.H = sT) (hg : g ≫ sG C.H = sT)
    (h : ∀ t, IsClosed {t} → C.PtT (f t) = C.PtT (g t)) : f = g :=
  G_ext C.H sT f g hf hg fun t ht =>
    C.PtT_inj _ _ (isClosed_singleton_apply sT (G C.H ↘ Spec (.of k)) f hf t ht)
      (isClosed_singleton_apply sT (G C.H ↘ Spec (.of k)) g hg t ht) (h t ht)

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_R =====
section

/-!
# Group chunk B2 (unit S4-JacChunkB): right translations of `G`

* `Rb b`: `g ↦ act (g, b)`, value `PtT g * λ_b`;
* `Rinv b`: glued from `ι σ ∘ ρ_b⁻¹` on the target of `ρ_b`, value `PtT g * λ_b⁻¹`;
* `exists_R`: for every `τ ∈ H` a `k`-endomorphism `R` of `G` with `PtT (R g) = PtT g * τ` at closed points.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

section Rinv

variable (b : X) (hb : IsClosed {b})

lemma PtT_Rinv (g : G C.H) (hg : IsClosed {g}) : C.PtT (C.Rinv b hb g) = C.PtT g * (C.lamB b hb)⁻¹ := by
  obtain ⟨σ, p, rfl⟩ := C.rinv_cov b hb g hg
  have hp : IsClosed {p} := isClosed_of_inj _ ((C.rho b hb).symm.toPartialMap.domain.ι ≫ ι C.H σ).continuous
    ((C.rho b hb).symm.toPartialMap.domain.ι ≫ ι C.H σ).isOpenEmbedding.injective p hg
  have hq : IsClosed {p.1} := isClosed_val (k := k) _ p hp
  obtain ⟨hw, hl⟩ := C.rhoInv_spec b hb p hq
  have e : C.Rinv b hb (((C.rho b hb).symm.toPartialMap.domain.ι ≫ ι C.H σ) p) =
      ι C.H σ ((C.rho b hb).symm.toPartialMap.hom p) :=
    glueG_apply C.H (sG C.H) (fun _ : C.H => (C.rho b hb).symm.toPartialMap.domain.toScheme)
      (fun σ => (C.rho b hb).symm.toPartialMap.domain.ι ≫ ι C.H σ)
      (fun σ => (C.rho b hb).symm.toPartialMap.hom ≫ ι C.H σ) (C.rinv_cov b hb) (C.rinv_over b hb)
      (C.rinv_comp b hb) σ p
  rw [e]
  show C.PtT (ι C.H σ _) = C.PtT (ι C.H σ p.1) * _
  rw [C.PtT_ι σ _ hw, C.PtT_ι σ _ hq, hl, mul_assoc]

end Rinv

variable [GeometricallyReduced (X ↘ Spec (.of k))]

lemma liftb_sGX (b : X) (hb : IsClosed {b}) : C.liftb b hb ≫ C.sGX = sG C.H := by
  show C.liftb b hb ≫ pullback.fst (sG C.H) (X ↘ Spec (.of k)) ≫ sG C.H = sG C.H
  rw [← Category.assoc, C.liftb_fst b hb, Category.id_comp]

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Inv =====
section

/-!
# Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point

* `Uv v`: the open `{x | (v, x) ∈ range Ψ}` of `X`; on it `sv v := trS (secL v) Ψ` picks `z ∈ Ω` with
  `m z = v`, `pr₂ z = x`, so `λ_{pr₁ z} = λ_v λ_x⁻¹`;
* `ginv`: glued over the charts `ι σ` restricted to `Uv v`, from `x ↦ R_{σ⁻¹} (ι λ_v⁻¹ (pr₁ z))`;
  `PtT (ginv g) = (PtT g)⁻¹` at closed points;
* `ptH h`: the closed point of `G` named by `h ∈ H`; `eta`: the `k`-point at `ptH 1`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- At a closed point `p` of `Uv v`, `z := sv v p` is closed and `λ_{pr₁ z} = λ_v λ_p⁻¹`. -/
lemma sv_spec (v : X) (hv : IsClosed {v}) (p : (C.Uv v hv).toScheme) (hp : IsClosed {p}) :
    IsClosed {(C.sv v hv p).1} ∧
    C.lamT (pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) (C.sv v hv p).1) =
      C.lamB v hv * (C.lamT p.1)⁻¹ := by
  have hz : IsClosed {C.sv v hv p} :=
    isClosed_singleton_apply ((C.Uv v hv).ι ≫ X ↘ Spec (.of k))
      (C.Ω.ι ≫ pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) ≫ X ↘ Spec (.of k)) (C.sv v hv)
      (C.sv_over v hv) p hp
  have hz1 := C.isClosed_Ωval _ hz
  refine ⟨hz1, ?_⟩
  have hΨ : C.Ψ (C.sv v hv p) = secL (sX := X ↘ Spec (.of k)) v hv p.1 :=
    congrArg (fun φ => φ p) (trS_Φ (secL (sX := X ↘ Spec (.of k)) v hv) C.Ψ)
  have e1 : C.m (C.sv v hv p) = pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) (C.Ψ (C.sv v hv p)) :=
    (congrArg (fun φ => φ (C.sv v hv p)) C.Ψ_fst).symm
  have hm : C.m (C.sv v hv p) = v := by rw [e1, hΨ, secL_apply_fst]
  have e2 : pullback.snd (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) (C.sv v hv p).1 =
      pullback.snd (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) (C.Ψ (C.sv v hv p)) :=
    (congrArg (fun φ => φ (C.sv v hv p)) C.Ψ_snd).symm
  have hs : pullback.snd (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) (C.sv v hv p).1 = p.1 := by
    rw [e2, hΨ, secL_apply_snd]
  have hl := C.lamT_mul (C.sv v hv p) hz1
  rw [hs, hm, C.lamT_eq v hv] at hl
  exact eq_mul_inv_of_mul_eq hl

lemma PtT_ptH (h : C.H) : C.PtT (C.ptH h) = h := by
  rw [C.PtT_eq _ (C.isClosed_ptH h)]
  exact congrArg Subtype.val (C.PtEquiv.apply_symm_apply h)

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacSymB_Glue =====
section

/-!
# S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)

The charts `Spec Sym^g B_A` (`A` a nonempty finite subset of `k`) form a diagram of open immersions
(`Sym^g B_A' = (Sym^g B_A)[1/N w]`, file SymLoc), and the diagram is locally directed: a prime of `Sym^g B_K` that
avoids `N w_{K,I}` and `N w_{K,J}` avoids `N w_{K,I ∪ J}`, because `w_{K,I} w_{K,J} = w_{K,I ∪ J} w_{K,(I∖K) ∩ (J∖K)}`.
`Sym^g X` is the colimit (Mathlib's locally directed gluing).
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

namespace RamanujanPetersson.JacSym

section GlueAlg

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F} {g : ℕ}

theorem chartMap_refl {A : Finset k} (h : A ⊆ A) : chartMap x g h = AlgHom.id k _ := by
  rw [chartMap, Subalgebra.inclusion_self, symMap_id]

theorem chartMap_trans {A A' A'' : Finset k} (h1 : A ⊆ A') (h2 : A' ⊆ A'') :
    (chartMap x g h2).comp (chartMap x g h1) = chartMap x g (h1.trans h2) := by
  have e : (Subalgebra.inclusion (chartRing_mono x h2)).comp (Subalgebra.inclusion (chartRing_mono x h1)) =
      Subalgebra.inclusion (chartRing_mono x (h1.trans h2)) :=
    AlgHom.ext fun y => Subalgebra.inclusion_inclusion (chartRing_mono x h1) (chartRing_mono x h2) y
  rw [chartMap, chartMap, chartMap, ← symMap_comp, e]

end GlueAlg

section GlueScheme

universe u

end GlueScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacDivisors_S =====
section

/-!
# S4-JacDivisors S (O10, scheme part, and the smooth form of Weil's extension theorem)
* `isRegularLocalRing_stalk_of_smooth`: the local rings of a smooth `k`-scheme are regular
  (standard smooth charts are étale over a polynomial ring, file R).
* `uniqueFactorizationMonoid_stalk_of_smooth`: they are factorial (file G, Auslander-Buchsbaum).
* `domain_eq_top_of_smooth`, `domain_eq_top_of_smooth_of_isProper` (Milne I.3.2): for `k`
  algebraically closed, `V` smooth over `k` with `V` and `V ×_k V` integral, every rational map
  from `V` to a separated group `G` over `k` (locally of finite type, valuative existence, e.g.
  proper) is defined everywhere.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj CartesianMonoidalCategory

universe u

/-- The local rings of a smooth scheme over a field are factorial. -/
theorem uniqueFactorizationMonoid_stalk_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] (x : X) :
    UniqueFactorizationMonoid (X.presheaf.stalk x) :=
  haveI := isRegularLocalRing_stalk_of_smooth f x
  uniqueFactorizationMonoid_of_isRegularLocalRing _

section

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_IntersectC_Pos =====
section

/-!
# S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)

* `le_coheight_closed`: closed points have codimension `≥ g` (homogeneity).
* `len_pos`: a closed subscheme with finite nonempty support has positive length.
* `zid_nonempty`: `i ≤ g` translates of `supp D` always meet, when translates separate points.
* **L36** `inum_pos`: `0 < (D^g)` for an effective Weil divisor whose translates separate points.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory
  TopologicalSpace

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

/-- Up to `g` translates of `supp D` always meet. -/
theorem zid_nonempty (hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x))
    {g : ℕ} (hg : ∃ x : A.left, (g : ℕ∞) ≤ Order.height x) {D : AlgebraicCycle A.left ℤ}
    (hW : D ∈ weilDivisors A.left)
    (hsep : ∀ b b' : 𝟙_ (Over (Spec (.of k))) ⟶ A, b ≠ b' → ∃ a,
      pt A (b * a) ∈ ((effI D).support : Set A.left) ∧
        pt A (b' * a) ∉ ((effI D).support : Set A.left))
    (i : ℕ) (hi : i ≤ g) (a : Fin i → (𝟙_ (Over (Spec (.of k))) ⟶ A)) :
    ((Zid A (fun _ => effI D) a).support : Set A.left).Nonempty := by
  induction i with
  | zero =>
    exact ⟨genericPoint A.left, by
      rw [coe_support_Zid]; exact Set.mem_iInter.mpr fun j => j.elim0⟩
  | succ i ih =>
    rw [← Fin.snoc_init_self a]
    exact step A hufd hg hW hsep (by omega) _ (ih (by omega) _) _

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_IsogDegB_Frob =====
section

/-!
# S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)

* If `π♯ : 𝒪_{A,e} → 𝒪_{A,e}` lands in the subring generated by `k` and the `p`-th powers
  (`CharP k p`), then `dπ = 1` (`dφ_eq_one_of_frob`): tangent vectors are pointed derivations, and
  these kill constants and `p`-th powers.
* For a commutative `A`, `polyEnd π F = F(π) = ∏ (π^∘n)^{F_n}` in the Hom-group; it is a
  homomorphism, `F ↦ F(π)` is additive, and `t ≫ π = 1` gives `t ≫ F(π) = t ^ F(0)`.
* Hence `dπ = 1` gives `d F(π) = F(0)`, and for `p ∤ F(0)` the map `F(π)` is a dominant separable
  isogeny with `deg F(π) = #Ker F(π)(k)` (`polyEnd_separable`).
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA Polynomial

universe u

section Kill

end Kill

section Poly

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]

/-- **L28.** If `dπ = 1` and `p ∤ F(0)`, then `F(π)` is dominant and separable with
`deg F(π) = #Ker F(π)(k)`. -/
theorem polyEnd_separable (π : A ⟶ A) [IsMonHom π] (hπ : dφ π = 1) (p : ℕ) [CharP k p]
    [IsAlgClosed k] [IsProper A.hom] [IsIntegral A.left] (F : ℤ[X])
    (hp : ¬ (p : ℤ) ∣ F.coeff 0) :
    ∃ _ : IsDominant (polyEnd π F).left,
      @Algebra.IsSeparable A.left.functionField A.left.functionField _ _
        (ffAlgebra (polyEnd π F).left) ∧
      degree (polyEnd π F).left = Nat.card (kerPts A (polyEnd π F)) :=
  separable_of_injective _ (dφ_polyEnd_injective π hπ p F hp)

end Poly

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_JacAlg_Zeta =====
section

/-!
# Core B algebra, part 4: the zeta link (A5) and the roots of `P_π` (A6 applied)

* `deg_one_sub_X_pow`: `deg(1 - π^m) = ∏_j (1 - a_j^m)` over the roots `a_j` of `P_π` (A5).
* `card_ker_one_sub_X_pow`: `#Ker(1 - π^m) = deg(1 - π^m)` (D3, `p ∤ 1`).
* `roots_charPoly_eq`, `charPoly_map_eq_prod`: with `h_m = ∏_i (1 - ω_i^m)` and RH `|ω_i| = √q`, the complex
  roots of `P_π` are the `ω_i` and `P_π = ∏_i (X - ω_i)` (A6 via `multiset_eq_of_prod_one_sub_pow_sqrt`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial

namespace DegreeData

variable {A : Type*} [AddCommGroup A] {π : Module.End ℤ A} {g p : ℕ} (D : DegreeData π g p)

section Roots

end Roots

/-- CB2 over `ℂ`: `P_π = ∏_i (X - ω_i)`. -/
theorem charPoly_map_eq_prod (hπ : Function.Injective π) {q : ℝ} (hq : 1 < q) (ω : Multiset ℂ)
    (hω : ∀ w ∈ ω, ‖w‖ = Real.sqrt q)
    (h : ∀ m : ℕ, 1 ≤ m → (D.deg (1 - X ^ m) : ℂ) = (ω.map fun w => 1 - w ^ m).prod) :
    D.charPoly.map (algebraMap ℚ ℂ) = (ω.map fun w => X - C w).prod := by
  rw [← D.roots_charPoly_eq hπ hq ω hω h]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (D.charPoly_monic.map _)
    IsAlgClosed.card_roots_eq_natDegree).symm

end DegreeData

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_Cone_E4SEq =====
section

/-!
# S4-PD E4S, part 3: the top term of the cone is `A_Γ`

From `ResHyp` (E4SRes): `R̄ : C = coker d¹ → A` is injective, `Ψ : A_Γ → C`, `[w] ↦ [ε_{s0} · w]` at `s0`, satisfies
`R̄ (Ψ [w]) = N_P · w`, and is a `Gf`-equivariant bijection.
* `cokResEquiv H hπ : C ≃ₗ[Λ] A_Γ`, `cokResEquiv_equiv`: it intertwines `cokRep (d1I ..)` and `rRepΓ π Γ`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} {S : Type} [Fintype S] [DecidableEq S]
  {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  (hπ : IsOpen (π.ker : Set G))

namespace ResHyp

variable (H : ResHyp Λ π Γ I)

theorem Psi_mk (w : MonoidAlgebra Λ Gf) : H.Psi hπ (Coinvariants.mk _ w) = H.psiL hπ w := rfl

theorem Psi_injective : Function.Injective (H.Psi hπ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨w, rfl⟩ := Coinvariants.mk_surjective _ x
  have h := congrArg (H.resQ hπ) hx
  rw [map_zero, Psi_mk, resQ_psiL] at h
  exact (Submodule.Quotient.mk_eq_zero _).2 (mem_ker_of_nrmS_mul π Γ w h)

theorem Psi_surjective : Function.Surjective (H.Psi hπ) := by
  intro y
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨U, hU⟩ := H.exists_resL_eq e
  refine ⟨Coinvariants.mk _ U, H.resQ_injective hπ ?_⟩
  rw [Psi_mk, resQ_psiL, resQ_mk, hU]

theorem Psi_equiv (h : Gf) (x : AΓ (Λ := Λ) π Γ) :
    H.Psi hπ (rRepΓ π Γ h x) = cokRep (d1I Λ π Γ I hπ) h (H.Psi hπ x) := by
  refine Coinvariants.induction_on x fun w => ?_
  rw [rRepΓ_mk, Psi_mk, Psi_mk, psiL_apply, psiL_apply]
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk (rho2 Λ π Γ I h (Pi.single H.s0 (H.epsL w)))
  congr 1
  funext s
  by_cases hs : s = H.s0
  · subst hs
    show Pi.single (M := fun s => Z1 (regRep Λ π) (Γ ⊓ I s)) H.s0 (H.epsL (w * single h⁻¹ 1)) H.s0 =
      eRep π (Γ ⊓ I H.s0) h (Pi.single (M := fun s => Z1 (regRep Λ π) (Γ ⊓ I s)) H.s0 (H.epsL w) H.s0)
    rw [Pi.single_eq_same, Pi.single_eq_same]
    refine Subtype.ext (funext fun g => ?_)
    show _ * (w * single h⁻¹ 1) = _ * w * single h⁻¹ 1
    rw [mul_assoc]
  · show Pi.single (M := fun s => Z1 (regRep Λ π) (Γ ⊓ I s)) H.s0 (H.epsL (w * single h⁻¹ 1)) s =
      eRep π (Γ ⊓ I s) h (Pi.single (M := fun s => Z1 (regRep Λ π) (Γ ⊓ I s)) H.s0 (H.epsL w) s)
    rw [Pi.single_eq_of_ne hs, Pi.single_eq_of_ne hs, map_zero]

/-- **E4S**: the top term `C = coker (d¹ : P¹ → P²)` of the cone is `A_Γ = Λ[Gf]_Γ`. -/
def cokResEquiv :
    (((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) ⧸ LinearMap.range (d1I Λ π Γ I hπ).toLinearMap) ≃ₗ[Λ]
      AΓ (Λ := Λ) π Γ :=
  (LinearEquiv.ofBijective (H.Psi hπ) ⟨H.Psi_injective hπ, H.Psi_surjective hπ⟩).symm

theorem cokResEquiv_symm_apply (x : AΓ (Λ := Λ) π Γ) : (H.cokResEquiv hπ).symm x = H.Psi hπ x := rfl

/-- `cokResEquiv` intertwines `cokRep (d1I ..)` and `rRepΓ π Γ`. -/
theorem cokResEquiv_equiv (h : Gf)
    (y : ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) ⧸ LinearMap.range (d1I Λ π Γ I hπ).toLinearMap) :
    H.cokResEquiv hπ (cokRep (d1I Λ π Γ I hπ) h y) = rRepΓ π Γ h (H.cokResEquiv hπ y) := by
  apply (H.cokResEquiv hπ).symm.injective
  rw [LinearEquiv.symm_apply_apply, cokResEquiv_symm_apply, Psi_equiv, ← cokResEquiv_symm_apply,
    LinearEquiv.symm_apply_apply]

end ResHyp

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SFrob =====
section

/-!
# S4-PD E4frob (generic): the Frobenius on the top term of the cone

For `ψ` with boundary data `(t, h)` (`BdryCompat`), bijective `t`, conjugate decomposition images `hD` and the twist
`hTW : e(φ_s⁻¹ σ_s φ_s) = c • e(σ_{t s})` (`φ_s = ψ h_s`), the residue carries the cone Frobenius `frob2` to
`c • (π ψ) ·` (`resL_frob2`), so `cokResEquiv` carries it to `c • lftΓ ψ` (`cokResEquiv_frob`).
* `single_mul_nrmS`: `x · N_{D'} = N_D · x` for `D = x D' x⁻¹`; `map_conj_mem`: `π ψ` normalises `π(Γ)`.
* `lftΓ ψ : A_Γ → A_Γ`, `[a] ↦ [π(ψ) a]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation

section Nrm

end Nrm

section Lft

end Lft

section Frob

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S]
  {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  (hπ : IsOpen (π.ker : Set G)) (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

namespace ResHyp

variable (H : ResHyp Λ π Γ I) (c : Λ)

/-- **`cokResEquiv` carries the cone Frobenius to `c • lftΓ ψ`.** -/
theorem cokResEquiv_frob
    (hD : ∀ s d, d ∈ (Γ ⊓ I (t s)).map π ↔ π (ψ * h s) * d * (π (ψ * h s))⁻¹ ∈ (Γ ⊓ I s).map π)
    (ht : Function.Bijective t)
    (hTW : ∀ s (e : Z1 (regRep Λ π) (Γ ⊓ I (t s))),
      (e : ↥(Γ ⊓ I (t s)) → MonoidAlgebra Λ Gf) (conjSub (ψ * h s) (bdry_mem Γ I ψ t h hI s) (H.sg s)) =
        c • (e : ↥(Γ ⊓ I (t s)) → MonoidAlgebra Λ Gf) (H.sg (t s)))
    (e : (s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) :
    H.cokResEquiv hπ (Submodule.Quotient.mk (frob2 (regRep Λ π) Γ I ψ t h hI e)) =
      c • lftΓ π Γ ψ (H.cokResEquiv hπ (Submodule.Quotient.mk e)) := by
  obtain ⟨a, ha⟩ := Coinvariants.mk_surjective _ (H.cokResEquiv hπ (Submodule.Quotient.mk e))
  have he : H.resL e = nrmS Λ (Γ.map π) * a := by
    have h1 : (Submodule.Quotient.mk e : ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) ⧸
        LinearMap.range (d1I Λ π Γ I hπ).toLinearMap) = H.Psi hπ (Coinvariants.mk _ a) := by
      rw [ha, ← cokResEquiv_symm_apply, LinearEquiv.symm_apply_apply]
    rw [← H.resQ_mk hπ, h1, Psi_mk, resQ_psiL]
  rw [← ha, lftΓ_mk]
  apply (H.cokResEquiv hπ).symm.injective
  rw [LinearEquiv.symm_apply_apply, map_smul, cokResEquiv_symm_apply, Psi_mk]
  apply H.resQ_injective hπ
  rw [resQ_mk, map_smul, resQ_psiL, H.resL_frob2 ψ t h hI c hD ht hTW, he, ← mul_assoc, ← mul_assoc,
    single_mul_nrmS (Γ.map π) (Γ.map π) (π ψ) (map_conj_mem π Γ ψ)]

end ResHyp

end Frob

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_H2Tot =====
section

/-!
# S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius

Given a `ResHyp` `H` (E4S), `H.cokResEquiv : H²K(PC) = coker d¹ ≃ A_Γ = Λ[Gf]_Γ` carries
* the block projection `h2PB ω` to `eBΓ ω` (`eB ω` on `A_Γ`): `cok_h2PB` (via `h2PB_Psi`, checked on `resQ`);
* the twisted Frobenius `h2Op γ ψ^m` to `rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m`: `cokE_h2R`, `h2Op_eq`, `frobH2K_pow`,
  `cokE_frob_pow` (under the hypotheses of `cokResEquiv_frob`; `cokE` = `cokResEquiv` on `H2K`);
* headline `trace_h2_tot`: `Tr(h2PB ω ∘ h2Op γ ψ^m | H²K(PC)) = Tr(eBΓ ω ∘ rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m | A_Γ)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section Tot

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S]
  {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  (hπ : IsOpen (π.ker : Set G)) (H : ResHyp Λ π Γ I)

/-- **`cokResEquiv` carries `h2PB ω` to `eBΓ ω`.** -/
theorem cok_h2PB (ω : Blk (Γ.map π)) (y : H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ)) :
    H.cokResEquiv hπ (h2PB Λ π Γ I hπ ω y) = eBΓ Λ π Γ ω (H.cokResEquiv hπ y) := by
  obtain ⟨x, rfl⟩ := (H.cokResEquiv hπ).symm.surjective y
  rw [LinearEquiv.apply_symm_apply, ResHyp.cokResEquiv_symm_apply, h2PB_Psi, ← ResHyp.cokResEquiv_symm_apply,
    LinearEquiv.apply_symm_apply]

section Op

end Op

end Tot

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_H3 =====
section

/-!
# S4-PD (4), E4H3: the cone's `H³` vanishes

The cone's `H³` is `Π_s H²(Γ ⊓ I_s, M)`. For `Γ = π₁^geo` and closed `I_s` every factor vanishes by `cd_l ≤ 1` for
closed subgroups of `π₁^geo` (`CdOne.h2_closed_eq_zero`, with `Pic(V̄)/l = 0` as the explicit hypothesis). Stated in the
`H2All` form consumed by `PerfectCx` (`hall`, `hallI` of `ResHyp.h2Equiv`):
* `h2All_closed`, `h2All_geo` (`hall`), `h2All_geo_inf_inertia` (`hallI`, any ideal `Q` of a pro-chart).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh RamanujanPetersson.PerfectCx

section H3

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]
  {p : ℕ} [Fact p.Prime] [CharP K p]
  (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] {e : ℕ} (he : 0 < e) (hq : Fintype.card Fq = p ^ e)
  [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [Algebra.IsAlgebraic (RatFunc Fq) K]

include he hq in
/-- `H²(Δ, -) = 0` (`H2All`) for a closed `Δ ≤ π₁^geo`, given `Pic(V̄)/l = 0`. -/
theorem h2All_closed (hperf : ∀ (P : Ideal A) [P.IsMaximal], PerfectField P.ResidueField)
    (l : ℕ) [Fact l.Prime] (hN : IsUnit (l : A)) (hPic : PicDivU A K p l)
    (Δ : Subgroup (Pi1 A K)) (hΔ : IsClosed (Δ : Set (Pi1 A K))) (hΔg : Δ ≤ pi1geo A K (Fintype.card Fq))
    (Λ : Type) [CommRing Λ] (n : ℕ) : H2All Λ (Pi1 A K) Δ l n := by
  have hΔg' : Δ ≤ pi1geo A K (p ^ e) := by rw [← hq]; exact hΔg
  exact fun _ _ _ ρ _ hM hρ _ hf hc => h2_closed_eq_zero A Fq he hq hperf l hN hPic Δ hΔ hΔg' ρ n hM hρ hf hc

end H3

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_GOS_B_Hil =====
section

/-!
# S4-GOS-B, part Hil: Hilbert's formula and `e = |I|` on the charts of a Galois extension

For `IsGaloisGroup G K L` (function fields over `Fq`): the ramification function `iQ`, Hilbert's formula for the
different of `Rinf Fq K → Rinf Fq L`, its vanishing on `Rfin` when the finite inertia groups are trivial,
`deg Diff(L/K) = Σ_{Q | ∞} d_Q deg Q`, and `Σ_{Q | R} |I_Q| deg Q = |G| deg R`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Rfin Rinf Oinf)
open RamanujanPetersson.CupDuality

section Ram

end Ram

section Hil

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]

instance finite_rinf_places : Finite (HeightOneSpectrum (Rinf Fq L)) :=
  Set.finite_univ_iff.mp ((ZetaSB.finite_infPlaces (Fq := Fq) (F := L)).subset fun P _ =>
    (Set.Finite.mem_toFinset _).1 (ZetaSB.mem_infPlaces (Fq := Fq) (F := L) P))

end Hil

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_EtPi1Geo_Fm =====
section

/-!
# S4-EtPi1Geo, part (2): the prime matching at `∞`

Given a ring isomorphism `ι : K_U ≃ K_U^{F_q}` (`maxUnram A K ≃+* maxUnram R_fin 𝔽_q(T)`) carrying the chart
algebra at `∞` into `R_∞`-integral elements (`hgen`) and `s ↦ s(1/T)` on `𝔽_q[u]` (`hev`), `fMap` maps the
`K`-pro-chart `proChart A K k[X]` into the `𝔽_q`-pro-chart at `∞`; **`primeInf`** (`locIdeal` of the chart
prime `P_∞`) is a boundary prime of `𝔽_q(T)` and, for `r` compatible with `ι`, **`mem_inertia_primeInf_iff`**:
`r σ ∈ I(primeInf) ↔ σ ∈ I(P_∞)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt
  Polynomial CurveCoh Places

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j (P1.infPt k) (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)
  (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra Fq k]
  (ι : maxUnram A K ≃+* MF Fq)
  (hgen : ∀ a : Polynomial k, IsIntegral (Rinf Fq (RatFunc Fq)) (ι (algebraMap (Polynomial k) (maxUnram A K) a)))
  (hev : ∀ s : Fq[X], ι (algebraMap (Polynomial k) (maxUnram A K) (s.map (algebraMap Fq k))) =
    algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq s))

theorem isBdryPrime_primeInf : IsBdryPrime (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq))
    (primeInf K j hΦ Fq ι hgen hev) := by
  haveI := chartPrime_isPrime K j (P1.infPt k) hΦ
  refine ⟨locIdealP_isPrime _ (fMap_injective K Fq ι hgen) (hS_inf K j hΦ), fun h => ?_⟩
  have hmem : fMap K Fq ι hgen (algebraMap (Polynomial k) _ X) ∈ primeInf K j hΦ Fq ι hgen hev :=
    ⟨1, (SmInf K).one_mem, _, algebraMap_mem_chartPrime K j (P1.infPt k) hΦ X (X_mem_p1Pt_infPt k),
      by rw [map_one, one_mul]⟩
  rw [h, Ideal.mem_bot] at hmem
  have h1 : (((fMap K Fq ι hgen (algebraMap (Polynomial k) _ X) : BInf Fq) : MF Fq) :
      AlgebraicClosure (RatFunc Fq)) = 0 := by
    rw [hmem]
    rfl
  have h2 := hev X
  rw [Polynomial.map_X] at h2
  rw [coe_fMap] at h1
  change ((ι (algebraMap (Polynomial k) (maxUnram A K) X) : MF Fq) : AlgebraicClosure (RatFunc Fq)) = 0 at h1
  rw [h2, coe_algebraMap_phiR, evI_apply, eval₂_X] at h1
  exact (_root_.map_ne_zero _).2 (inv_ne_zero RatFunc.X_ne_zero) h1

variable {r : Pi1 A K → Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)} (hr : ∀ (σ : Pi1 A K) (y : maxUnram A K),
  ι (σ y) = r σ (ι y))

set_option synthInstance.maxHeartbeats 400000 in
include hr in
/-- **Inertia at `∞` matches**: `r σ ∈ I(primeInf) ↔ σ ∈ I(P_∞)`. -/
theorem mem_inertia_primeInf_iff (σ : Pi1 A K) :
    r σ ∈ inertiaP (primeInf K j hΦ Fq ι hgen hev) ↔
      σ ∈ (chartPrime K j (P1.infPt k) hΦ).inertia (Pi1 A K) := by
  haveI := chartPrime_isPrime K j (P1.infPt k) hΦ
  refine mem_inertia_locIdealP_iff _ (fMap_injective K Fq ι hgen) (hS_inf K j hΦ)
    (fun σ x => (fMap_smul K Fq ι hgen hr σ x)) ?_ σ
  rintro τ _ ⟨P, -, rfl⟩
  rw [← fMap_smul K Fq ι hgen hr]
  congr 1
  apply Subtype.ext
  show τ (algebraMap (Polynomial k) (maxUnram A K) P) = algebraMap (Polynomial k) (maxUnram A K) P
  rw [IsScalarTower.algebraMap_apply (Polynomial k) K (maxUnram A K), AlgEquiv.commutes]

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtOrth_AsVan =====
section

/-!
# S4-EtOrth, part 18 (COUNT, C7 for `N = 1`): `H¹_c(L_ψ(f)) = 0` in the `π₁` model

For the Artin-Schreier cover of `f ∈ R_fin` of degree `N = 1` with `π₁^geo ↠ Gal(M_f/K)`:
**`subsingleton_h1c_as_one`** (every finite `𝔽_l`-representation `τ`: `h¹_c = 0` by `finrank_h1c_as` and the
finiteness `finite_h1c_gos`), the rank-one representation **`asRepL`** `g ↦ ψ(val g)` with
**`lpsi_eq_asRepL`** `lpsi f = asRepL ∘ asPi`, and **`subsingleton_h1c_lpsi_one`**: `H¹_c(lpsi f) = 0` over every
finite ring `Λ` killed by `l^m` (dévissage `dev_subsingleton` from the base case **`subsingleton_h1c_as_int`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain Representation

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

/-- `L_ψ(f) = asRepL ∘ asPi`. -/
theorem lpsi_eq_asRepL {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N) {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ) :
    lpsi Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) ψ f = (asRepL Fq f h ψ).comp (asPi Fq f) :=
  MonoidHom.ext fun σ => LinearMap.ext fun x => by
    rw [lpsi_apply, ← val_asPi Fq f h σ]
    rfl

end AS

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_Lisse2D_TrL =====
section

/-!
# S4-Lisse2D, part 1a: `hcTr` is `Λ`-linear

* **`hcTr_smul`**: `hcTr d (r • x) = r • hcTr d x` for any `d : CptIso c₂ c₁` (naturality of `hcTr` at `r • 𝟙`);
* **`hcTrL`**: `hcTr d` as a `Λ`-linear equivalence.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.Lisse2D

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLin RamanujanPetersson.EtArithA

universe u

variable (Λ : Type u) [CommRing Λ]

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

/-- **`hcTr d` commutes with scalars** (naturality of `hcTr` at `r • 𝟙 F`). -/
theorem hcTr_smul (F : EtSh Λ X₁) (n : ℕ) (r : Λ) (x : c₁.Hc Λ Set.univ F n) :
    hcTr d Λ F n (r • x) = r • hcTr d Λ F n x := by
  have h : hcTr d Λ F n (hcMapU Λ c₁ (r • 𝟙 F) n x) =
      hcMapU Λ c₂ ((pull d.eX.hom Λ).map (r • 𝟙 F)) n (hcTr d Λ F n x) := by
    simp only [hcTr, AddEquiv.trans_apply, Hiso, extIsoRight_apply, hcMapU_apply]
    rw [extPullEquiv_natural, ext_comp_mk₀_comp_mk₀, ext_comp_mk₀_comp_mk₀, cutTrIso_natural]
  rwa [hcMapU_smul, CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id, hcMapU_smul] at h

/-- **`hcTr d`, `Λ`-linearly.** -/
def hcTrL (F : EtSh Λ X₁) (n : ℕ) :
    c₁.Hc Λ Set.univ F n ≃ₗ[Λ] c₂.Hc Λ Set.univ ((pull d.eX.hom Λ).obj F) n :=
  (hcTr d Λ F n).toLinearEquiv (hcTr_smul Λ d F n)

end RamanujanPetersson.Lisse2D

end

end

-- ===== S4.Def_RP_Lisse2D_StkA =====
section

/-!
# S4-Lisse2D, part 1c: `Λ`-linear stalks of `R^q pr_!` on `A^1_S ⟶ S`

* **`rshriekStalkA1L`**: at a `K`-rational geometric point `s` of `S`,
  `(R^q pr_! F)_s ≃ₗ[Λ] H^q_c(A^1_K, fibSec^* F)` (`hcTrL` along `fibA1Iso`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.Lisse2D

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLin

universe u

section A1

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] (s : GeomPt S) [IsIso (s.pt ≫ gS)]

include p l hl m hΛ in
/-- **`(R^q pr_! F)_s ≃ₗ[Λ] H^q_c(A^1_K, fibSec^* F)`** at a `K`-rational geometric point `s`. -/
def rshriekStalkA1L (F : EtSh Λ (pullback (A1.toSpecK K) gS)) (q : ℕ) :
    ToType ((s.stalkF Λ).obj (((A1.cptOver K gS).Rshriek Λ q).obj F)) ≃ₗ[Λ]
      (A1.cpt K).Hc Λ Set.univ ((pull (EtOrth.fibSec K gS s) Λ).obj F) q :=
  (rshriekStalkL Λ (A1.cptOver K gS) s (good_cptOver K Λ p l hl m hΛ gS s) F q).trans
    ((hcIsoL Λ (fibCpt (A1.cptOver K gS) s)
      ((pullCompIso Λ (fibA1Iso K gS s).eX.hom (EtOrth.fibSec K gS s)).symm.app F ≪≫
        (pullCongr Λ (by simp [EtOrth.fibSec])).app F).symm q).trans
      (hcTrL Λ (fibA1Iso K gS s) ((pull (EtOrth.fibSec K gS s) Λ).obj F) q).symm)

end A1

end RamanujanPetersson.Lisse2D

end

end


