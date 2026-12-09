-- Prove2me | Definitions.hex_8f.hex_75.Def_RPLib_FX_Lisse2D_058
-- name    : RPLib_FX_Lisse2D_058
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:22:38.081248+00:00
-- url     : https://prove2.me/theorems/8f75ef84-3ad7-5a48-9233-d1c2febc68ad
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 058
-- statement:
--   File 058 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CP4a_Lift`: S4-CP4a, part f4: inertia lifting (`BdryLift`) holds
--   * `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
--   * `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
--   * `S4.Def_RP_TameInertia_Lift`: Tame inertia, part Lift: inertia at a GIVEN prime of the pro-chart surjects onto finite-level inertia (S4-PD (2), T8 lift)
--   * `S4.Def_RP_TameInertia_Onto`: Tame inertia, part Onto: the tame character reaches every `N`-th root of unity (S4-PD item (2), T8)
--   * `S4.Def_RP_TameInertia_Main`: Tame inertia, part Main: `Hom(I_x, ℤ/N) = ℤ/N(-1)` (S4-PD item (2))
--   * `S4.Def_RP_Cone_LocKumJ`: S4-PD (4), E4L part 2: tame inertia for a subgroup of finite exponent-index in `I(Q)`
--   * `S4.Def_RP_Cone_LocRam`: S4-PD (4), E4L part 3: the ramification converse at a finite level
--   * `S4.Def_RP_Cone_LocNorm`: S4-PD (4), E4L part 4: the normalised tame generator at a finite level
--   * `S4.Def_RP_Cone_ResRad`: S4-PD (4), E4B part 5a: radicands in constant levels, and normalisation along constant extensions
--   * `S4.Def_RP_Cone_ResBdry2`: S4-PD (4), E4B part 3c (end): exact boundary residue degrees at a constant extension of a level
--   * `S4.Def_RP_Cone_ResMax`: S4-PD (4), E4B part 5b: one normalised tame generator for all constant levels
--   * `S4.Def_RP_Cone_ResGlob`: S4-PD (4), E4B part 5c: the global residue theorem
--   * `S4.Def_RP_Cone_ExDef`: S4-PD (4), E4X part 1: the divisibility hypothesis for boundary divisors, and Kummer roots from it
--   * `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
--   * `S4.Def_RP_Cone_TwLoc`: S4-PD (4), arithmetic twist part A: the local twist of tame characters
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_GOS_B_FF`: S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`
--   * `S4.Def_RP_Lefschetz_FrobSpec`: S4-Lefschetz, L4h part 3: Frobenius data at the boundary
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_17.hex_d6.Def_RPLib_FX_Lisse2D_047
import Definitions.hex_8d.hex_c4.Def_RPLib_FX_Lisse2D_048
import Definitions.hex_6f.hex_4f.Def_RPLib_FX_Lisse2D_049
import Definitions.hex_a1.hex_72.Def_RPLib_FX_Lisse2D_050
import Definitions.hex_98.hex_5c.Def_RPLib_FX_Lisse2D_052
import Definitions.hex_00.hex_5e.Def_RPLib_FX_Lisse2D_053
import Definitions.hex_95.hex_39.Def_RPLib_FX_Lisse2D_055

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 058

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CP4a_Lift`: S4-CP4a, part f4: inertia lifting (`BdryLift`) holds
* `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
* `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
* `S4.Def_RP_TameInertia_Lift`: Tame inertia, part Lift: inertia at a GIVEN prime of the pro-chart surjects onto finite-level inertia (S4-PD (2), T8 lift)
* `S4.Def_RP_TameInertia_Onto`: Tame inertia, part Onto: the tame character reaches every `N`-th root of unity (S4-PD item (2), T8)
* `S4.Def_RP_TameInertia_Main`: Tame inertia, part Main: `Hom(I_x, ℤ/N) = ℤ/N(-1)` (S4-PD item (2))
* `S4.Def_RP_Cone_LocKumJ`: S4-PD (4), E4L part 2: tame inertia for a subgroup of finite exponent-index in `I(Q)`
* `S4.Def_RP_Cone_LocRam`: S4-PD (4), E4L part 3: the ramification converse at a finite level
* `S4.Def_RP_Cone_LocNorm`: S4-PD (4), E4L part 4: the normalised tame generator at a finite level
* `S4.Def_RP_Cone_ResRad`: S4-PD (4), E4B part 5a: radicands in constant levels, and normalisation along constant extensions
* `S4.Def_RP_Cone_ResBdry2`: S4-PD (4), E4B part 3c (end): exact boundary residue degrees at a constant extension of a level
* `S4.Def_RP_Cone_ResMax`: S4-PD (4), E4B part 5b: one normalised tame generator for all constant levels
* `S4.Def_RP_Cone_ResGlob`: S4-PD (4), E4B part 5c: the global residue theorem
* `S4.Def_RP_Cone_ExDef`: S4-PD (4), E4X part 1: the divisibility hypothesis for boundary divisors, and Kummer roots from it
* `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
* `S4.Def_RP_Cone_TwLoc`: S4-PD (4), arithmetic twist part A: the local twist of tame characters
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_GOS_B_FF`: S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`
* `S4.Def_RP_Lefschetz_FrobSpec`: S4-Lefschetz, L4h part 3: Frobenius data at the boundary
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CP4a_Lift =====
section

/-!
# S4-CP4a, part f4: inertia lifting (`BdryLift`) holds

* `exists_mul_mem_inertia` (abstract, profinite): if `H` acts on `B` with invariants `A'` and `g₁` acts trivially on
  `A' / (P ∩ A')`, then some `g₁ h` (`h ∈ H`) lies in the inertia group of `P`.
* `exists_prime_comap_eq`: lying over along an injective integral algebra map.
* `bdryLift`: `BdryLift A K R0` for every chart ring `R0`: inertia groups of finite levels `L ≤ K_U` at nonzero primes
  are restrictions of inertia groups of boundary primes of the pro-chart.
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

noncomputable section

section AbsLift

end AbsLift

section AbsLiftFix

end AbsLiftFix

section Concrete

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

/-- **`BdryLift` holds** at every chart ring `R0` (inertia lifting through the profinite Galois group). -/
theorem bdryLift : BdryLift A K R0 := by
  intro L hLU hfin hgal Q hQ hQ0 τ hτ
  have := hfin
  obtain ⟨P, hP, hPQ⟩ := exists_prime_comap_eq (inclU R0 hLU) (inclU_injective hLU) Q
  have hPB : IsBdryPrime A K R0 P := by
    refine ⟨hP, fun h => hQ0 ?_⟩
    rw [← hPQ, h]
    exact Ideal.comap_bot_of_injective _ (inclU_injective hLU)
  obtain ⟨g1, hg1L⟩ := exists_lift_level hLU τ
  have := hP
  obtain ⟨h, hhH, hh⟩ := exists_fix_mul_mem_inertia hLU P g1 fun b hb => by
    obtain ⟨y, rfl⟩ := exists_inclU_eq hLU b hb
    exact inclU_sub_mem hLU hτ hPQ hg1L y
  refine ⟨P, hPB, g1 * h, AddSubgroup.mem_inertia.2 hh, fun y => ?_⟩
  have hfix : h (IntermediateField.inclusion hLU y) = IntermediateField.inclusion hLU y :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hhH _ ((IntermediateField.mem_restrict hLU _).2 y.2)
  show _ = ((g1 (h (IntermediateField.inclusion hLU y)) : maxUnram A K) : AlgebraicClosure K)
  rw [hfix, hg1L]
  rfl

end Concrete

end

end RamanujanPetersson.CP4a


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

instance (i : C.H × {v : X // IsClosed ({v} : Set X)}) : IsOpenImmersion (C.invj i) := by
  unfold invj; infer_instance

lemma ginv_cov (g : G C.H) (hg : IsClosed {g}) :
    ∃ i : C.H × {v : X // IsClosed ({v} : Set X)}, ∃ p : C.invP i, C.invj i p = g := by
  obtain ⟨σ, x, hx⟩ := exists_chart C.H g
  have hxc : IsClosed {x} := isClosed_of_ι C.H σ x (by rw [hx]; exact hg)
  obtain ⟨z, hzΩ, hzc, hz2⟩ := C.fib_right x hxc
  have hq : IsClosed {C.m ⟨z, hzΩ⟩} := C.isClosed_m ⟨z, hzΩ⟩ hzc
  have hΨc : IsClosed {C.Ψ ⟨z, hzΩ⟩} :=
    isClosed_singleton_apply (C.Ω.ι ≫ pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) ≫ X ↘ Spec (.of k))
      (pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) ≫ X ↘ Spec (.of k)) C.Ψ
      (by rw [C.Ψ_fst_assoc, C.m_over]) ⟨z, hzΩ⟩ (C.isClosed_Ω ⟨z, hzΩ⟩ hzc)
  have f1 : pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) (C.Ψ ⟨z, hzΩ⟩) = C.m ⟨z, hzΩ⟩ :=
    congrArg (fun φ => φ ⟨z, hzΩ⟩) C.Ψ_fst
  have f2 : pullback.snd (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) (C.Ψ ⟨z, hzΩ⟩) =
      pullback.snd (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) z :=
    congrArg (fun φ => φ ⟨z, hzΩ⟩) C.Ψ_snd
  have hsec : secL (sX := X ↘ Spec (.of k)) (C.m ⟨z, hzΩ⟩) hq x = C.Ψ ⟨z, hzΩ⟩ :=
    closedPoint_pullback_ext (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) _ _ (secL_isClosed _ hq x hxc) hΨc
      ((secL_apply_fst _ hq x).trans f1.symm) ((secL_apply_snd _ hq x).trans (hz2.symm.trans f2.symm))
  have hmem : x ∈ C.Uv (C.m ⟨z, hzΩ⟩) hq :=
    (Scheme.Hom.mem_preimage _).2 (Scheme.Hom.mem_opensRange.2 ⟨⟨z, hzΩ⟩, hsec.symm⟩)
  exact ⟨(σ, ⟨_, hq⟩), ⟨x, hmem⟩, hx⟩

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_PerfectCx_CoinvG =====
section

/-!
# S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`

* `AΓ π Γ := Λ[Gf]_Γ`, the coinvariants of `Γ` acting on `Λ[Gf]` by left multiplication through `π`.
* `rRepΓ π Γ`: `Gf` acting on `AΓ` by right multiplication by `h⁻¹` (it descends: left and right multiplication commute).
* `coinvG π Γ τ : (AΓ ⊗ M)_{Gf} ≃ M_Γ`, `⟦⟦a⟧ ⊗ m⟧ ↦ ⟦a · m⟧`, inverse `⟦m⟧ ↦ ⟦⟦1⟧ ⊗ m⟧`
  (`M_Γ = Coinvariants ((τ.comp π).comp Γ.subtype)`, which is `CurveCoh.H2c (τ.comp π) Γ` by definition).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra Representation TensorProduct

noncomputable section

section CoinvG

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G)

variable {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

/-- Forward map `(A_Γ ⊗ M)_{Gf} → M_Γ`. -/
def gFwd : Coinvariants ((rRepΓ π Γ).tprod τ) →ₗ[Λ] Coinvariants ((τ.comp π).comp Γ.subtype) :=
  Coinvariants.lift _ (gF π Γ τ) (gF_inv π Γ τ)

theorem gFwd_mk (a : MonoidAlgebra Λ Gf) (m : M) :
    gFwd π Γ τ (Coinvariants.mk _ (Coinvariants.mk _ a ⊗ₜ m)) = Coinvariants.mk _ (τ.asAlgebraHom a m) := rfl

/-- **`(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`** (`= H²_c` of `CurveCoh`). -/
def coinvG : Coinvariants ((rRepΓ π Γ).tprod τ) ≃ₗ[Λ] Coinvariants ((τ.comp π).comp Γ.subtype) :=
  LinearEquiv.ofLinearMap (gFwd π Γ τ) (gBwd π Γ τ)
    (Coinvariants.hom_ext (LinearMap.ext fun m => by
      show Coinvariants.mk _ (τ.asAlgebraHom 1 m) = Coinvariants.mk _ m
      rw [map_one, Module.End.one_apply]))
    (Coinvariants.hom_ext (TensorProduct.ext' fun x m => by
      induction x using Coinvariants.induction_on with
      | h a =>
        show Coinvariants.mk _ (Coinvariants.mk _ 1 ⊗ₜ τ.asAlgebraHom a m) =
          Coinvariants.mk ((rRepΓ π Γ).tprod τ) (Coinvariants.mk _ a ⊗ₜ m)
        rw [← gmk_mul_tmul, one_mul]))

theorem coinvG_mk (a : MonoidAlgebra Λ Gf) (m : M) :
    coinvG π Γ τ (Coinvariants.mk _ (Coinvariants.mk _ a ⊗ₜ m)) = Coinvariants.mk _ (τ.asAlgebraHom a m) := rfl

theorem coinvG_symm_mk (m : M) :
    (coinvG π Γ τ).symm (Coinvariants.mk _ m) = Coinvariants.mk _ (Coinvariants.mk _ 1 ⊗ₜ m) := rfl

end CoinvG

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Lift =====
section

/-!
# Tame inertia, part Lift: inertia at a GIVEN prime of the pro-chart surjects onto finite-level inertia (S4-PD (2), T8 lift)

* `exists_inertia_lift`: for a finite Galois level `L ≤ K_U` and a prime `Q` of the pro-chart, every `τ` in the inertia
  group of `Q ∩ B_L` is the restriction of some `g` in the inertia group of `Q` (the argument of `CP4a.bdryLift`,
  kept at the given prime `Q`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh Kummer

noncomputable section

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- Inertia lifting at a given prime `Q` of the pro-chart. -/
theorem exists_inertia_lift {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    [FiniteDimensional K L] [IsGalois K L] {Q : Ideal (proChart A K R0)} [Q.IsPrime] {τ : L ≃ₐ[K] L}
    (hτ : τ ∈ (Q.comap (inclU R0 hLU)).inertia (L ≃ₐ[K] L)) :
    ∃ g ∈ Q.inertia (Pi1 A K), ∀ y : L,
      g (IntermediateField.inclusion hLU y) = IntermediateField.inclusion hLU (τ y) := by
  obtain ⟨g1, hg1L⟩ := CP4a.exists_lift_level hLU τ
  obtain ⟨h, hhH, hh⟩ := CP4a.exists_fix_mul_mem_inertia hLU Q g1 fun b hb => by
    obtain ⟨y, rfl⟩ := CP4a.exists_inclU_eq hLU b hb
    exact CP4a.inclU_sub_mem hLU hτ rfl hg1L y
  refine ⟨g1 * h, AddSubgroup.mem_inertia.2 hh, fun y => ?_⟩
  have hfix : h (IntermediateField.inclusion hLU y) = IntermediateField.inclusion hLU y :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hhH _ ((IntermediateField.mem_restrict hLU _).2 y.2)
  rw [AlgEquiv.mul_apply, hfix, hg1L]

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Onto =====
section

/-!
# Tame inertia, part Onto: the tame character reaches every `N`-th root of unity (S4-PD item (2), T8)

At a boundary prime `Q` of the pro-chart (a pole `a ∈ A` at `x = Q ∩ R0`), take the pole element `f` of order
`N n + 1` (`exists_pole_mod`), the Abhyankar polynomial `abhy p N f` (roots in `K_U`), a finite Galois level `L ≤ K_U`
containing its roots and `ζ`, the small root `w` of `X^(p+1) - f X + 1` and `z^N = w`. The count
`exists_inertia_smul_eq` at `P = Q ∩ B_L` and the inertia lift `exists_inertia_lift` give
`exists_inertia_zeta_mul`: some `Z ∈ K_U` with `Z^N` fixed by every element of `Pi1` stabilising `Q` (in particular
by `I(Q)`, `stab_of_mem_inertia`) and `g ∈ I(Q)` with `g Z = ζ Z`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain WithZero

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh Kummer Swan

noncomputable section

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **T8.** At a boundary prime with a pole, some `Z ∈ K_U` has `Z^N` fixed by the stabiliser of `Q` (so by the
inertia group `I(Q)`) and an inertia element `g` with `g Z = ζ Z`, for any `N`-th root of unity `ζ ∈ K_U` (`N` a unit). -/
theorem exists_inertia_zeta_mul {Q : Ideal (proChart A K R0)} (hQ : IsBdryPrime A K R0 Q)
    [Ring.HasFiniteQuotients R0] {p : ℕ} [Fact p.Prime] [CharP K p] {N : ℕ} (hN0 : 0 < N)
    (hN : IsUnit (N : A)) {ζ : maxUnram A K} (hζ : ζ ^ N = 1)
    (x : HeightOneSpectrum R0) (hx : x.asIdeal = Q.comap (algebraMap R0 (proChart A K R0)))
    {a : A} (ha : 1 < x.valuation K (algebraMap A K a)) :
    ∃ Z : maxUnram A K, Z ≠ 0 ∧ (∀ σ : Pi1 A K, (∀ b : proChart A K R0, σ • b ∈ Q ↔ b ∈ Q) → σ (Z ^ N) = Z ^ N) ∧
      ∃ g ∈ Q.inertia (Pi1 A K), g Z = ζ * Z := by
  classical
  haveI := hQ.1
  have : Nontrivial A := (algebraMap A K).domain_nontrivial
  have hp : 0 < p := (Fact.out : p.Prime).pos
  -- the pole element `f` of order `N n + 1`
  obtain ⟨f, n, -, hfv⟩ := exists_pole_mod x (N - 1) ha
  have hNN : N - 1 + 1 = N := Nat.sub_add_cancel hN0
  rw [hNN] at hfv
  have hcN : Nat.Coprime (N * n + 1) N := by
    have h := coprime_pole_order (N - 1) n
    rwa [hNN] at h
  -- the level `L`
  obtain ⟨s, hsdef⟩ : ∃ s : Finset (AlgebraicClosure K), s = insert (ζ : AlgebraicClosure K)
      (((abhy p N f).map (algebraMap A K)).aroots (AlgebraicClosure K)).toFinset := ⟨_, rfl⟩
  have hroot : ∀ y : AlgebraicClosure K, aeval y (abhy p N f) = 0 → y ∈ s := by
    intro y hy
    rw [hsdef, Finset.mem_insert, Multiset.mem_toFinset]
    refine Or.inr (mem_aroots.2 ⟨((abhy_monic hp hN0 f).map (algebraMap A K)).ne_zero, ?_⟩)
    rw [aeval_map_algebraMap]
    exact hy
  obtain ⟨L, hL, hsL⟩ := exists_unramSet_of_finite A K s (by
    intro y hy
    rw [hsdef, Finset.mem_insert, Multiset.mem_toFinset] at hy
    rcases hy with rfl | hy
    · exact ζ.2
    · have h := (mem_aroots.1 hy).2
      rw [aeval_map_algebraMap] at h
      exact mem_maxUnram_abhy hp hN f h)
  have hsL' : ∀ y ∈ s, y ∈ L := fun y hy => hsL (IntermediateField.subset_adjoin K _ (Finset.mem_coe.2 hy))
  haveI : FiniteDimensional K L := hL.1
  haveI : IsGalois K L := hL.2.1
  have hLU : L ≤ maxUnram A K := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hL
  haveI : IsFractionRing (integralClosure R0 L) L := integralClosure.isFractionRing_of_finite_extension (A := R0) K L
  haveI : IsDedekindDomain (integralClosure R0 L) := integralClosure.isDedekindDomain (A := R0) (K := K) (L := L)
  haveI : Module.Finite R0 (integralClosure R0 L) := IsIntegralClosure.finite R0 K L (integralClosure R0 L)
  haveI : IsGaloisGroup (L ≃ₐ[K] L) R0 (integralClosure R0 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) R0 (integralClosure R0 L) K L
  haveI : Module.IsTorsionFree R0 (integralClosure R0 L) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_integralClosure_injective R0 L)
  haveI : Ring.HasFiniteQuotients (integralClosure R0 L) := Ring.HasFiniteQuotients.of_module_finite R0 _
  -- the prime `P` of `B_L` under `Q`
  obtain ⟨P0, hP0def⟩ : ∃ P0 : Ideal (integralClosure R0 L), P0 = Q.comap (inclU R0 hLU) := ⟨_, rfl⟩
  have hPp : P0.IsPrime := by rw [hP0def]; exact Ideal.IsPrime.comap _
  have hP0 : P0 ≠ ⊥ := by
    haveI : Nontrivial R0 := (algebraMap R0 K).domain_nontrivial
    obtain ⟨y, hyQ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ.2
    have h1 : Q.comap (algebraMap R0 (proChart A K R0)) ≠ ⊥ :=
      Ideal.comap_ne_bot_of_integral_mem hy0 hyQ (Algebra.IsIntegral.isIntegral y)
    obtain ⟨r, hrQ, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    refine (Submodule.ne_bot_iff _).2 ⟨algebraMap R0 (integralClosure R0 L) r, ?_, ?_⟩
    · rw [hP0def, Ideal.mem_comap, AlgHom.commutes]
      exact hrQ
    · intro h
      exact hr0 (algebraMap_integralClosure_injective R0 L (h.trans (map_zero _).symm))
  let P : HeightOneSpectrum (integralClosure R0 L) := ⟨P0, hPp, hP0⟩
  haveI : Finite (integralClosure R0 L ⧸ P.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient hP0
  have hP : P.asIdeal = Q.comap (inclU R0 hLU) := hP0def
  have hxP : P.under R0 = x := by
    refine HeightOneSpectrum.ext ?_
    ext r
    show algebraMap R0 (integralClosure R0 L) r ∈ P0 ↔ r ∈ x.asIdeal
    rw [hP0def, Ideal.mem_comap, AlgHom.commutes, hx, Ideal.mem_comap]
  -- valuations of `f`
  have hf0 : algebraMap A K f ≠ 0 := by
    intro h
    rw [h, map_zero] at hfv
    exact exp_ne_zero hfv.symm
  have hav : adicAdd (P.under R0) (algebraMap A K f) = ((-((N * n + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [hxP, adicAdd_apply, negLogV_of_ne x hf0, hfv, log_exp]
  have hF : 1 < P.valuation L (algebraMap K L (algebraMap A K f)) :=
    one_lt_valuation_level hLU x hx P hP (by
      rw [hfv, ← exp_zero, exp_lt_exp]
      exact_mod_cast Nat.succ_pos _)
  -- the trinomial splits in `L`
  have hudL : udField A K (abhy p N f) ≤ L := by
    show IntermediateField.adjoin K _ ≤ L
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    refine hsL' y (hroot y ?_)
    have h := (mem_rootSet.1 hy).2
    rwa [aeval_map_algebraMap] at h
  have hs1 : (((abhy p 1 f).map (algebraMap A K)).map (algebraMap K L)).Splits := by
    refine IntermediateField.splits_of_splits (IsAlgClosed.splits _) fun y hy => ?_
    exact hudL (udField_abhy_one_le hp hN0 f (IntermediateField.subset_adjoin K _ hy))
  have hs : (trin p (algebraMap K L (algebraMap A K f))).Splits := by
    rw [← map_abhy_one]
    exact hs1
  -- the small root `w` and `z^N = w`
  obtain ⟨w, ⟨hw, hwv⟩, -⟩ := trin_existsUnique_small (P.valuation L) hp hF hs
  have hw' := (trin_isRoot_iff p _ w).1 hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w : AlgebraicClosure K) hN0
  have hzr : aeval z (abhy p N f) = 0 := by
    have h := congrArg L.val hw'
    rw [map_add, map_sub, map_mul, map_pow, map_one, map_zero, AlgHom.commutes] at h
    rw [aeval_abhy, hz, IsScalarTower.algebraMap_apply A K (AlgebraicClosure K)]
    exact h
  let zL : L := ⟨z, hsL' z (hroot z hzr)⟩
  have hzN : zL ^ N = w := L.val.injective (by rw [map_pow]; exact hz)
  let ζL : L := ⟨(ζ : AlgebraicClosure K), hsL' _ (by rw [hsdef]; exact Finset.mem_insert_self _ _)⟩
  have hζN : ζL ^ N = 1 := L.val.injective (by
    have h := congrArg (maxUnram A K).val hζ
    rw [map_pow, map_one] at h
    rw [map_pow, map_one]
    exact h)
  -- the count at level `L` and the lift
  obtain ⟨τ, hτI, hτz⟩ := exists_inertia_smul_eq (R := R0) (G := L ≃ₐ[K] L) (fun _ _ => rfl) P hp hN0 hcN hav
    hF hs (fun σ => σ.commutes _) hw hwv hzN hζN
  have hτ' : τ ∈ (Q.comap (inclU R0 hLU)).inertia (L ≃ₐ[K] L) := by
    rw [← hP]
    exact hτI
  obtain ⟨g, hgI, hg⟩ := exists_inertia_lift hLU hτ'
  have hzL0 : zL ≠ 0 := fun h => hw0 (by rw [← hzN, h, zero_pow hN0.ne'])
  refine ⟨IntermediateField.inclusion hLU zL, (map_ne_zero_iff _ (IntermediateField.inclusion hLU).injective).2 hzL0,
    fun σ hσ => ?_, g, hgI, ?_⟩
  · rw [← map_pow (IntermediateField.inclusion hLU) zL N, hzN]
    exact fix_of_stab_small hLU P hP hp hF hs hw hwv hσ
  · have hτz' : τ zL = ζL * zL := hτz
    rw [hg, hτz', map_mul]
    rfl

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Main =====
section

/-!
# Tame inertia, part Main: `Hom(I_x, ℤ/N) = ℤ/N(-1)` (S4-PD item (2))

At a boundary prime `Q` of the pro-chart (a pole at `x = Q ∩ R0`), with `N` a unit and `ζ` a primitive `N`-th root of
unity fixed by inertia: the Kummer character `θ = kchar ζ Z` of the radical `Z` of `exists_inertia_zeta_mul` is a
locally constant homomorphism `I(Q) → ℤ/N` taking the value `1`, every locally constant homomorphism
`χ : I(Q) → ℤ/N` is `k θ` for a unique `k`, and `θ` is twisted by the cyclotomic character: for `φ ∈ Pi1` stabilising
`Q` with `φ ζ = ζ ^ w`, `θ σ = w θ (φ⁻¹ σ φ)` (`exists_tame_char`). So `Hom(I(Q), ℤ/N) ≅ ℤ/N(-1)` as a module over the
decomposition group.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh Kummer

noncomputable section

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

/-- **Tame inertia (item (2)).** The tame character `θ : I(Q) → ℤ/N` is a locally constant homomorphism with
`θ σ₀ = 1` for some `σ₀`, every locally constant homomorphism `I(Q) → ℤ/N` is a unique multiple of `θ`, and for
`φ` stabilising `Q` with `φ ζ = ζ ^ w` one has `θ σ = w * θ (φ⁻¹ σ φ)` (the twist by `ℤ/N(-1)`). -/
theorem exists_tame_char {Q : Ideal (proChart A K R0)} (hQ : IsBdryPrime A K R0 Q)
    [Ring.HasFiniteQuotients R0] {p : ℕ} [Fact p.Prime] [CharP K p] {N : ℕ} [NeZero N]
    (hNA : IsUnit (N : A)) (hNR : IsUnit (N : R0)) {ζ : maxUnram A K} (hζ : IsPrimitiveRoot ζ N)
    (hζI : ∀ σ ∈ Q.inertia (Pi1 A K), σ ζ = ζ)
    (x : IsDedekindDomain.HeightOneSpectrum R0) (hx : x.asIdeal = Q.comap (algebraMap R0 (proChart A K R0)))
    {a : A} (ha : 1 < x.valuation K (algebraMap A K a)) :
    ∃ θ : Q.inertia (Pi1 A K) → ZMod N, IsLocallyConstant θ ∧ (∀ σ τ, θ (σ * τ) = θ σ + θ τ) ∧
      (∃ σ₀, θ σ₀ = 1) ∧ (∀ χ : Q.inertia (Pi1 A K) → ZMod N, IsLocallyConstant χ →
        (∀ σ τ, χ (σ * τ) = χ σ + χ τ) → ∃! k : ZMod N, ∀ σ, χ σ = k * θ σ) ∧
      ∀ φ : Pi1 A K, ∀ hφ : (∀ b : proChart A K R0, φ • b ∈ Q ↔ b ∈ Q), ∀ w : ZMod N, φ ζ = epow ζ w →
        ∀ σ (hσ : σ ∈ Q.inertia (Pi1 A K)), θ ⟨σ, hσ⟩ = w * θ ⟨φ⁻¹ * σ * φ, inertia_conj hφ hσ⟩ := by
  haveI := hQ.1
  obtain ⟨Z, hZ0, hZD, g, hgI, hgZ⟩ :=
    exists_inertia_zeta_mul (p := p) hQ (NeZero.pos N) hNA hζ.pow_eq_one x hx ha
  have hZI : ∀ σ ∈ Q.inertia (Pi1 A K), σ (Z ^ N) = Z ^ N := fun σ hσ => hZD σ (stab_of_mem_inertia hσ)
  let α : (maxUnram A K)ˣ := Units.mk0 Z hZ0
  have hα : α ∈ rad (Q.inertia (Pi1 A K)) N := fun σ hσ => hZI σ hσ
  have h1 : kchar hζ (Γ := Q.inertia (Pi1 A K)) α ⟨g, hgI⟩ = 1 := by
    rw [kchar_eq_iff hζ hα, epow_one_eq hζ]
    exact hgZ
  refine ⟨kchar hζ (Γ := Q.inertia (Pi1 A K)) α, isLocallyConstant_kchar hζ α, kchar_mul hζ hζI hα,
    ⟨⟨g, hgI⟩, h1⟩, fun χ hχc hχ => ?_, fun φ hφ w hw σ hσ => ?_⟩
  · obtain ⟨k, hk⟩ := exists_eq_mul_of_surj (fun χ' hc' h' => exists_ne_eq_of_family hQ hNR hζ hζI χ' hc' h')
      (isLocallyConstant_kchar hζ α) (kchar_mul hζ hζI hα) h1 hχc hχ
    refine ⟨k, hk, fun k' hk' => ?_⟩
    have h2 := (hk' ⟨g, hgI⟩).symm.trans (hk ⟨g, hgI⟩)
    rwa [h1, mul_one, mul_one] at h2
  · -- the twist: `kchar (φ α) = kchar α` since `φ Z / Z` is an `N`-th root of unity, then `kchar_conj`
    have hφΓ : ∀ τ ∈ Q.inertia (Pi1 A K), φ⁻¹ * τ * φ ∈ Q.inertia (Pi1 A K) := fun τ hτ => inertia_conj hφ hτ
    have hφα : Units.map (φ : maxUnram A K →* maxUnram A K) α ∈ rad (Q.inertia (Pi1 A K)) N := by
      intro τ hτ
      show τ ((φ Z) ^ N) = (φ Z) ^ N
      rw [← map_pow, hZD φ hφ]
      exact hZI τ hτ
    have hφZ0 : φ Z ≠ 0 := (map_ne_zero_iff _ φ.injective).2 hZ0
    have hβ1 : (φ Z / Z) ^ N = 1 := by
      rw [div_pow, ← map_pow, hZD φ hφ, div_self (pow_ne_zero _ hZ0)]
    let β : (maxUnram A K)ˣ := Units.mk0 (φ Z / Z) (div_ne_zero hφZ0 hZ0)
    have hβfix : β ∈ fixUnits (Q.inertia (Pi1 A K)) := by
      intro τ hτ
      show τ (φ Z / Z) = φ Z / Z
      rw [← epow_dlog hζ hβ1]
      exact map_epow (hζI τ hτ) _
    have hβα : Units.map (φ : maxUnram A K →* maxUnram A K) α = β * α := by
      apply Units.ext
      show φ Z = φ Z / Z * Z
      rw [div_mul_cancel₀ _ hZ0]
    have key := kchar_conj hζ φ hφΓ hw hα hφα ⟨σ, hσ⟩
    rw [hβα, kchar_mul_left hζ (fixUnits_le_rad _ N hβfix) hα, kchar_of_fix hζ hβfix, zero_add] at key
    exact key

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_LocKumJ =====
section

/-!
# S4-PD (4), E4L part 2: tame inertia for a subgroup of finite exponent-index in `I(Q)`

* `exists_div_char`: an additive character `r : G → ℤ/(N d)` whose image contains `p^k d` (`p` prime to `N d`) yields,
  by dividing by the generator `e ∣ d` of its image, an additive character `f ∘ r : G → ℤ/N` taking the value `1`.
* `tame_inertia_le`: for `J ≤ I(Q)` with `σ ^ (p^k d) ∈ J` for all `σ ∈ I(Q)` (e.g. `J = I(Q) ⊓ ker π` for a finite
  quotient `π` of order `p^k d`), there are a locally constant character `θ_J : J → ℤ/N` and `τ₀ ∈ J` with
  `θ_J τ₀ = 1`, `θ_J` invariant under conjugation by `I(Q)`, and every locally constant character `J → ℤ/N` a multiple
  of `θ_J` (so `Hom_cont(J, ℤ/N) ≅ ℤ/N` by evaluation at `τ₀`). Uses `tame_inertia` at level `N d` and the pigeonhole
  bound `exists_ne_eq_of_family_le`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh IsDedekindDomain Kummer

noncomputable section

section Div

end Div

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **Tame inertia for `J ≤ I(Q)`** with `σ ^ (p^k d) ∈ J` for `σ ∈ I(Q)`: `Hom_cont(J, ℤ/N)` is cyclic of order `N`,
generated by an `I(Q)`-conjugation invariant `θ_J` with `θ_J τ₀ = 1`. -/
theorem tame_inertia_le {Q : Ideal (proChart A K R0)} (hQ : IsBdryPrime A K R0 Q)
    [Ring.HasFiniteQuotients R0] {p : ℕ} [Fact p.Prime] [CharP K p] {N d : ℕ} [NeZero N] [NeZero d]
    (hNA : IsUnit ((N * d : ℕ) : A)) (hNR : IsUnit ((N * d : ℕ) : R0)) {ζ : maxUnram A K}
    (hζ : IsPrimitiveRoot ζ (N * d)) (hζI : ∀ σ ∈ Q.inertia (Pi1 A K), σ ζ = ζ)
    (x : HeightOneSpectrum R0) (hx : x.asIdeal = Q.comap (algebraMap R0 (proChart A K R0)))
    {a : A} (ha : 1 < x.valuation K (algebraMap A K a))
    {J : Subgroup (Pi1 A K)} (hJ : J ≤ Q.inertia (Pi1 A K)) (k : ℕ)
    (hd : ∀ σ ∈ Q.inertia (Pi1 A K), σ ^ (p ^ k * d) ∈ J) :
    ∃ θ : J → ZMod N, ∃ τ₀ : J, IsLocallyConstant θ ∧ (∀ σ τ, θ (σ * τ) = θ σ + θ τ) ∧ θ τ₀ = 1 ∧
      (∀ g ∈ Q.inertia (Pi1 A K), ∀ σ (hσ : σ ∈ J) (hσ' : g⁻¹ * σ * g ∈ J),
        θ ⟨g⁻¹ * σ * g, hσ'⟩ = θ ⟨σ, hσ⟩) ∧
      ∀ χ : J → ZMod N, IsLocallyConstant χ → (∀ σ τ, χ (σ * τ) = χ σ + χ τ) →
        ∃ c : ZMod N, ∀ σ, χ σ = c * θ σ := by
  have : NeZero (N * d) := ⟨Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne d)⟩
  obtain ⟨θ', hθc, hθm, ⟨σ₀, hθ1⟩, -, -⟩ := exists_tame_char (p := p) hQ hNA hNR hζ hζI x hx ha
  let ι : J → Q.inertia (Pi1 A K) := fun σ => ⟨σ, hJ σ.2⟩
  have hιc : Continuous ι := continuous_subtype_val.subtype_mk _
  let r : J → ZMod (N * d) := fun σ => θ' (ι σ)
  have hr : ∀ σ τ, r (σ * τ) = r σ + r τ := fun σ τ => hθm (ι σ) (ι τ)
  have h1 : θ' 1 = 0 := by
    have h := hθm 1 1
    rw [mul_one] at h
    linear_combination -h
  have hpow : ∀ n : ℕ, θ' (σ₀ ^ n) = (n : ZMod (N * d)) := by
    intro n
    induction n with
    | zero => rw [pow_zero, h1, Nat.cast_zero]
    | succ n ih => rw [pow_succ, hθm, ih, hθ1, Nat.cast_succ]
  let g : J := ⟨(σ₀ : Pi1 A K) ^ (p ^ k * d), hd _ σ₀.2⟩
  have hg : r g = ((p ^ k * d : ℕ) : ZMod (N * d)) := by
    rw [← hpow]
    show θ' (ι g) = _
    congr 1
  have hp : Nat.Coprime p (N * d) := coprime_of_isUnit (K := K) hNA
  obtain ⟨f, hf, τ₀, hτ₀⟩ := exists_div_char (Fact.out : p.Prime).pos hp r hr hg
  let θ : J → ZMod N := fun σ => f (r σ)
  have hθm' : ∀ σ τ, θ (σ * τ) = θ σ + θ τ := hf
  have hθc' : IsLocallyConstant θ := (hθc.comp_continuous hιc).comp f
  have hconj : ∀ g ∈ Q.inertia (Pi1 A K), ∀ σ (hσ : σ ∈ J) (hσ' : g⁻¹ * σ * g ∈ J),
      θ ⟨g⁻¹ * σ * g, hσ'⟩ = θ ⟨σ, hσ⟩ := by
    intro g hg σ hσ hσ'
    show f (θ' (ι ⟨g⁻¹ * σ * g, hσ'⟩)) = f (θ' (ι ⟨σ, hσ⟩))
    congr 1
    have e : ι ⟨g⁻¹ * σ * g, hσ'⟩ = (⟨g, hg⟩ : Q.inertia (Pi1 A K))⁻¹ * ι ⟨σ, hσ⟩ * ⟨g, hg⟩ := rfl
    have hinv : θ' (⟨g, hg⟩ : Q.inertia (Pi1 A K))⁻¹ = -θ' ⟨g, hg⟩ := by
      have h := hθm (⟨g, hg⟩ : Q.inertia (Pi1 A K))⁻¹ ⟨g, hg⟩
      rw [inv_mul_cancel, h1] at h
      linear_combination -h
    rw [e, hθm, hθm, hinv]
    ring
  have hN : IsUnit (N : R0) := by
    rw [Nat.cast_mul] at hNR
    exact isUnit_of_mul_isUnit_left hNR
  have hζN : IsPrimitiveRoot (ζ ^ d) N := IsPrimitiveRoot.pow (NeZero.pos _) hζ (mul_comm N d)
  have hζJ : ∀ σ ∈ J, σ (ζ ^ d) = ζ ^ d := fun σ hσ => by rw [map_pow, hζI σ (hJ hσ)]
  exact ⟨θ, τ₀, hθc', hθm', hτ₀, hconj, fun χ hχc hχ => exists_eq_mul_of_surj
    (fun χ' hc' h' => exists_ne_eq_of_family_le hQ hN hζN hJ hζJ χ' hc' h') hθc' hθm' hτ₀ hχc hχ⟩

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_LocRam =====
section

/-!
# S4-PD (4), E4L part 3: the ramification converse at a finite level

* `log_val_eq_card_mul`: for a finite Galois level `L` over `K` and a subextension `F ≤ L`, the valuation of `x ∈ F` at
  a prime `w` of `B_L = integralClosure R0 L` is `#(I_w ∩ Gal(L/F))` times its valuation at `w ∩ B_F` (Hilbert
  ramification theory, `Ideal.card_inertia_eq_ramificationIdxIn`, for the subgroup `Gal(L/F)` over `B_F`).
* `dvd_val_of_fix_lev` (R): `γ ∈ K_U`, `γ ^ N = a ∈ M` for a finite level `M ≤ K_U`, and every inertia element at `Q`
  fixing `M` fixes `γ`: then `N ∣ v(a)` at `v = Q ∩ B_M` (converse of `fix_of_val_dvd_lev`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh IsDedekindDomain Kummer

noncomputable section

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Ramification converse (R).** If `γ ^ N = a ∈ M` (finite level `M ≤ K_U`) and every element of `I(Q)` fixing `M`
fixes `γ`, then `N ∣ v(a)` at `v = Q ∩ B_M`. -/
theorem dvd_val_of_fix_lev [Ring.HasFiniteQuotients R0] {Q : Ideal (proChart A K R0)} [Q.IsPrime] {N : ℕ}
    {M : IntermediateField K (AlgebraicClosure K)} (hMU : M ≤ maxUnram A K) [FiniteDimensional K M]
    [IsDedekindDomain (integralClosure R0 M)] [IsFractionRing (integralClosure R0 M) M]
    (v : HeightOneSpectrum (integralClosure R0 M)) (hv : v.asIdeal = Q.comap (inclU R0 hMU))
    {γ : maxUnram A K} {a : M} (hγ : γ ^ N = IntermediateField.inclusion hMU a)
    (hfix : ∀ σ ∈ Q.inertia (Pi1 A K), (∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M → σ x = x) →
      σ γ = γ) :
    (N : ℤ) ∣ WithZero.log (v.valuation M a) := by
  classical
  by_cases ha0 : a = 0
  · simp [ha0]
  -- a finite Galois level `L ⊇ M(γ)` inside `K_U`
  obtain ⟨t, ht⟩ : M.FG := by
    have : Module.Finite K M.toSubalgebra.toSubmodule := inferInstanceAs (Module.Finite K M)
    exact IntermediateField.fg_of_fg_toSubalgebra M (Subalgebra.fg_of_fg_toSubmodule Submodule.FG.of_finite)
  obtain ⟨L, hL, hle⟩ := exists_unramSet_of_finite A K (insert (γ : AlgebraicClosure K) t) (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact γ.2
    · exact hMU (by rw [← ht]; exact IntermediateField.subset_adjoin K _ (Finset.mem_coe.2 hx)))
  have : FiniteDimensional K L := hL.1
  have : IsGalois K L := hL.2.1
  have hLU : L ≤ maxUnram A K := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hL
  have hγL : (γ : AlgebraicClosure K) ∈ L :=
    hle (IntermediateField.subset_adjoin K _ (Finset.mem_coe.2 (Finset.mem_insert_self _ _)))
  have hML : M ≤ L := by
    rw [← ht, IntermediateField.adjoin_le_iff]
    intro x hx
    exact hle (IntermediateField.subset_adjoin K _
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hx))))
  have : IsFractionRing (integralClosure R0 L) L :=
    integralClosure.isFractionRing_of_finite_extension (A := R0) K L
  have : IsDedekindDomain (integralClosure R0 L) := integralClosure.isDedekindDomain (A := R0) (K := K) (L := L)
  have hcomp : ∀ y : integralClosure R0 M, inclU R0 hLU (incl R0 K hML y) = inclU R0 hMU y :=
    fun y => Subtype.ext (Subtype.ext rfl)
  obtain ⟨y0, hy0v, hy00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  -- the prime `w = Q ∩ B_L`
  let w : HeightOneSpectrum (integralClosure R0 L) := ⟨Q.comap (inclU R0 hLU), Ideal.IsPrime.comap _, by
    refine (Submodule.ne_bot_iff _).2 ⟨incl R0 K hML y0, ?_, ?_⟩
    · rw [Ideal.mem_comap, hcomp, ← Ideal.mem_comap, ← hv]
      exact hy0v
    · intro h
      exact hy00 (Subtype.ext (Subtype.ext
        (congrArg (fun z : integralClosure R0 L => ((z : L) : AlgebraicClosure K)) h)))⟩
  have hvw : v.asIdeal = w.asIdeal.comap (incl R0 K hML) := by
    ext y
    show y ∈ v.asIdeal ↔ inclU R0 hLU (incl R0 K hML y) ∈ Q
    rw [hcomp, hv, Ideal.mem_comap]
  -- the fixed field `F` of `I_w ∩ Gal(L/M)`: it contains `M` and `γ`
  obtain ⟨F, hFL, hmemF⟩ : ∃ F : IntermediateField K (AlgebraicClosure K), ∃ _ : F ≤ L,
      ∀ y : L, (y : AlgebraicClosure K) ∈ F ↔
        ∀ τ ∈ w.asIdeal.inertia (L ≃ₐ[K] L) ⊓ (IntermediateField.restrict hML).fixingSubgroup, τ y = y := by
    refine ⟨(IntermediateField.fixedField (w.asIdeal.inertia (L ≃ₐ[K] L) ⊓
      (IntermediateField.restrict hML).fixingSubgroup)).map L.val, ?_, fun y => ?_⟩
    · intro x hx
      obtain ⟨y, -, rfl⟩ := (IntermediateField.mem_map _).1 hx
      exact y.2
    · rw [IntermediateField.mem_map]
      constructor
      · rintro ⟨x, hx, hxy⟩
        have hxy' : x = y := Subtype.ext hxy
        subst hxy'
        exact (IntermediateField.mem_fixedField_iff _ _).1 hx
      · intro h
        exact ⟨y, (IntermediateField.mem_fixedField_iff _ _).2 h, rfl⟩
  have hMF : M ≤ F := fun x hx => (hmemF ⟨x, hML hx⟩).2 fun τ hτ =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Subgroup.mem_inf.1 hτ).2 _
      ((IntermediateField.mem_restrict hML _).2 hx)
  have hγF : (γ : AlgebraicClosure K) ∈ F := by
    refine (hmemF ⟨γ, hγL⟩).2 fun τ hτ => ?_
    obtain ⟨g, hgI, hg⟩ := exists_inertia_lift (R0 := R0) hLU (Q := Q) (Subgroup.mem_inf.1 hτ).1
    have hgM : ∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M → g x = x := by
      intro x hx
      have h1 := hg ⟨x, hML hx⟩
      have h2 : τ ⟨x, hML hx⟩ = ⟨x, hML hx⟩ :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Subgroup.mem_inf.1 hτ).2 _
          ((IntermediateField.mem_restrict hML _).2 hx)
      rw [h2] at h1
      exact h1
    have h4 : IntermediateField.inclusion hLU (τ ⟨γ, hγL⟩) = IntermediateField.inclusion hLU ⟨γ, hγL⟩ :=
      (hg ⟨γ, hγL⟩).symm.trans (hfix g hgI hgM)
    exact (IntermediateField.inclusion hLU).injective h4
  have hIeq : w.asIdeal.inertia (L ≃ₐ[K] L) ⊓ (IntermediateField.restrict hML).fixingSubgroup =
      w.asIdeal.inertia (L ≃ₐ[K] L) ⊓ (IntermediateField.restrict hFL).fixingSubgroup := by
    apply le_antisymm
    · intro τ hτ
      refine Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hτ).1,
        (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_⟩
      exact (hmemF y).1 ((IntermediateField.mem_restrict hFL _).1 hy) τ hτ
    · intro τ hτ
      refine Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hτ).1,
        (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_⟩
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Subgroup.mem_inf.1 hτ).2 y
        ((IntermediateField.mem_restrict hFL _).2 (hMF ((IntermediateField.mem_restrict hML _).1 hy)))
  -- instances at `F` and the prime `vF = w ∩ B_F`
  have : FiniteDimensional K F :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hFL).toLinearMap
      (IntermediateField.inclusion hFL).injective
  have : Algebra.IsSeparable K F :=
    Algebra.IsSeparable.of_algHom (F := K) (E := F) (E' := L) (f := IntermediateField.inclusion hFL)
  have : IsFractionRing (integralClosure R0 F) F :=
    integralClosure.isFractionRing_of_finite_extension (A := R0) K F
  have : IsDedekindDomain (integralClosure R0 F) := integralClosure.isDedekindDomain (A := R0) (K := K) (L := F)
  let vF : HeightOneSpectrum (integralClosure R0 F) := ⟨w.asIdeal.comap (incl R0 K hFL), Ideal.IsPrime.comap _, by
    refine (Submodule.ne_bot_iff _).2 ⟨incl R0 K hMF y0, ?_, ?_⟩
    · have h5 : incl R0 K hFL (incl R0 K hMF y0) = incl R0 K hML y0 := Subtype.ext (Subtype.ext rfl)
      rw [Ideal.mem_comap, h5, ← Ideal.mem_comap, ← hvw]
      exact hy0v
    · intro h
      exact hy00 (Subtype.ext (Subtype.ext
        (congrArg (fun z : integralClosure R0 F => ((z : F) : AlgebraicClosure K)) h)))⟩
  have hA := log_val_eq_card_mul (R0 := R0) hML w v hvw a
  have hB := log_val_eq_card_mul (R0 := R0) hFL w vF rfl ⟨γ, hγF⟩
  rw [← hIeq] at hB
  have hpow : IntermediateField.inclusion hML a = (IntermediateField.inclusion hFL ⟨γ, hγF⟩) ^ N := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    have h : ((γ ^ N : maxUnram A K) : AlgebraicClosure K) =
        ((IntermediateField.inclusion hMU a : maxUnram A K) : AlgebraicClosure K) := congrArg Subtype.val hγ
    rw [SubmonoidClass.coe_pow] at h
    exact h.symm
  rw [hpow, map_pow, WithZero.log_pow, nsmul_eq_mul, hB] at hA
  have he : (Nat.card ↥(w.asIdeal.inertia (L ≃ₐ[K] L) ⊓ (IntermediateField.restrict hML).fixingSubgroup) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  refine ⟨WithZero.log (vF.valuation F ⟨γ, hγF⟩), ?_⟩
  apply mul_left_cancel₀ he
  linear_combination hA.symm

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_LocNorm =====
section

/-!
# S4-PD (4), E4L part 4: the normalised tame generator at a finite level

* `zmod_exists_mul_of_nsmul`, `zmod_exists_unit_mul`: in `ℤ/N`, `ord(c) • g = 0` makes `g` a multiple of `c`, and
  elements of the same additive order differ by a unit.
* `exists_norm_tau` (N): for a boundary prime `Q`, a finite level `M ≤ K_U` with the prime `v = Q ∩ B_M`, and
  `J = I(Q) ∩ Fix(M)` (of finite exponent-index in `I(Q)`), there are `τ ∈ J` and a locally constant character
  `θ : J → ℤ/N` with `θ τ = 1`, invariant under `I(Q)`-conjugation, such that every locally constant character
  `χ : J → ℤ/N` is `χ(τ) • θ`, and `τ` is normalised by valuations: `kchar(α)(τ) = v(α ^ N) mod N` whenever
  `α ^ N ∈ M`. Uses `tame_inertia_le`, the valuation criterion `kchar_eq_of_val_lev` and the ramification converse
  `dvd_val_of_fix_lev`, through the cyclic subgroup of `ℤ/N` of valuations of level-`M` radicands.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh IsDedekindDomain Kummer

noncomputable section

section ZModAux

end ZModAux

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- (N) The normalised tame generator of `J = I(Q) ∩ Fix(M)`: `θ τ = 1`, every locally constant character is
`χ(τ) • θ`, and `kchar(α)(τ) = v(α ^ N) mod N` for every radical `α` with `α ^ N ∈ M`. -/
theorem exists_norm_tau {Q : Ideal (proChart A K R0)} (hQ : IsBdryPrime A K R0 Q)
    [Ring.HasFiniteQuotients R0] {p : ℕ} [Fact p.Prime] [CharP K p] {N d : ℕ} [NeZero N] [NeZero d]
    (hNA : IsUnit ((N * d : ℕ) : A)) (hNR : IsUnit ((N * d : ℕ) : R0)) {ζ : maxUnram A K}
    (hζ : IsPrimitiveRoot ζ (N * d)) (hζI : ∀ σ ∈ Q.inertia (Pi1 A K), σ ζ = ζ)
    (x : HeightOneSpectrum R0) (hx : x.asIdeal = Q.comap (algebraMap R0 (proChart A K R0)))
    {a : A} (ha : 1 < x.valuation K (algebraMap A K a))
    {M : IntermediateField K (AlgebraicClosure K)} (hMU : M ≤ maxUnram A K) [FiniteDimensional K M]
    [IsDedekindDomain (integralClosure R0 M)] [IsFractionRing (integralClosure R0 M) M]
    (v : HeightOneSpectrum (integralClosure R0 M)) (hv : v.asIdeal = Q.comap (inclU R0 hMU))
    {J : Subgroup (Pi1 A K)}
    (hJ : ∀ σ, σ ∈ J ↔ σ ∈ Q.inertia (Pi1 A K) ∧
      ∀ y : maxUnram A K, (y : AlgebraicClosure K) ∈ M → σ y = y)
    (k : ℕ) (hd : ∀ σ ∈ Q.inertia (Pi1 A K), σ ^ (p ^ k * d) ∈ J)
    {ζN : maxUnram A K} (hζN : IsPrimitiveRoot ζN N) (hζNJ : ∀ σ ∈ J, σ ζN = ζN) :
    ∃ τ : J, ∃ θ : J → ZMod N, IsLocallyConstant θ ∧ (∀ σ σ', θ (σ * σ') = θ σ + θ σ') ∧ θ τ = 1 ∧
      (∀ g ∈ Q.inertia (Pi1 A K), ∀ σ (hσ : σ ∈ J) (hσ' : g⁻¹ * σ * g ∈ J),
        θ ⟨g⁻¹ * σ * g, hσ'⟩ = θ ⟨σ, hσ⟩) ∧
      (∀ χ : J → ZMod N, IsLocallyConstant χ → (∀ σ σ', χ (σ * σ') = χ σ + χ σ') →
        ∀ σ, χ σ = χ τ * θ σ) ∧
      ∀ (α : (maxUnram A K)ˣ) (b : M), (α : maxUnram A K) ^ N = IntermediateField.inclusion hMU b →
        kchar hζN (Γ := J) α τ = ((WithZero.log (v.valuation M b) : ℤ) : ZMod N) := by
  classical
  have := hQ.1
  have hN : IsUnit (N : R0) := by
    have h := hNR
    rw [Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hJle : J ≤ Q.inertia (Pi1 A K) := fun σ hσ => ((hJ σ).1 hσ).1
  have hJM : ∀ σ ∈ J, ∀ y : maxUnram A K, (y : AlgebraicClosure K) ∈ M → σ y = y :=
    fun σ hσ => ((hJ σ).1 hσ).2
  obtain ⟨θ, τ₀, hθc, hθm, hθ1, hθconj, hθall⟩ := tame_inertia_le hQ hNA hNR hζ hζI x hx ha hJle k hd
  -- radicals of the level `M`
  have hrad : ∀ (α : (maxUnram A K)ˣ) (b : M), (α : maxUnram A K) ^ N = IntermediateField.inclusion hMU b →
      α ∈ rad J N := by
    intro α b h σ hσ
    rw [h]
    exact hJM σ hσ _ b.2
  have hne : ∀ (α : (maxUnram A K)ˣ) (b : M), (α : maxUnram A K) ^ N = IntermediateField.inclusion hMU b →
      b ≠ 0 := by
    intro α b h hb
    rw [hb, map_zero] at h
    exact pow_ne_zero _ α.ne_zero h
  have hpowγ : ∀ (α : (maxUnram A K)ˣ) (b : M), (α : maxUnram A K) ^ N = IntermediateField.inclusion hMU b →
      ∀ n : ℕ, ((α ^ n : (maxUnram A K)ˣ) : maxUnram A K) ^ N = IntermediateField.inclusion hMU (b ^ n) := by
    intro α b h n
    rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, h, map_pow]
  have hνpow : ∀ (b : M) (n : ℕ), ((WithZero.log (v.valuation M (b ^ n)) : ℤ) : ZMod N) =
      n • ((WithZero.log (v.valuation M b) : ℤ) : ZMod N) := by
    intro b n
    rw [map_pow, WithZero.log_pow, nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  have hkpow : ∀ α : (maxUnram A K)ˣ, α ∈ rad J N → ∀ (n : ℕ) (σ : J),
      kchar hζN (Γ := J) (α ^ n) σ = n • kchar hζN (Γ := J) α σ := by
    intro α hα n σ
    induction n with
    | zero => rw [pow_zero, zero_smul]; exact kchar_of_fix hζN (fixUnits J).one_mem σ
    | succ n ih => rw [pow_succ, kchar_mul_left hζN ((rad J N).pow_mem hα n) hα σ, ih, succ_nsmul]
  have hθ0 : θ 1 = 0 := by
    have h := hθm 1 1
    rw [mul_one] at h
    linear_combination -h
  have hθpow : ∀ n : ℕ, θ (τ₀ ^ n) = (n : ZMod N) := by
    intro n
    induction n with
    | zero => rw [pow_zero, hθ0, Nat.cast_zero]
    | succ n ih => rw [pow_succ, hθm, ih, hθ1, Nat.cast_succ]
  -- the subgroup `S ≤ ℤ/N` of valuations of level-`M` radicands, and a generator `g = v(b₀)`
  obtain ⟨S, hS⟩ : ∃ S : AddSubgroup (ZMod N), ∀ s, s ∈ S ↔ ∃ (α : (maxUnram A K)ˣ) (b : M),
      (α : maxUnram A K) ^ N = IntermediateField.inclusion hMU b ∧
        ((WithZero.log (v.valuation M b) : ℤ) : ZMod N) = s := by
    refine ⟨{
      carrier := {s | ∃ (α : (maxUnram A K)ˣ) (b : M),
        (α : maxUnram A K) ^ N = IntermediateField.inclusion hMU b ∧
          ((WithZero.log (v.valuation M b) : ℤ) : ZMod N) = s}
      add_mem' := by
        rintro _ _ ⟨α, b, hα, rfl⟩ ⟨β, c, hβ, rfl⟩
        refine ⟨α * β, b * c, by rw [Units.val_mul, mul_pow, hα, hβ, map_mul], ?_⟩
        rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 (hne α b hα))
          ((Valuation.ne_zero_iff _).2 (hne β c hβ)), Int.cast_add]
      zero_mem' := ⟨1, 1, by rw [Units.val_one, one_pow, map_one], by
        rw [map_one, WithZero.log_one, Int.cast_zero]⟩
      neg_mem' := by
        rintro _ ⟨α, b, hα, rfl⟩
        refine ⟨α⁻¹, b⁻¹, by rw [Units.val_inv_eq_inv_val, inv_pow, hα, map_inv₀], ?_⟩
        rw [map_inv₀, WithZero.log_inv, Int.cast_neg] }, fun s => Iff.rfl⟩
  obtain ⟨⟨g, hgS⟩, hgen⟩ := IsAddCyclic.exists_generator (α := S)
  obtain ⟨α₀, b₀, hb₀, hg₀⟩ := (hS g).1 hgS
  have hα₀ := hrad α₀ b₀ hb₀
  obtain ⟨c, hc⟩ := hθall (kchar hζN (Γ := J) α₀) (isLocallyConstant_kchar hζN α₀) (kchar_mul hζN hζNJ hα₀)
  -- `ord(c) • g = 0`, by the ramification converse
  have h1 : addOrderOf c • g = 0 := by
    have hfixU : α₀ ^ addOrderOf c ∈ fixUnits J := by
      refine (kchar_eq_zero_iff hζN ((rad J N).pow_mem hα₀ _)).1 fun σ => ?_
      rw [hkpow α₀ hα₀, hc, ← smul_mul_assoc, addOrderOf_nsmul_eq_zero, zero_mul]
    have hdvd := dvd_val_of_fix_lev hMU v hv (hpowγ α₀ b₀ hb₀ (addOrderOf c))
      (fun σ hσ hσM => hfixU σ ((hJ σ).2 ⟨hσ, hσM⟩))
    rw [← hg₀, ← hνpow]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 hdvd
  -- `ord(g) • c = 0`, by the valuation criterion
  have h2 : addOrderOf g • c = 0 := by
    have hval : ((WithZero.log (v.valuation M (b₀ ^ addOrderOf g)) : ℤ) : ZMod N) =
        ((WithZero.log (v.valuation M (1 : M)) : ℤ) : ZMod N) := by
      rw [hνpow, hg₀, addOrderOf_nsmul_eq_zero, map_one, WithZero.log_one, Int.cast_zero]
    have hk := congrFun (kchar_eq_of_val_lev hN hζN hJle hMU v hv hJM ((rad J N).pow_mem hα₀ _)
      (rad J N).one_mem (pow_ne_zero _ (hne α₀ b₀ hb₀)) one_ne_zero (hpowγ α₀ b₀ hb₀ _)
      (by rw [Units.val_one, one_pow, map_one]) hval) τ₀
    rw [hkpow α₀ hα₀, hc, hθ1, mul_one, kchar_of_fix hζN (fixUnits J).one_mem] at hk
    exact hk
  obtain ⟨u, hu⟩ := zmod_exists_unit_mul h1 h2
  let τ : J := τ₀ ^ (u : ZMod N).val
  have hθτ : θ τ = u := by
    show θ (τ₀ ^ (u : ZMod N).val) = u
    rw [hθpow, ZMod.natCast_zmod_val]
  let θ' : J → ZMod N := fun σ => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * θ σ
  have hθ'm : ∀ σ σ', θ' (σ * σ') = θ' σ + θ' σ' := fun σ σ' => by
    show _ * θ (σ * σ') = _ * θ σ + _ * θ σ'
    rw [hθm, mul_add]
  refine ⟨τ, θ', hθc.comp (fun t : ZMod N => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * t), hθ'm, ?_, ?_, ?_, ?_⟩
  · show ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * θ τ = 1
    rw [hθτ, Units.inv_mul]
  · intro g' hg' σ hσ hσ'
    show ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * θ _ = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * θ _
    rw [hθconj g' hg' σ hσ hσ']
  · intro χ hχc hχm σ
    obtain ⟨c', hc'⟩ := hθall χ hχc hχm
    have hu1 : (u : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := Units.mul_inv u
    show χ σ = χ τ * (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * θ σ)
    rw [hc' σ, hc' τ, hθτ]
    linear_combination (-(c' * θ σ)) * hu1
  · intro α b h
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen ⟨_, (hS _).2 ⟨α, b, h, rfl⟩⟩)
    have hz' : z • g = ((WithZero.log (v.valuation M b) : ℤ) : ZMod N) := congrArg Subtype.val hz
    obtain ⟨m, hmg⟩ : ∃ m : ℕ, m • g = ((WithZero.log (v.valuation M b) : ℤ) : ZMod N) :=
      ⟨(z : ZMod N).val, by rw [← hz', nsmul_eq_mul, zsmul_eq_mul, ZMod.natCast_zmod_val]⟩
    have hval : ((WithZero.log (v.valuation M b) : ℤ) : ZMod N) =
        ((WithZero.log (v.valuation M (b₀ ^ m)) : ℤ) : ZMod N) := by
      rw [hνpow, hg₀, hmg]
    have hk := congrFun (kchar_eq_of_val_lev hN hζN hJle hMU v hv hJM (hrad α b h) ((rad J N).pow_mem hα₀ m)
      (hne α b h) (pow_ne_zero _ (hne α₀ b₀ hb₀)) h (hpowγ α₀ b₀ hb₀ m) hval) τ
    rw [hk, hkpow α₀ hα₀, hc, hθτ, ← hmg, hu, mul_comm c]

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResRad =====
section

/-!
# S4-PD (4), E4B part 5a: radicands in constant levels, and normalisation along constant extensions

* `exists_sup_constLevel_of_fixed`: an element of `K_U` fixed by `π₁^geo ∩ Gal(K_U/M)` lies in
  `M ⊔ K(𝔽_{p^(e k)})` for some `k > 0` (infinite Galois correspondence on `K_U / K`).
* `log_val_eq_of_inertia_fix`: if `M ≤ M'` are finite levels and every inertia element at `Q` fixing `M` fixes `M'`
  (e.g. `M'` a constant extension of `M`), valuations of elements of `M` agree at `Q ∩ B_M` and `Q ∩ B_M'`.
* `kchar_norm_of_le`: a tame generator normalised by the radicands of `M` is normalised by those of `M'`, once every
  valuation class of an `M'`-radicand is one of an `M`-radicand.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer TameInertia IsDedekindDomain

noncomputable section

section Rad

end Rad

section Val

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- Valuations agree along an extension of finite levels `M ≤ M'` in which inertia at `Q` fixing `M` fixes `M'`. -/
theorem log_val_eq_of_inertia_fix [Ring.HasFiniteQuotients R0] {Q : Ideal (proChart A K R0)} [Q.IsPrime]
    {M M' : IntermediateField K (AlgebraicClosure K)} (hMM : M ≤ M') (hMU : M ≤ maxUnram A K)
    (hMU' : M' ≤ maxUnram A K) [FiniteDimensional K M']
    [IsDedekindDomain (integralClosure R0 M)] [IsFractionRing (integralClosure R0 M) M]
    [IsDedekindDomain (integralClosure R0 M')] [IsFractionRing (integralClosure R0 M') M']
    (v : HeightOneSpectrum (integralClosure R0 M)) (hv : v.asIdeal = Q.comap (inclU R0 hMU))
    (v' : HeightOneSpectrum (integralClosure R0 M')) (hv' : v'.asIdeal = Q.comap (inclU R0 hMU'))
    (hfix : ∀ σ ∈ Q.inertia (Pi1 A K), (∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M → σ x = x) →
      ∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M' → σ x = x)
    (b : M) :
    WithZero.log (v'.valuation M' (IntermediateField.inclusion hMM b)) = WithZero.log (v.valuation M b) := by
  classical
  obtain ⟨t, ht⟩ : M'.FG := by
    have : Module.Finite K M'.toSubalgebra.toSubmodule := inferInstanceAs (Module.Finite K M')
    exact IntermediateField.fg_of_fg_toSubalgebra M' (Subalgebra.fg_of_fg_toSubmodule Submodule.FG.of_finite)
  obtain ⟨L, hL, hle⟩ := exists_unramSet_of_finite A K t (fun x hx =>
    hMU' (by rw [← ht]; exact IntermediateField.subset_adjoin K _ (Finset.mem_coe.2 hx)))
  have : FiniteDimensional K L := hL.1
  have : IsGalois K L := hL.2.1
  have hLU : L ≤ maxUnram A K := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hL
  have hM'L : M' ≤ L := by
    rw [← ht]
    exact hle
  have hML : M ≤ L := hMM.trans hM'L
  have : IsFractionRing (integralClosure R0 L) L :=
    integralClosure.isFractionRing_of_finite_extension (A := R0) K L
  have : IsDedekindDomain (integralClosure R0 L) := integralClosure.isDedekindDomain (A := R0) (K := K) (L := L)
  have hcomp : ∀ y : integralClosure R0 M, inclU R0 hLU (incl R0 K hML y) = inclU R0 hMU y :=
    fun y => Subtype.ext (Subtype.ext rfl)
  have hcomp' : ∀ y : integralClosure R0 M', inclU R0 hLU (incl R0 K hM'L y) = inclU R0 hMU' y :=
    fun y => Subtype.ext (Subtype.ext rfl)
  obtain ⟨y0, hy0v, hy00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let w : HeightOneSpectrum (integralClosure R0 L) := ⟨Q.comap (inclU R0 hLU), Ideal.IsPrime.comap _, by
    refine (Submodule.ne_bot_iff _).2 ⟨incl R0 K hML y0, ?_, ?_⟩
    · rw [Ideal.mem_comap, hcomp, ← Ideal.mem_comap, ← hv]
      exact hy0v
    · intro h
      exact hy00 (Subtype.ext (Subtype.ext
        (congrArg (fun z : integralClosure R0 L => ((z : L) : AlgebraicClosure K)) h)))⟩
  have hvw : v.asIdeal = w.asIdeal.comap (incl R0 K hML) := by
    ext y
    show y ∈ v.asIdeal ↔ inclU R0 hLU (incl R0 K hML y) ∈ Q
    rw [hcomp, hv, Ideal.mem_comap]
  have hv'w : v'.asIdeal = w.asIdeal.comap (incl R0 K hM'L) := by
    ext y
    show y ∈ v'.asIdeal ↔ inclU R0 hLU (incl R0 K hM'L y) ∈ Q
    rw [hcomp', hv', Ideal.mem_comap]
  have hIeq : w.asIdeal.inertia (L ≃ₐ[K] L) ⊓ (IntermediateField.restrict hML).fixingSubgroup =
      w.asIdeal.inertia (L ≃ₐ[K] L) ⊓ (IntermediateField.restrict hM'L).fixingSubgroup := by
    apply le_antisymm
    · intro τ hτ
      refine Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hτ).1, ?_⟩
      obtain ⟨g, hgI, hg⟩ := TameInertia.exists_inertia_lift (R0 := R0) hLU (Q := Q) (Subgroup.mem_inf.1 hτ).1
      have hgM : ∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M → g x = x := by
        intro x hx
        have h1 := hg ⟨x, hML hx⟩
        have h2 : τ ⟨x, hML hx⟩ = ⟨x, hML hx⟩ :=
          (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Subgroup.mem_inf.1 hτ).2 _
            ((IntermediateField.mem_restrict hML _).2 hx)
        rw [h2] at h1
        exact h1
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      have h3 := hfix g hgI hgM (IntermediateField.inclusion hLU y) ((IntermediateField.mem_restrict hM'L _).1 hy)
      rw [hg y] at h3
      exact (IntermediateField.inclusion hLU).injective h3
    · intro τ hτ
      refine Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hτ).1, ?_⟩
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Subgroup.mem_inf.1 hτ).2 y
        ((IntermediateField.mem_restrict hM'L _).2 (hMM ((IntermediateField.mem_restrict hML _).1 hy)))
  have h1 := log_val_eq_card_mul (R0 := R0) hML w v hvw b
  have h2 := log_val_eq_card_mul (R0 := R0) hM'L w v' hv'w (IntermediateField.inclusion hMM b)
  have hpos : (0 : ℤ) < (Nat.card ↥(w.asIdeal.inertia (L ≃ₐ[K] L) ⊓
      (IntermediateField.restrict hM'L).fixingSubgroup) : ℤ) := by
    exact_mod_cast Nat.card_pos
  rw [hIeq] at h1
  have h12 : IntermediateField.inclusion hM'L (IntermediateField.inclusion hMM b) =
      IntermediateField.inclusion hML b := rfl
  rw [h12, h1] at h2
  exact (mul_left_cancel₀ hpos.ne' h2).symm

end Val

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResBdry2 =====
section

/-!
# S4-PD (4), E4B part 3c (end): exact boundary residue degrees at a constant extension of a level

* `card_quot_sup_bdry` (any chart): if `y ^ (p^k) ≡ y` modulo every nonzero prime of `B_L`, every nonzero prime `w` of
  `B_{L ⊔ K(𝔽_{p^k})}` is maximal with a finite residue field of at most `p^k` elements.
* `card_bdry_sup` (S3 chart, `R0 = O_∞`): if `y ^ (q^m) ≡ y` modulo every boundary prime of `L`, every boundary residue
  field of `L ⊔ K(𝔽_{p^(e m)})` has exactly `q^m` elements (the hypothesis `hdi` of `dvd_sum_bdry`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a

noncomputable section

section Chart

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

set_option synthInstance.maxHeartbeats 400000 in
/-- **Boundary residue fields of a constant extension** (any chart): if `y ^ (p^k) ≡ y` modulo every nonzero prime of
`B_L`, every nonzero prime of `B_{L ⊔ K(𝔽_{p^k})}` is maximal with at most `p^k` residues. -/
theorem card_quot_sup_bdry [Ring.HasFiniteQuotients R0] [IsDomain R0] [IsIntegrallyClosed R0]
    [IsFractionRing R0 K] {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    [FiniteDimensional K L] {k : ℕ} (hk : 0 < k) (hCU : constLevel K p k ≤ maxUnram A K)
    (hres : ∀ w : Ideal (integralClosure R0 L), w.IsPrime → w ≠ ⊥ →
      ∀ y : integralClosure R0 L, y ^ (p ^ k) - y ∈ w)
    (w : Ideal (integralClosure R0 ↥(L ⊔ constLevel K p k))) [hwP : w.IsPrime] (hw : w ≠ ⊥) :
    Finite (integralClosure R0 ↥(L ⊔ constLevel K p k) ⧸ w) ∧
      Nat.card (integralClosure R0 ↥(L ⊔ constLevel K p k) ⧸ w) ≤ p ^ k ∧ w.IsMaximal := by
  obtain ⟨P, hP, hPw⟩ := exists_prime_comap_eq (R0 := R0) (S := proChart A K R0)
    (inclU R0 (sup_le hLU hCU)) (inclU_injective _) w
  have := hP
  have hinj := algebraMap_proChart_injective (A := A) (K := K) (R0 := R0)
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    apply hw
    rw [← hPw]
    exact Ideal.comap_bot_of_injective _ (inclU_injective _)
  have hPu : P.under R0 ≠ ⊥ := by
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    exact Ideal.comap_ne_bot_of_integral_mem hx0 hxP (Algebra.IsIntegral.isIntegral x)
  obtain ⟨r, hrP, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPu
  have hPL : P.comap (inclU R0 hLU) ≠ ⊥ := by
    intro h
    have h1 : algebraMap R0 (integralClosure R0 L) r ∈ P.comap (inclU R0 hLU) := by
      rw [Ideal.mem_comap, AlgHom.commutes]; exact hrP
    rw [h, Ideal.mem_bot] at h1
    have h2 := congrArg (inclU R0 hLU) h1
    rw [AlgHom.commutes, map_zero] at h2
    exact hr0 (hinj (h2.trans (map_zero _).symm))
  have hres' : ∀ y : integralClosure R0 L, y ^ (p ^ k) - y ∈ P.comap (inclU R0 hLU) :=
    hres _ (Ideal.comap_isPrime _ _) hPL
  obtain ⟨hfin, hle⟩ := finite_card_quot_sup hLU hk hCU P hP0 hres'
  have hwu : w.comap (algebraMap R0 (integralClosure R0 ↥(L ⊔ constLevel K p k))) = P.under R0 := by
    rw [← hPw]
    ext r
    show inclU R0 (sup_le hLU hCU) (algebraMap R0 _ r) ∈ P ↔ algebraMap R0 (proChart A K R0) r ∈ P
    rw [AlgHom.commutes]
  rw [hPw] at hfin hle
  exact ⟨hfin, hle, Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := R0) w
    (by rw [hwu]; exact Ring.HasFiniteQuotients.maximalOfPrime hPu)⟩

end Chart

section Level

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResMax =====
section

/-!
# S4-PD (4), E4B part 5b: one normalised tame generator for all constant levels

* `exists_stable`: finitely many families of subsets of `ℤ/N`, monotone along divisibility, are all constant on the
  multiples of one index `k₀`.
* `radVal` (valuation classes of the radicands of a level at `Q ∩ B_L`), `radVal_mono` (they grow along extensions in
  which inertia fixing the smaller level fixes the larger one).
* `exists_stable_tau`: for boundary primes `Q t` (`t` in a finite type) there are `k₀ > 0` and generators `τ t`
  normalised at every constant level `M ⊔ K(𝔽_{p^(e k)})` with `k₀ ∣ k` (from one normalisation per level).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial

noncomputable section

section Chart

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

set_option synthInstance.maxHeartbeats 400000 in
theorem radVal_mono [Ring.HasFiniteQuotients R0] {Q : Ideal (proChart A K R0)} (hQ : IsBdryPrime A K R0 Q)
    {L L' : IntermediateField K (AlgebraicClosure K)} (hLL : L ≤ L') (hLU : L ≤ maxUnram A K)
    (hL'U : L' ≤ maxUnram A K) [FiniteDimensional K L']
    [IsDedekindDomain (integralClosure R0 L)] [IsFractionRing (integralClosure R0 L) L]
    [IsDedekindDomain (integralClosure R0 L')] [IsFractionRing (integralClosure R0 L') L']
    (hfix : ∀ σ ∈ Q.inertia (Pi1 A K), (∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ L → σ x = x) →
      ∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ L' → σ x = x) (N : ℕ) :
    radVal Q hLU N ⊆ radVal Q hL'U N := by
  have := hQ.1
  rintro c ⟨α, b, hα, hc⟩
  refine ⟨α, IntermediateField.inclusion hLL b, hα, fun v' hv' => ?_⟩
  rw [log_val_eq_of_inertia_fix hLL hLU hL'U (bdryPlace hQ hLU) rfl v' hv' hfix b]
  exact hc _ rfl

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **One normalised generator per boundary prime for all constant levels** `M ⊔ K(𝔽_{p^(e k)})`, `k₀ ∣ k`. -/
theorem exists_stable_tau [Ring.HasFiniteQuotients R0] {e : ℕ} (he : 0 < e)
    {N : ℕ} [NeZero N] (hN : IsUnit (N : R0)) {ζN : maxUnram A K} (hζN : IsPrimitiveRoot ζN N)
    {M : IntermediateField K (AlgebraicClosure K)} (hM : M ∈ unramSet A K)
    {T : Type} [Fintype T] (Q : T → Ideal (proChart A K R0)) (hQ : ∀ t, IsBdryPrime A K R0 (Q t))
    (J : T → Subgroup (Pi1 A K))
    (hJ : ∀ t, ∀ σ ∈ J t, σ ∈ (Q t).inertia (Pi1 A K) ∧
      ∀ y : maxUnram A K, (y : AlgebraicClosure K) ∈ M → σ y = y)
    (P : ∀ t, J t → Prop)
    (htau : ∀ k, 0 < k → ∀ (hLU : M ⊔ constLevel K p (e * k) ≤ maxUnram A K)
      [IsDedekindDomain (integralClosure R0 ↥(M ⊔ constLevel K p (e * k)))]
      [IsFractionRing (integralClosure R0 ↥(M ⊔ constLevel K p (e * k))) ↥(M ⊔ constLevel K p (e * k))]
      (t : T) (v : HeightOneSpectrum (integralClosure R0 ↥(M ⊔ constLevel K p (e * k)))),
      v.asIdeal = (Q t).comap (inclU R0 hLU) →
      ∃ τ : J t, P t τ ∧ ∀ (α : (maxUnram A K)ˣ) (b : ↥(M ⊔ constLevel K p (e * k))),
        (α : maxUnram A K) ^ N = IntermediateField.inclusion hLU b →
        kchar hζN (Γ := J t) α τ =
          ((WithZero.log (v.valuation ↥(M ⊔ constLevel K p (e * k)) b) : ℤ) : ZMod N)) :
    ∃ k₀, 0 < k₀ ∧ ∃ τ : ∀ t, J t, (∀ t, P t (τ t)) ∧
      ∀ k, 0 < k → k₀ ∣ k → ∀ (hLU : M ⊔ constLevel K p (e * k) ≤ maxUnram A K)
      [IsDedekindDomain (integralClosure R0 ↥(M ⊔ constLevel K p (e * k)))]
      [IsFractionRing (integralClosure R0 ↥(M ⊔ constLevel K p (e * k))) ↥(M ⊔ constLevel K p (e * k))]
      (t : T) (v : HeightOneSpectrum (integralClosure R0 ↥(M ⊔ constLevel K p (e * k)))),
      v.asIdeal = (Q t).comap (inclU R0 hLU) →
      ∀ (α : (maxUnram A K)ˣ) (b : ↥(M ⊔ constLevel K p (e * k))),
        (α : maxUnram A K) ^ N = IntermediateField.inclusion hLU b →
        kchar hζN (Γ := J t) α (τ t) =
          ((WithZero.log (v.valuation ↥(M ⊔ constLevel K p (e * k)) b) : ℤ) : ZMod N) := by
  classical
  have hMU : M ≤ maxUnram A K := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hM
  have hLk : ∀ k, 0 < k → M ⊔ constLevel K p (e * k) ∈ unramSet A K := fun k hk =>
    sup_mem_unramSet A K hM (constLevel_mem_unramSet A (Nat.mul_pos he hk))
  have hLkU : ∀ k, 0 < k → M ⊔ constLevel K p (e * k) ≤ maxUnram A K := fun k hk => by
    rw [maxUnram_eq_sSup]
    exact le_sSup (hLk k hk)
  have hfixk : ∀ k, 0 < k → ∀ t, ∀ σ ∈ (Q t).inertia (Pi1 A K),
      (∀ y : maxUnram A K, (y : AlgebraicClosure K) ∈ M → σ y = y) →
      ∀ y : maxUnram A K, (y : AlgebraicClosure K) ∈ M ⊔ constLevel K p (e * k) → σ y = y := by
    intro k hk t σ hσ hσM
    have := (hQ t).1
    exact inertia_fix_sup he hMU (Nat.mul_pos he hk) (le_sup_right.trans (hLkU k hk)) hσ hσM
  have hFD : ∀ k, 0 < k → FiniteDimensional K ↥(M ⊔ constLevel K p (e * k)) := fun k hk => (hLk k hk).1
  have hDed : ∀ k, 0 < k → IsDedekindDomain (integralClosure R0 ↥(M ⊔ constLevel K p (e * k))) :=
    fun k hk => by
      have := hFD k hk
      have : IsGalois K ↥(M ⊔ constLevel K p (e * k)) := (hLk k hk).2.1
      exact integralClosure.isDedekindDomain (A := R0) (K := K) (L := ↥(M ⊔ constLevel K p (e * k)))
  have hFrac : ∀ k, 0 < k → IsFractionRing (integralClosure R0 ↥(M ⊔ constLevel K p (e * k)))
      ↥(M ⊔ constLevel K p (e * k)) := fun k hk => by
    have := hFD k hk
    exact integralClosure.isFractionRing_of_finite_extension (A := R0) K _
  have hLL : ∀ k k', 0 < k → 0 < k' → k ∣ k' →
      M ⊔ constLevel K p (e * k) ≤ M ⊔ constLevel K p (e * k') := fun k k' hk hk' hdvd =>
    sup_le_sup_left (constLevel_le_of_dvd (Nat.mul_pos he hk') (Nat.mul_dvd_mul_left e hdvd)) M
  let S : T → ℕ → Set (ZMod N) := fun t k => if hk : 0 < k then
    (haveI := hDed k hk; haveI := hFrac k hk; radVal (Q t) (hLkU k hk) N) else ∅
  have hS_eq : ∀ t k (hk : 0 < k), S t k =
      (haveI := hDed k hk; haveI := hFrac k hk; radVal (Q t) (hLkU k hk) N) := fun t k hk => dif_pos hk
  have hmono : ∀ t k k', 0 < k → 0 < k' → k ∣ k' → S t k ⊆ S t k' := by
    intro t k k' hk hk' hdvd
    rw [hS_eq t k hk, hS_eq t k' hk']
    have := hFD k' hk'
    have := hDed k hk
    have := hFrac k hk
    have := hDed k' hk'
    have := hFrac k' hk'
    exact radVal_mono (hQ t) (hLL k k' hk hk' hdvd) (hLkU k hk) (hLkU k' hk')
      (fun σ hσ h => hfixk k' hk' t σ hσ fun y hy => h y (le_sup_left (a := M) hy)) N
  obtain ⟨k₀, hk₀, hstab⟩ := exists_stable S hmono
  have := hFD k₀ hk₀
  have := hDed k₀ hk₀
  have := hFrac k₀ hk₀
  choose τ hP hnorm using fun t => htau k₀ hk₀ (hLkU k₀ hk₀) t (bdryPlace (hQ t) (hLkU k₀ hk₀)) rfl
  refine ⟨k₀, hk₀, τ, hP, ?_⟩
  intro k hk hdvd hLU _ _ t v hv α b hα
  have := hFD k hk
  have := (hQ t).1
  have hJle : J t ≤ (Q t).inertia (Pi1 A K) := fun σ hσ => (hJ t σ hσ).1
  have hfix' : ∀ σ ∈ (Q t).inertia (Pi1 A K),
      (∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M ⊔ constLevel K p (e * k₀) → σ x = x) →
      ∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M ⊔ constLevel K p (e * k) → σ x = x :=
    fun σ hσ h => hfixk k hk t σ hσ fun y hy => h y (le_sup_left (a := M) hy)
  have hval := log_val_eq_of_inertia_fix (hLL k₀ k hk₀ hk hdvd) (hLkU k₀ hk₀) hLU
    (bdryPlace (hQ t) (hLkU k₀ hk₀)) rfl v hv hfix'
  refine kchar_norm_of_le hN hζN hJle (hLL k₀ k hk₀ hk hdvd) (hLkU k₀ hk₀) hLU
    (bdryPlace (hQ t) (hLkU k₀ hk₀)) v hv
    (fun σ hσ => hfixk k hk t σ (hJ t σ hσ).1 (hJ t σ hσ).2) hval ?_ (hnorm t) α b hα
  intro α' b' hα'
  have hmem : ((WithZero.log (v.valuation ↥(M ⊔ constLevel K p (e * k)) b') : ℤ) : ZMod N) ∈ S t k := by
    rw [hS_eq t k hk]
    exact ⟨α', b', hα', fun v' hv' => by rw [HeightOneSpectrum.ext (hv'.trans hv.symm)]⟩
  have hmem0 := hstab t k hk hdvd hmem
  rw [hS_eq t k₀ hk₀] at hmem0
  obtain ⟨β, c, hβ, hc⟩ := hmem0
  exact ⟨β, c, hβ, hc _ rfl⟩

end Chart

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResGlob =====
section

/-!
# S4-PD (4), E4B part 5c: the global residue theorem

S3 setting (`F / 𝔽_q`, chart `(Rfin, F, Rinf)`), a finite level `M ≤ K_U` and representatives `Q t` of the
`Γ_H := π₁^geo ∩ Gal(K_U/M)`-orbits of boundary primes; `J t` is the inertia of `Q t` fixing `M`.

* `exists_tau_sum_eq_zero`: from one normalised generator per constant level (`htau`) there are `k₀ > 0` and
  generators `τ t ∈ J t`, normalised at every level `M ⊔ K(𝔽_{p^(e k)})` with `k₀ ∣ k`, such that
  `Σ_t χ(τ t) = 0` for EVERY locally constant additive `χ : Γ_H → ℤ/N` (global residue theorem).
* `htau_norm` (any chart): the level-wise hypothesis `htau` from `exists_norm_tau`.
* `exists_norm_tau_sum`: the same with the tame generators of `exists_norm_tau` and their characters `θ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

noncomputable section

section Chart

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- The level-wise normalisation hypothesis `htau` of `exists_stable_tau`, from `exists_norm_tau` at every constant
level `M ⊔ K(𝔽_{p^(e k)})` (inertia fixing `M` fixes these levels). -/
theorem htau_norm [Ring.HasFiniteQuotients R0] {e : ℕ} (he : 0 < e) {N : ℕ} [NeZero N]
    {ζN : maxUnram A K} (hζN : IsPrimitiveRoot ζN N) (hζNg : ∀ σ ∈ pi1geo A K (p ^ e), σ ζN = ζN)
    {M : IntermediateField K (AlgebraicClosure K)} (hM : M ∈ unramSet A K) (hMU : M ≤ maxUnram A K)
    {T : Type} (Q : T → Ideal (proChart A K R0)) (hQ : ∀ t, IsBdryPrime A K R0 (Q t))
    (J : T → Subgroup (Pi1 A K))
    (hJ : ∀ t σ, σ ∈ J t ↔ σ ∈ (Q t).inertia (Pi1 A K) ∧
      ∀ y : maxUnram A K, (y : AlgebraicClosure K) ∈ M → σ y = y)
    (d : T → ℕ) (hd0 : ∀ t, 0 < d t)
    (hNA : ∀ t, IsUnit ((N * d t : ℕ) : A)) (hNR : ∀ t, IsUnit ((N * d t : ℕ) : R0))
    (ζ : T → maxUnram A K) (hζ : ∀ t, IsPrimitiveRoot (ζ t) (N * d t))
    (hζI : ∀ t, ∀ σ ∈ (Q t).inertia (Pi1 A K), σ (ζ t) = ζ t)
    (x : T → HeightOneSpectrum R0) (hx : ∀ t, (x t).asIdeal = (Q t).comap (algebraMap R0 (proChart A K R0)))
    (a : T → A) (ha : ∀ t, 1 < (x t).valuation K (algebraMap A K (a t)))
    (kk : T → ℕ) (hd : ∀ t, ∀ σ ∈ (Q t).inertia (Pi1 A K), σ ^ (p ^ kk t * d t) ∈ J t) :
    ∀ k, 0 < k → ∀ (hLU : M ⊔ constLevel K p (e * k) ≤ maxUnram A K)
      [IsDedekindDomain (integralClosure R0 ↥(M ⊔ constLevel K p (e * k)))]
      [IsFractionRing (integralClosure R0 ↥(M ⊔ constLevel K p (e * k))) ↥(M ⊔ constLevel K p (e * k))]
      (t : T) (v : HeightOneSpectrum (integralClosure R0 ↥(M ⊔ constLevel K p (e * k)))),
      v.asIdeal = (Q t).comap (inclU R0 hLU) →
      ∃ τ : J t, TauProp (Q t) (J t) N τ ∧
      ∀ (α : (maxUnram A K)ˣ) (b : ↥(M ⊔ constLevel K p (e * k))),
        (α : maxUnram A K) ^ N = IntermediateField.inclusion hLU b →
        kchar hζN (Γ := J t) α τ =
          ((WithZero.log (v.valuation ↥(M ⊔ constLevel K p (e * k)) b) : ℤ) : ZMod N) := by
  intro k hk hLU _ _ t v hv
  have : NeZero (d t) := ⟨(hd0 t).ne'⟩
  have hLk : M ⊔ constLevel K p (e * k) ∈ unramSet A K :=
    sup_mem_unramSet A K hM (constLevel_mem_unramSet A (Nat.mul_pos he hk))
  have : FiniteDimensional K ↥(M ⊔ constLevel K p (e * k)) := hLk.1
  have := (hQ t).1
  have hJk : ∀ σ, σ ∈ J t ↔ σ ∈ (Q t).inertia (Pi1 A K) ∧
      ∀ y : maxUnram A K, (y : AlgebraicClosure K) ∈ M ⊔ constLevel K p (e * k) → σ y = y := by
    intro σ
    refine ⟨fun hσ => ⟨((hJ t σ).1 hσ).1, inertia_fix_sup he hMU (Nat.mul_pos he hk)
      (le_sup_right.trans hLU) ((hJ t σ).1 hσ).1 ((hJ t σ).1 hσ).2⟩,
      fun h => (hJ t σ).2 ⟨h.1, fun y hy => h.2 y (le_sup_left (a := M) hy)⟩⟩
  have hζNJ : ∀ σ ∈ J t, σ ζN = ζN := fun σ hσ =>
    hζNg σ (Kummer.inertia_le_pi1geo he rfl ((hJ t σ).1 hσ).1)
  obtain ⟨τ, θ, h1, h2, h3, h4, h5, h6⟩ := exists_norm_tau (hQ t) (hNA t) (hNR t) (hζ t) (hζI t) (x t)
    (hx t) (ha t) hLU v hv hJk (kk t) (hd t) hζN hζNJ
  exact ⟨τ, ⟨θ, h1, h2, h3, h4, h5⟩, h6⟩

end Chart

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ExDef =====
section

/-!
# S4-PD (4), E4X part 1: the divisibility hypothesis for boundary divisors, and Kummer roots from it

* `PicDivX A K R0 p N`: **`Pic⁰(X̄)` is `N`-divisible on boundary divisors** -- for every finite level `M ≤ K_U`
  whose boundary residue fields all have the same size and every boundary divisor `D` of `M` with `Σ D = 0`
  (degree `0`), after a constant extension `M·𝔽_{p^m}` some `a ≠ 0` has `N ∣ v_y(a)` at every finite place `y`
  and `D + div(a) ≡ 0 mod N` at the boundary. Explicit hypothesis of S4-PD item (4) (discharged downstream by
  S4-CoreB, like `CdOne.PicDivU`).
* `exists_root_picDivX`: from `PicDivX`, a unit `α ∈ K_U` with `α ^ N ∈ M ⊔ K(𝔽_{p^(e k)})` for every constant level
  `M ⊔ K(𝔽_{p^(e k)}) ⊇ L·𝔽_{p^m}`, whose boundary valuations are `-D mod N` (Kummer unramified criterion + valuations
  along constant extensions).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CdOne TameInertia IsDedekindDomain

noncomputable section

variable {A K : Type} [CommRing A] [IsDomain A] [IsDedekindDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K] {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Kummer roots from `PicDivX`**: a unit `α ∈ K_U` such that at every constant level `L₂ = M ⊔ K(𝔽_{p^(e k)})`
containing `L·𝔽_{p^m}`, `α ^ N = b ∈ L₂` with `v₂(b) ≡ -D(v) mod N` at the boundary place `v₂` of `L₂` over the place
`v` of `L` (both under one boundary prime `Q`). -/
theorem exists_root_picDivX [Ring.HasFiniteQuotients R0] {N : ℕ} [NeZero N] (hPic : PicDivX A K R0 p N)
    (hNA : IsUnit (N : A)) {e : ℕ} (he : 0 < e) {M L : IntermediateField K (AlgebraicClosure K)}
    (hM : M ∈ unramSet A K) (hMU : M ≤ maxUnram A K) (hL : L ∈ unramSet A K) (hLU : L ≤ maxUnram A K)
    (hML : M ≤ L) [hDL : IsDedekindDomain (integralClosure R0 L)] [hFL : IsFractionRing (integralClosure R0 L) L]
    {r : ℕ} (hr : ∀ w : HeightOneSpectrum (integralClosure R0 L), Nat.card (integralClosure R0 L ⧸ w.asIdeal) = r)
    (D : HeightOneSpectrum (integralClosure R0 L) → ℤ) (hD : (Function.support D).Finite)
    (hD0 : ∑ᶠ w, D w = 0) :
    ∃ m, 0 < m ∧ ∃ α : (maxUnram A K)ˣ, ∀ k, 0 < k → L ⊔ constLevel K p m ≤ M ⊔ constLevel K p (e * k) →
      ∀ (hL2U : M ⊔ constLevel K p (e * k) ≤ maxUnram A K),
      ∃ b : ↥(M ⊔ constLevel K p (e * k)), (α : maxUnram A K) ^ N = IntermediateField.inclusion hL2U b ∧
        ∀ [IsDedekindDomain (integralClosure R0 ↥(M ⊔ constLevel K p (e * k)))]
          [IsFractionRing (integralClosure R0 ↥(M ⊔ constLevel K p (e * k))) ↥(M ⊔ constLevel K p (e * k))]
          (Q : Ideal (proChart A K R0)), IsBdryPrime A K R0 Q →
          ∀ v2 : HeightOneSpectrum (integralClosure R0 ↥(M ⊔ constLevel K p (e * k))),
            v2.asIdeal = Q.comap (inclU R0 hL2U) →
          ∀ v : HeightOneSpectrum (integralClosure R0 L), v.asIdeal = Q.comap (inclU R0 hLU) →
            (N : ℤ) ∣ D v + WithZero.log (v2.valuation ↥(M ⊔ constLevel K p (e * k)) b) := by
  have hFDL : FiniteDimensional K L := hL.1
  obtain ⟨m, hm, a, ha0, hafin, habd⟩ := hPic L hFDL hLU r hr D hD hD0
  refine ⟨m, hm, ?_⟩
  have hL1 : L ⊔ constLevel K p m ∈ unramSet A K := sup_mem_unramSet A K hL (constLevel_mem_unramSet A hm)
  have hL1U : L ⊔ constLevel K p m ≤ maxUnram A K := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hL1
  have : FiniteDimensional K ↥(L ⊔ constLevel K p m) := hL1.1
  have : IsGalois K ↥(L ⊔ constLevel K p m) := hL1.2.1
  have hDA1 : IsDedekindDomain (integralClosure A ↥(L ⊔ constLevel K p m)) :=
    integralClosure.isDedekindDomain (A := A) (K := K) (L := ↥(L ⊔ constLevel K p m))
  have hFA1 : IsFractionRing (integralClosure A ↥(L ⊔ constLevel K p m)) ↥(L ⊔ constLevel K p m) :=
    integralClosure.isFractionRing_of_finite_extension (A := A) K _
  have hDR1 : IsDedekindDomain (integralClosure R0 ↥(L ⊔ constLevel K p m)) :=
    integralClosure.isDedekindDomain (A := R0) (K := K) (L := ↥(L ⊔ constLevel K p m))
  have hFR1 : IsFractionRing (integralClosure R0 ↥(L ⊔ constLevel K p m)) ↥(L ⊔ constLevel K p m) :=
    integralClosure.isFractionRing_of_finite_extension (A := R0) K _
  -- the Kummer root is unramified over `U`
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq ((a : ↥(L ⊔ constLevel K p m)) : AlgebraicClosure K)
    (Nat.pos_of_ne_zero (NeZero.ne N))
  have hγU : γ ∈ maxUnram A K := root_mem_maxUnram_of_dvd A hL1 hNA ha0 (fun y => hafin y) hγ
  have hγ0 : (⟨γ, hγU⟩ : maxUnram A K) ≠ 0 := by
    intro h0
    have h1 : γ = 0 := congrArg Subtype.val h0
    apply ha0
    have h2 : ((a : ↥(L ⊔ constLevel K p m)) : AlgebraicClosure K) = 0 := by
      rw [← hγ, h1, zero_pow (NeZero.ne N)]
    exact_mod_cast h2
  refine ⟨Units.mk0 _ hγ0, fun k hk hL12 hL2U => ?_⟩
  refine ⟨IntermediateField.inclusion hL12 a, by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, Units.val_mk0, IntermediateField.coe_inclusion, IntermediateField.coe_inclusion]
    exact hγ, ?_⟩
  intro _ _ Q hQ v2 hv2 v hv
  have := hQ.1
  let v1 : HeightOneSpectrum (integralClosure R0 ↥(L ⊔ constLevel K p m)) :=
    ⟨Q.comap (inclU R0 hL1U), Ideal.IsPrime.comap _, comap_inclU_ne_bot hL1U hQ⟩
  have h1 := habd v1
  have hu : underI R0 (le_sup_left : L ≤ L ⊔ constLevel K p m) v1 = v := by
    apply HeightOneSpectrum.ext
    rw [hv]
    ext x
    show x ∈ Ideal.comap (incl R0 K (le_sup_left : L ≤ L ⊔ constLevel K p m)) (Ideal.comap (inclU R0 hL1U) Q) ↔
      x ∈ Ideal.comap (inclU R0 hLU) Q
    have hxe : inclU R0 hL1U (incl R0 K (le_sup_left : L ≤ L ⊔ constLevel K p m) x) = inclU R0 hLU x := by
      apply Subtype.ext
      apply Subtype.ext
      simp only [inclU, AlgHom.coe_mapIntegralClosure, AlgHom.coe_restrictScalars', IntermediateField.coe_inclusion]
      exact incl_val R0 K _ x
    simp only [Ideal.mem_comap]
    rw [← hxe]
  have hCU : constLevel K p (e * k) ≤ maxUnram A K := le_sup_right.trans hL2U
  have hL2 : M ⊔ constLevel K p (e * k) ∈ unramSet A K :=
    sup_mem_unramSet A K hM (constLevel_mem_unramSet A (Nat.mul_pos he hk))
  have : FiniteDimensional K ↥(M ⊔ constLevel K p (e * k)) := hL2.1
  have h2 := log_val_eq_of_inertia_fix hL12 hL1U hL2U v1 rfl v2 hv2
    (fun σ hσ hσ1 => inertia_fix_sup he hMU (Nat.mul_pos he hk) hCU hσ
      (fun y hy => hσ1 y ((hML.trans le_sup_left) hy))) a
  rw [h2, ← hu]
  exact h1

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResAsm =====
section

/-!
# S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart

S3 setting (`F / 𝔽_q`, chart `(Rfin, F, Rinf)`), boundary primes `P s` (one per `π₁^geo`-orbit), a finite level
`M ≤ K_U` with `π : π₁ → Gf` (`Gf` finite, `ker π = Gal(K_U/M)`), and `N` prime to `p`.

* `conj_mem_inertia_smul`: `x I(Q) x⁻¹ ⊆ I(x • Q)`; `Inert Q := I(Q)`, `Jt π Q := I(Q) ∩ ker π`.
* `cosQA`, `cosB`, `cosQA_base`: the cover points `x_t • P (sh t)` and the base points (trivial cosets), with the
  cover / disjointness / inertia facts proved for a general chart `(A, K, R0)` (elaboration note: statements in the
  concrete S3 chart never mention `Ideal.inertia` or a generic `[MulAction]` term directly; they go through these
  chart-generic abbreviations, which instantiate cheaply).
* `exists_norm_tau_fin` (level data discharged) is in `Def_RP_Cone_ResAsmFin`.
* The assembly `exists_resDat` is in `Def_RP_Cone_ResAsm2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section Conj

end Conj

section Gen

end Gen

section CosA

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]
  {Gf : Type} [Group Gf] (π : Pi1 A K →* Gf) (Γ : Subgroup (Pi1 A K)) {S : Type} (I : S → Subgroup (Pi1 A K))
  (P : S → Ideal (proChart A K R0))

/-- **Cover**: every boundary prime is `g • cosQA t` with `g ∈ Γ ∩ ker π`. -/
theorem cosQA_cover {H : Subgroup (Pi1 A K)} (hπH : ∀ σ, π σ = 1 ↔ σ ∈ H)
    (hcov : ∀ Q, IsBdryPrime A K R0 Q → ∃ s, ∃ g ∈ Γ, Q = g • P s) (hI : ∀ s, I s = Inert (P s)) :
    ∀ Q, IsBdryPrime A K R0 Q → ∃ t, ∃ g ∈ Γ, g ∈ H ∧ Q = g • cosQA π Γ I P t := by
  have hstabI : ∀ s, ∀ δ ∈ I s, δ • P s = P s := fun s δ hδ => stabI_gen (P s) δ ((hI s).le hδ)
  intro Q hQ
  obtain ⟨s, γ, hγ, rfl⟩ := hcov Q hQ
  obtain ⟨t, ht, g, hg, hgπ, hgt⟩ := cos_cover (π := π) hstabI s hγ
  exact ⟨t, g, hg, (hπH g).1 hgπ, by rw [hgt, ← ht]⟩

theorem jt_base_iff (hI : ∀ s, I s = Inert (P s)) (hIΓ : ∀ s, I s ≤ Γ) (s : S) (g : Pi1 A K) :
    g ∈ Jt π (cosQA π Γ I P (cosB π Γ I s)) ↔ g ∈ Γ ⊓ I s ∧ π g = 1 :=
  Subgroup.mem_inf.trans (and_congr ((SetLike.ext_iff.1 (inert_cosQA_base π Γ I P hI s) g).trans
    ⟨fun h => Subgroup.mem_inf.2 ⟨hIΓ s h, h⟩, fun h => (Subgroup.mem_inf.1 h).2⟩) MonoidHom.mem_ker)

variable (τ : ∀ t : CosT π Γ I, Jt π (cosQA π Γ I P t))

theorem tau_base_ker (s : S) : π (τ (cosB π Γ I s) : Pi1 A K) = 1 :=
  MonoidHom.mem_ker.1 (Subgroup.mem_inf.1 (τ (cosB π Γ I s)).2).2

theorem yconj_ker (t : CosT π Γ I) :
    π (cosX π Γ I t * (τ (cosB π Γ I t.1) : Pi1 A K) * (cosX π Γ I t)⁻¹) = 1 := by
  rw [map_mul, map_mul, map_inv, tau_base_ker π Γ I P τ t.1, mul_one, mul_inv_cancel]

end CosA

section S3

end S3

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_TwLoc =====
section

/-!
# S4-PD (4), arithmetic twist part A: the local twist of tame characters

For `J ≤ I(Q)` with `σ ^ (p^k d) ∈ J` on `I(Q)` (as in `tame_inertia_le`), and `φ` stabilising `Q` with
`φ ζ = ζ ^ q` (`ζ` a primitive `N d`-th root of unity fixed by inertia):

* `exists_twist_char`: a generator `θ : J → ℤ/N` of the locally constant characters with
  `θ (φ σ φ⁻¹) = q • θ σ` (the cyclotomic twist, from the twist clause of `exists_tame_char` at level `N d`).
* `twist_hom`: every locally constant homomorphism `χ : J → M` to an abelian group killed by `N` satisfies
  `χ (φ σ φ⁻¹) = q • χ σ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh IsDedekindDomain Kummer

noncomputable section

section Alg

end Alg

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **Local twist.** For `J ≤ I(Q)` as in `tame_inertia_le` and `φ` stabilising `Q` with `φ ζ = ζ ^ q`, there is a
generator `θ` of the locally constant characters `J → ℤ/N` with `θ (φ σ φ⁻¹) = q • θ σ`. -/
theorem exists_twist_char {Q : Ideal (proChart A K R0)} (hQ : IsBdryPrime A K R0 Q)
    [Ring.HasFiniteQuotients R0] {p : ℕ} [Fact p.Prime] [CharP K p] {N d : ℕ} [NeZero N] [NeZero d]
    (hNA : IsUnit ((N * d : ℕ) : A)) (hNR : IsUnit ((N * d : ℕ) : R0)) {ζ : maxUnram A K}
    (hζ : IsPrimitiveRoot ζ (N * d)) (hζI : ∀ σ ∈ Q.inertia (Pi1 A K), σ ζ = ζ)
    (x : HeightOneSpectrum R0) (hx : x.asIdeal = Q.comap (algebraMap R0 (proChart A K R0)))
    {a : A} (ha : 1 < x.valuation K (algebraMap A K a))
    {J : Subgroup (Pi1 A K)} (hJ : J ≤ Q.inertia (Pi1 A K)) (k : ℕ)
    (hd : ∀ σ ∈ Q.inertia (Pi1 A K), σ ^ (p ^ k * d) ∈ J)
    (φ : Pi1 A K) (hφ : ∀ b : proChart A K R0, φ • b ∈ Q ↔ b ∈ Q) (q : ℕ) (hφζ : φ ζ = ζ ^ q) :
    ∃ θ : J → ZMod N, ∃ τ₀ : J, IsLocallyConstant θ ∧ (∀ σ τ, θ (σ * τ) = θ σ + θ τ) ∧ θ τ₀ = 1 ∧
      (∀ χ : J → ZMod N, IsLocallyConstant χ → (∀ σ τ, χ (σ * τ) = χ σ + χ τ) →
        ∃ c : ZMod N, ∀ σ, χ σ = c * θ σ) ∧
      ∀ σ (hσ : σ ∈ J) (hσ' : φ * σ * φ⁻¹ ∈ J), θ ⟨φ * σ * φ⁻¹, hσ'⟩ = q • θ ⟨σ, hσ⟩ := by
  have : NeZero (N * d) := ⟨Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne d)⟩
  obtain ⟨θ', hθc, hθm, ⟨σ₀, hθ1⟩, -, htw⟩ := exists_tame_char (p := p) hQ hNA hNR hζ hζI x hx ha
  let ι : J → Q.inertia (Pi1 A K) := fun σ => ⟨σ, hJ σ.2⟩
  have hιc : Continuous ι := continuous_subtype_val.subtype_mk _
  let r : J → ZMod (N * d) := fun σ => θ' (ι σ)
  have hr : ∀ σ τ, r (σ * τ) = r σ + r τ := fun σ τ => hθm (ι σ) (ι τ)
  have hpow : ∀ n : ℕ, θ' (σ₀ ^ n) = (n : ZMod (N * d)) := by
    intro n
    rw [char_pow θ' hθm σ₀ n, hθ1, nsmul_eq_mul, mul_one]
  let g : J := ⟨(σ₀ : Pi1 A K) ^ (p ^ k * d), hd _ σ₀.2⟩
  have hg : r g = ((p ^ k * d : ℕ) : ZMod (N * d)) := by
    rw [← hpow]
    show θ' (ι g) = _
    congr 1
  have hp : Nat.Coprime p (N * d) := coprime_of_isUnit (K := K) hNA
  obtain ⟨f, hf, τ₀, hτ₀⟩ := exists_div_char (Fact.out : p.Prime).pos hp r hr hg
  let θ : J → ZMod N := fun σ => f (r σ)
  have hθm' : ∀ σ τ, θ (σ * τ) = θ σ + θ τ := hf
  have hθc' : IsLocallyConstant θ := (hθc.comp_continuous hιc).comp f
  have hN : IsUnit (N : R0) := by
    rw [Nat.cast_mul] at hNR
    exact isUnit_of_mul_isUnit_left hNR
  have hζN : IsPrimitiveRoot (ζ ^ d) N := IsPrimitiveRoot.pow (NeZero.pos _) hζ (mul_comm N d)
  have hζJ : ∀ σ ∈ J, σ (ζ ^ d) = ζ ^ d := fun σ hσ => by rw [map_pow, hζI σ (hJ hσ)]
  have hw : φ ζ = epow ζ ((q : ℕ) : ZMod (N * d)) := by
    rw [epow, ZMod.val_natCast, pow_mod_N hζ]
    exact hφζ
  refine ⟨θ, τ₀, hθc', hθm', hτ₀, fun χ hχc hχ => exists_eq_mul_of_surj
    (fun χ' hc' h' => exists_ne_eq_of_family_le hQ hN hζN hJ hζJ χ' hc' h') hθc' hθm' hτ₀ hχc hχ,
    fun σ hσ hσ' => ?_⟩
  -- `r (φ σ φ⁻¹) = q r σ = r (σ ^ q)`, then apply `f`
  have hc : φ⁻¹ * (φ * σ * φ⁻¹) * φ ∈ Q.inertia (Pi1 A K) := inertia_conj hφ (hJ hσ')
  have h1 := htw φ hφ ((q : ℕ) : ZMod (N * d)) hw (φ * σ * φ⁻¹) (hJ hσ')
  have e1 : (⟨φ⁻¹ * (φ * σ * φ⁻¹) * φ, hc⟩ : Q.inertia (Pi1 A K)) = ι ⟨σ, hσ⟩ :=
    Subtype.ext (by show φ⁻¹ * (φ * σ * φ⁻¹) * φ = σ; group)
  have h2 : r ⟨φ * σ * φ⁻¹, hσ'⟩ = r (⟨σ, hσ⟩ ^ q) := by
    rw [char_pow r hr, nsmul_eq_mul]
    show θ' ⟨φ * σ * φ⁻¹, hJ hσ'⟩ = _
    rw [h1, e1]
  show f (r ⟨φ * σ * φ⁻¹, hσ'⟩) = q • f (r ⟨σ, hσ⟩)
  rw [h2]
  exact char_pow θ hθm' ⟨σ, hσ⟩ q

end

end TameInertia
end RamanujanPetersson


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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

variable {G : EtSh Λ (Spec (CommRingCat.of A))} (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

/-- A lift `w` of `1` in `(j^* E_s)_η̄`. -/
def lift : stalk Λ ((res j Λ).obj (pbSES s).X₂) (genPt A) := Classical.choose (exists_lift j s)

omit [IsAlgClosed k] in
theorem lift_spec : gs A ((res j Λ).map (pbSES s).g ≫ (resUnitIsoOf (Λ := Λ) j).hom) (lift j s) =
    oneStalk Λ (genPt A) :=
  Classical.choose_spec (exists_lift j s)

end P1

end RamanujanPetersson.EtCompact.RelDat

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

open RamanujanPetersson.Places (Rfin Rinf Oinf)
open RamanujanPetersson.RR
open RamanujanPetersson.CupDuality

section FF

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]

instance finite_rfin_ff : Module.Finite (Rfin Fq K) (Rfin Fq L) :=
  Module.Finite.of_restrictScalars_finite Fq[X] (Rfin Fq K) (Rfin Fq L)

instance finite_rinf_ff : Module.Finite (Rinf Fq K) (Rinf Fq L) :=
  Module.Finite.of_restrictScalars_finite (Oinf Fq) (Rinf Fq K) (Rinf Fq L)

end FF

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_Lefschetz_FrobSpec =====
section

/-!
# S4-Lefschetz, L4h part 3: Frobenius data at the boundary

For boundary data `D` (points `P s` of the pro-chart, inertia `D.inertia s`):
* `FrobSpec D ψ τ h`: `ψ⁻¹ • P s = h_s • P (τ s)` (the defining property of `trueTau`/`trueH`);
  `frobSpec_true`, `frobSpec_compat` (gives `BdryCompat`), `frobSpec_mul_geo`, `frobSpec_pow` (with `hpow`);
* `frobSpec_disj`, `frobSpec_unique` (geometric stabilisers of boundary points lie in inertia);
  `frobH1c_eq_true`: the Frobenius on `H¹_c` of any `FrobSpec` datum is the one of `trueTau`/`trueH`;
* `geoLift`, `gen_frobMatch`, `gen_bdryCompat`: for a cover (ShapGen setting of `Def_RP_Lefschetz_ShapData`), Frobenius
  data on the cover and on the base satisfy `FrobMatch` (the hypothesis of `shapiroH1c_frob`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh CP4a

noncomputable section

section Spec

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  {q : ℕ} {S : Type} (D : BdryData A K q R0 S)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- Uniqueness of Frobenius data up to inertia. -/
theorem frobSpec_unique (hstabD : ∀ s, ∀ σ ∈ pi1geo A K q, σ • D.P s = D.P s → σ ∈ D.inertia s)
    {ψ : Pi1 A K} {τ τ' : S → S} {h h' : S → pi1geo A K q} (hS : FrobSpec D ψ τ h)
    (hS' : FrobSpec D ψ τ' h') :
    τ' = τ ∧ ∀ s, (((h s)⁻¹ * h' s : pi1geo A K q) : Pi1 A K) ∈ D.inertia (τ s) := by
  have key : ∀ s, τ' s = τ s ∧ ((h' s : Pi1 A K))⁻¹ * (h s : Pi1 A K) ∈ D.inertia (τ s) := fun s =>
    frobSpec_disj D hstabD (h s).2 (h' s).2 ((hS s).symm.trans (hS' s))
  refine ⟨funext fun s => (key s).1, fun s => ?_⟩
  have h1 := (D.inertia (τ s)).inv_mem (key s).2
  rw [mul_inv_rev, inv_inv] at h1
  exact h1

end Spec

section Match

end Match

end

end Lefschetz
end RamanujanPetersson


end


