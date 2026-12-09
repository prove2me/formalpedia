-- Prove2me | Definitions.hex_8b.hex_09.Def_RPLib_FX_Lisse2D_026
-- name    : RPLib_FX_Lisse2D_026
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:00:11.528199+00:00
-- url     : https://prove2.me/theorems/8b09d7a2-d29a-5901-92fa-fbde4b91a60a
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 026
-- statement:
--   File 026 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_JacLaw_Span`: S4-JacLaw, file O1: `Sym^g(B)` is spanned by norms (polarization over an infinite field)
--   * `S4.Def_RP_JacAlg_Norm`: Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)
--   * `S4.Def_RP_JacAlg_Zeta`: Core B algebra, part 4: the zeta link (A5) and the roots of `P_π` (A6 applied)
--   * `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
--   * `S4.Def_RP_CoreB_Pert`: Core B, O7: `charpoly(M) = P₀` from the norm identity for `deg F ≠ 0` only
--   * `S4.Def_RP_PerfectCx_CxAlg`: S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module
--   * `S4.Def_RP_Swan_GlobVal`: S4-Swan (K2), part 16: the valuation condition for subgroups of an inertia group
--   * `S4.Def_RP_TameInertia_Count`: Tame inertia, part Count: the inertia orbit of an `N`-th root of the small root is full (S4-PD item (2), T8 count)
--   * `S4.Def_RP_GOS_A_Gen`: S4-GOS-A, part 2: the conductor of `A[ϖ]` in a totally ramified extension
--   * `S4.Def_RP_GOS_A_Tot`: S4-GOS-A, part 4: Hilbert's different formula in the totally ramified case
--   * `S4.Def_RP_GOS_A_Unr`: S4-GOS-A, part 5: the inertia ring is unramified
--   * `S4.Def_RP_GOS_A_Hilb`: S4-GOS-A, part 6: Hilbert's different formula
--   * `S4.Def_RP_EtPi1Geo_ChB`: S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_a0.hex_17.Def_RPLib_FX_Lisse2D_021
import Definitions.hex_ff.hex_a3.Def_RPLib_FX_Lisse2D_022

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 026

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_JacLaw_Span`: S4-JacLaw, file O1: `Sym^g(B)` is spanned by norms (polarization over an infinite field)
* `S4.Def_RP_JacAlg_Norm`: Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)
* `S4.Def_RP_JacAlg_Zeta`: Core B algebra, part 4: the zeta link (A5) and the roots of `P_π` (A6 applied)
* `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
* `S4.Def_RP_CoreB_Pert`: Core B, O7: `charpoly(M) = P₀` from the norm identity for `deg F ≠ 0` only
* `S4.Def_RP_PerfectCx_CxAlg`: S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module
* `S4.Def_RP_Swan_GlobVal`: S4-Swan (K2), part 16: the valuation condition for subgroups of an inertia group
* `S4.Def_RP_TameInertia_Count`: Tame inertia, part Count: the inertia orbit of an `N`-th root of the small root is full (S4-PD item (2), T8 count)
* `S4.Def_RP_GOS_A_Gen`: S4-GOS-A, part 2: the conductor of `A[ϖ]` in a totally ramified extension
* `S4.Def_RP_GOS_A_Tot`: S4-GOS-A, part 4: Hilbert's different formula in the totally ramified case
* `S4.Def_RP_GOS_A_Unr`: S4-GOS-A, part 5: the inertia ring is unramified
* `S4.Def_RP_GOS_A_Hilb`: S4-GOS-A, part 6: Hilbert's different formula
* `S4.Def_RP_EtPi1Geo_ChB`: S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_H0 =====
section

/-!
# S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk

* `galRep_unitSh`: `Gal(κ(x)^sep/κ(x))` acts trivially on the stalks of `Λ_X`;
* `h0Eval G x : H⁰(X, G) →+ G_x̄`, evaluation of a global section at `1 ∈ (Λ_X)_x̄ ≅ Λ`; it lands in the
  Galois invariants (`h0Eval_mem`);
* **`h0Equiv`**: for `A` a noetherian integrally closed domain and `G` lisse on `Spec A`,
  `H⁰(Spec A, G) ≃+ (G_η̄)^{Gal(η)}`; `fibRep_invariants`: the same submodule is the `π₁`-invariants of the
  fibre representation, so `H⁰(Spec A, G) ≃+ (G_η̄)^{π₁}` (`h0EquivPi1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr

universe u

section General

variable {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]

/-- `α_x̄(1)` is Galois invariant. -/
theorem h0Eval_mem (G : EtSh Λ X) (x : X) (α : H Λ G 0) : h0Eval Λ G x α ∈ (galRep Λ G x).invariants := by
  intro σ
  have h := LinearMap.congr_fun (galRep_natural Λ (Abelian.Ext.addEquiv₀ α) x σ) (oneStalk Λ x)
  simp only [LinearMap.comp_apply, galRep_unitSh, LinearMap.id_apply] at h
  exact h.symm

end General

section Spec

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_RelFull =====
section

/-!
# S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)

`x0 : X` lies in every nonempty open of `X`, `G` is a locally constant etale sheaf on `X` with charts at `x0`
(`FullAbs.HChart`), `V : X.Etale`. A function `μ` from the lifts of `x̄₀ = geomPtAt x0` to `V` into the stalk `G_x̄₀`
which is Galois-equivariant (`Equi`) is the germ function of a section of `G` over `V` (`exists_sec`). The proof is
the gluing argument of `FullAbs.exists_good`, with the local existence `LocalEx.exists_good` redone for `μ`.

* `orbFun b m`: the equivariant function extending `b ↦ m` along the Galois orbit of `b` (zero elsewhere), for `m`
  fixed by the stabilizer of `b` (`orbFun_equi`, `orbFun_val`).
* **`exists_sec_orb`**: under the same hypotheses, a section of `G` over `V` with germ `m` at `b`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X) (G : EtSh Λ X) {V : X.Etale}

variable {x0 G}

/-- **Relative fullness**: an equivariant germ function on the lifts to `V` is the germ function of a section. -/
theorem exists_sec (hgen : ∀ O : Set X, IsOpen O → O.Nonempty → x0 ∈ O) (hG : IsLocConst Λ G)
    (hch : FullAbs.HChart x0 G) {μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0} (hμ : Equi x0 G μ) :
    ∃ y : G.obj.obj (op V), ∀ a, ((geomPtAt x0).point.toPresheafFiber V a G.obj).hom y = μ a := by
  let R : Sieve V :=
    { arrows := fun _ g => ∃ y, Good x0 G μ g y
      downward_closed := fun {W W'} {g} (hg : ∃ y, Good x0 G μ g y) k => by
        obtain ⟨y, hy⟩ := hg
        exact ⟨_, good_map g k hy⟩ }
  have hR : R ∈ X.smallEtaleTopology V := by
    refine (mem_smallEtale_iff V R).2 fun u => ?_
    obtain ⟨T, h, _, g, w, hw, ⟨M, ⟨e⟩⟩, huniq⟩ := hch V u
    exact ⟨_, g, w, exists_good_chart hμ h M e huniq g, hw⟩
  obtain ⟨s, hs, -⟩ := existsUnique_glueS G R hR (fun _ _ hg => Classical.choose hg) (by
    intro V₁ V₂ W g₁ g₂ h₁ h₂ k₁ k₂ hk
    refine GenUniq.eq_of_germ x0 hgen hG W _ _ fun a => ?_
    refine ((FullAbs.germ_map x0 G k₁ a _).trans (Classical.choose_spec h₁ _)).trans
      (Eq.trans ?_ ((FullAbs.germ_map x0 G k₂ a _).trans (Classical.choose_spec h₂ _)).symm)
    exact congrArg μ ((Functor.map_comp_apply (geomPtAt x0).point.fiber k₁ g₁ a).symm.trans
      ((congrArg (fun m => (geomPtAt x0).point.fiber.map m a) hk).trans
        (Functor.map_comp_apply (geomPtAt x0).point.fiber k₂ g₂ a))))
  refine ⟨s, fun a => ?_⟩
  obtain ⟨W, g, hg, b, rfl⟩ := (geomPtAt x0).point.jointly_surjective R hR a
  exact (FullAbs.germ_map x0 G g b s).symm.trans
    ((congrArg ((geomPtAt x0).point.toPresheafFiber W b G.obj).hom (hs g hg)).trans
      (Classical.choose_spec hg b))

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_SpecLift =====
section

/-!
# S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure

`B = integralClosure A Ω` for a separably closed field `Ω` and a prime `𝔓` of `B`.
* `root_eq_of_sub_mem`: roots of `f` congruent modulo a prime of a domain, with `f'(a) ∉ 𝔓`, coincide.
* `exists_root_lift`: a root `c` of a monic `f` modulo `𝔓` with `f'(c) ∉ 𝔓` lifts to a root of `f` in `B`.
* `existsUnique_hasMap`: for a standard etale pair `P` over `A` and `w : P.Ring →ₐ[A] B ⧸ 𝔓` there is
  exactly one `x : B` with `P.HasMap (x : Ω)` and `x ≡ w X` modulo `𝔓`.
* `specLift P w : P.Ring →ₐ[A] Ω`, `specLift_unique`, and `specLift_fixed`: an automorphism of `Ω`
  acting trivially on `B ⧸ 𝔓` (inertia at `𝔓`) fixes `specLift P w`.
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]

variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime] (P : StandardEtalePair A)

/-- HEADLINE (C1): existence and uniqueness of the specialization lift of a standard etale point. -/
theorem existsUnique_hasMap [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) :
    ∃! x : integralClosure A Ω, P.HasMap (x : Ω) ∧ Ideal.Quotient.mk 𝔓 x = w P.X := by
  haveI := nontriv 𝔓
  have hw : P.HasMap (w P.X) := StandardEtalePair.hasMap_X.map w
  have hwd := hw.isUnit_derivative_f
  have hmk : ∀ (y : integralClosure A Ω) (q : A[X]),
      Ideal.Quotient.mk 𝔓 (aeval y q) = aeval (Ideal.Quotient.mk 𝔓 y) q := fun y q => by
    rw [← Ideal.Quotient.mkₐ_eq_mk A, aeval_algHom_apply]
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (w P.X)
  have hcf : aeval c P.f ∈ 𝔓 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk, hc]; exact hw.1
  have hd : ∀ y : integralClosure A Ω, Ideal.Quotient.mk 𝔓 y = w P.X →
      aeval y (derivative P.f) ∉ 𝔓 := fun y hy h => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk, hy] at h
    rw [h] at hwd
    exact not_isUnit_zero hwd
  obtain ⟨a, ha, hac⟩ := exists_root_lift 𝔓 P.monic_f c hcf (hd c hc)
  have hamk : Ideal.Quotient.mk 𝔓 a = w P.X := by
    rw [← hc]; exact Ideal.Quotient.eq.mpr hac
  have hval : ∀ (y : integralClosure A Ω) (q : A[X]), ((aeval y q : integralClosure A Ω) : Ω) =
      aeval (y : Ω) q := fun y q => coe_aeval _ y q
  refine ⟨a, ⟨⟨?_, ?_⟩, hamk⟩, ?_⟩
  · rw [← hval, ha]; rfl
  · rw [← hval]
    refine Ne.isUnit (ne_zero_of_isUnit_mk 𝔓 ?_)
    rw [hmk, hamk]; exact hw.2
  · rintro y ⟨hy, hymk⟩
    have hyf : aeval y P.f = 0 := Subtype.ext (by rw [hval]; exact hy.1)
    have hya : y - a ∈ 𝔓 := Ideal.Quotient.eq.mp (hymk.trans hamk.symm)
    refine (root_eq_of_sub_mem 𝔓 (P.f.map (algebraMap A (integralClosure A Ω))) ?_ ?_ hya ?_).symm
    · rw [eval_map_algebraMap]; exact ha
    · rw [eval_map_algebraMap]; exact hyf
    · rw [derivative_map, eval_map_algebraMap]; exact hd a hamk

/-- The specialization lift `ψ : P.Ring →ₐ[A] Ω` of `w`. -/
def specLiftX [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) : integralClosure A Ω :=
  (existsUnique_hasMap 𝔓 P w).exists.choose

theorem specLiftX_spec [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) :
    P.HasMap (specLiftX 𝔓 P w : Ω) ∧ Ideal.Quotient.mk 𝔓 (specLiftX 𝔓 P w) = w P.X :=
  (existsUnique_hasMap 𝔓 P w).exists.choose_spec

/-- The specialization lift as an algebra map. -/
def specLift [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) : P.Ring →ₐ[A] Ω :=
  P.lift _ (specLiftX_spec 𝔓 P w).1

theorem specLift_X [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) :
    specLift 𝔓 P w P.X = specLiftX 𝔓 P w :=
  P.lift_X _ _

/-- Uniqueness of the specialization lift. -/
theorem specLift_unique [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓)
    (ψ : P.Ring →ₐ[A] Ω) (x : integralClosure A Ω) (hx : (x : Ω) = ψ P.X)
    (hxw : Ideal.Quotient.mk 𝔓 x = w P.X) : ψ = specLift 𝔓 P w := by
  have hψ : P.HasMap (x : Ω) := hx ▸ StandardEtalePair.hasMap_X.map ψ
  have h := (existsUnique_hasMap 𝔓 P w).unique ⟨hψ, hxw⟩ (specLiftX_spec 𝔓 P w)
  apply StandardEtalePair.hom_ext
  rw [← hx, specLift_X, h]

/-- HEADLINE (C1, Galois): an automorphism acting trivially modulo `𝔓` fixes the lift. -/
theorem specLift_fixed [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓)
    (σ : Ω ≃ₐ[A] Ω) (hσ : ∀ b, galB σ b - b ∈ 𝔓) :
    (σ : Ω →ₐ[A] Ω).comp (specLift 𝔓 P w) = specLift 𝔓 P w := by
  refine specLift_unique 𝔓 P w _ (galB σ (specLiftX 𝔓 P w)) ?_ ?_
  · rw [galB_coe, AlgHom.comp_apply, specLift_X]; rfl
  · rw [← (specLiftX_spec 𝔓 P w).2]
    exact Ideal.Quotient.eq.mpr (hσ _)

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenFld =====
section

/-!
# S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`

* `chainSep j' i η : Ω_{j' η} ≃ Ω_{i η}` with `chainGal_apply` (`chainGal σ = chainSep ∘ σ ∘ chainSep⁻¹`, rfl);
  `trSep`, `trGal_apply` (the same at arbitrary points);
* on `P¹` (`j : Spec A ⟶ P¹` open, `s : P¹`): `sepP1 j s`, `thetaP1_apply`; `phiP1 j s : Ω_genS(A¹) ≃ Ω_{η, A}`
  (`SpInv.sepE` then `sepP1`) with **`thetaP1_conj`** (`θ_s σ = Φ ∘ conj σ ∘ Φ⁻¹`);
* `phiP1_mem_bot`: `Φ(k[X]) ⊆ κ(η_A)` (fixed by `Gal(Ω/κ(η))`, infinite Galois theory), hence the **base map**
  `iotaP1 j s : k[X] →+* κ(η_A)` with **`iotaP1_spec`**: `algebraMap κ Ω (ι a) = Φ (algebraMap k[X] Ω_genS a)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.GenFld

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GenTr

universe u

section Chain

end Chain

section Tr

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

/-- `chainSep` moved to arbitrary points: the field isomorphism behind `trGal`. -/
def trSep (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) : SeparableClosure ((Spec (CommRingCat.of A0)).residueField x0) ≃+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField x1) := by
  subst h0 h1
  exact chainSep j' i η

end Tr

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)

/-- The field isomorphism `Ω_{η, A¹} ≃ Ω_{η, A}` behind `thetaP1 j s`. -/
def sepP1 : SeparableClosure (GenBr.genField (Polynomial k)) ≃+* SeparableClosure (GenBr.genField A) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  trSep (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j)
    (genEta (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))
    (genEta_fst (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))
    (genEta_snd (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))

/-- `Φ : Ω_genS(A¹) ≃ Ω_{η, A}`: `sepE` (SpInv) followed by `sepP1`. -/
def phiP1 : (genS (Polynomial k)).Ω ≃+* SeparableClosure (GenBr.genField A) :=
  (sepE (Polynomial k)).symm.trans (sepP1 j s)

/-- `Φ ∘ algebraMap : k[X] → Ω_{η, A}`. -/
def iotaF : Polynomial k →+* SeparableClosure (GenBr.genField A) :=
  (phiP1 j s : (genS (Polynomial k)).Ω →+* SeparableClosure (GenBr.genField A)).comp
    (algebraMap (Polynomial k) (genS (Polynomial k)).Ω)

end P1

end RamanujanPetersson.EtCompact.GenFld

end

end

-- ===== S4.Def_RP_EtCompact_Inert =====
section

/-!
# S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`

Generic part (any `k[X]`-algebra structures on `κ(η_A)`, `K`, `K_U`, `Ω_η` with `Φ` `k[X]`-linear, `hΦ`):
`phiA`, `phiB` (`Φ` on integral closures), `PPq = Φ(𝔓)` (prime), **`stab_iff`** (`σ ∈ II ↔ θ_s σ • 𝔓' = 𝔓'`),
`PPq_res` (`B/𝔓'` is the image of `k[X]`), `chartPrime = 𝔓' ∩ proChart A K k[X]` and **`map_II_eq`**
(`genToPi1 (θ_s (II)) = I(P_s)`, via `InGal.toPi1_mem_inertia` and `InGal.exists_lift_stab`).
`invH_genToPi1`: `Gal`-invariants are `fibRep`-invariants of the image.
On `P¹` with the base map `iotaP1 j s`: **`inertP1 K j s : Subgroup (Pi1 A K)`**, `map_II_eq_inertP1`, and
**`stalkEquivInert K j G hG s hs : (j_* G)_s̄ ≃ₗ[Λ] invH (fibRep A K G hG) (inertP1 K j s)`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.Inert

open scoped Pointwise

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

section Gen

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)

/-- `Φ` as a `k[X]`-algebra isomorphism. -/
def phiA : (genS (Polynomial k)).Ω ≃ₐ[Polynomial k] SeparableClosure (GenBr.genField A) :=
  AlgEquiv.ofRingEquiv (f := phiP1 j s) hΦ

/-- `Φ` on the integral closures of `k[X]`. -/
def phiB : integralClosure (Polynomial k) (genS (Polynomial k)).Ω ≃ₐ[Polynomial k]
    integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A)) :=
  (phiA j s hΦ).mapIntegralClosure

/-- The prime `𝔓' = Φ(𝔓)` of `integralClosure k[X] Ω_η` over `s`. -/
def PPq : Ideal (integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A))) :=
  (PP (Polynomial k) (p1Pt k s)).comap (phiB j s hΦ).symm

instance PPq_isPrime : (PPq j s hΦ).IsPrime := by
  unfold PPq
  infer_instance

theorem mem_PPq (b : integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A))) :
    b ∈ PPq j s hΦ ↔ (phiB j s hΦ).symm b ∈ PP (Polynomial k) (p1Pt k s) := Iff.rfl

/-- `B/𝔓'` is the image of `k[X]` (from `PP_res`). -/
theorem PPq_res (hs : IsClosed ({s} : Set (P1 k)))
    (b : integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A))) :
    ∃ a : Polynomial k, b - algebraMap (Polynomial k) _ a ∈ PPq j s hΦ := by
  obtain ⟨a, ha⟩ := PP_res k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) ((phiB j s hΦ).symm b)
  refine ⟨a, ?_⟩
  rw [mem_PPq, map_sub, AlgEquiv.commutes]
  exact ha

end Gen

section Rep

variable {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

/-- Invariants under `H ≤ Gal(η̄)` are invariants of the fibre representation under its image in `π₁`. -/
theorem invH_genToPi1 (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
    (H : Subgroup (Gal (GenBr.genPt A))) :
    invH (galRep Λ G (GenBr.genPt A)) H = invH (EssSurj.fibRep A K G hG) (H.map (GenBr.genToPi1 A K)) := by
  ext v
  rw [mem_invH, mem_invH]
  constructor
  · rintro hv _ ⟨σ, hσ, rfl⟩
    rw [EssSurj.fibRep_genToPi1]
    exact hv σ hσ
  · intro hv σ hσ
    rw [← EssSurj.fibRep_genToPi1 A K G hG σ]
    exact hv _ ⟨σ, hσ, rfl⟩

end Rep

section P1

end P1

end RamanujanPetersson.EtCompact.Inert

end

end

-- ===== S4.Def_RP_JacLaw_Span =====
section

/-!
# S4-JacLaw, file O1: `Sym^g(B)` is spanned by norms (polarization over an infinite field)

For an infinite field `k` and any commutative `k`-algebra `B`, the symmetric tensors
`SymRing k B g ⊆ ⨂^g B` are the `k`-span of the norms `N(w) = ∏_l w_l = w ⊗ ... ⊗ w`.
Proof: a functional `ℓ` killing every `w ⊗ ... ⊗ w` gives, for `w = Σ_j x_j b_j`, a polynomial identity in
the `x_j`; over an infinite field all its coefficients vanish, i.e. `ℓ` kills every orbit sum of basis
tensors; a symmetric tensor is a combination of orbit sums.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym

section Span

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {g : ℕ}

/-- Polarization: a permutation-invariant tensor is a combination of `w ⊗ ... ⊗ w`. -/
theorem mem_span_tprod_of_fixed [Infinite k] (t : XPow k B g)
    (ht : ∀ σ : Equiv.Perm (Fin g), permHom σ t = t) :
    t ∈ Submodule.span k (Set.range fun w : B => PiTensorProduct.tprod k (fun _ : Fin g => w)) := by
  classical
  set W := Submodule.span k (Set.range fun w : B => PiTensorProduct.tprod k (fun _ : Fin g => w))
  by_contra hnot
  obtain ⟨ℓ, hℓt, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hℓW : ∀ w : B, ℓ (PiTensorProduct.tprod k (fun _ : Fin g => w)) = 0 := by
    intro w
    have h1 : ℓ (PiTensorProduct.tprod k (fun _ : Fin g => w)) ∈ W.map ℓ :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨w, rfl⟩)
    rwa [hW, Submodule.mem_bot] at h1
  set b := Module.Basis.ofVectorSpace k B
  set bT := Basis.piTensorProduct (fun _ : Fin g => b)
  set c := bT.repr t
  set J := c.support.biUnion (fun f => Finset.univ.image f)
  set F := Fintype.piFinset (fun _ : Fin g => J)
  have hsF : c.support ⊆ F := by
    intro f hf
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  set κ : (Fin g → Module.Basis.ofVectorSpaceIndex k B) → (Module.Basis.ofVectorSpaceIndex k B →₀ ℕ) :=
    fun f => ∑ i, Finsupp.single (f i) 1
  set P : MvPolynomial (Module.Basis.ofVectorSpaceIndex k B) k :=
    ∑ f ∈ F, MvPolynomial.C (ℓ (bT f)) * ∏ i, MvPolynomial.X (f i)
  have hP : P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    have hw := hℓW (∑ j ∈ J, x j • b j)
    rw [MultilinearMap.map_sum_finset (PiTensorProduct.tprod k) (fun _ j => x j • b j)
      (fun _ : Fin g => J)] at hw
    simp only [MultilinearMap.map_smul_univ, map_sum, map_smul, smul_eq_mul] at hw
    rw [← hw]
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [mul_comm]
    simp only [bT, Basis.piTensorProduct_apply]
  have hcoeff : ∀ f0, ∑ f ∈ F.filter (fun f => κ f = κ f0), ℓ (bT f) = 0 := by
    intro f0
    have h0 := congrArg (MvPolynomial.coeff (κ f0)) hP
    rw [MvPolynomial.coeff_zero] at h0
    rw [← h0, Finset.sum_filter]
    simp only [P, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hm : (∏ i, MvPolynomial.X (f i) : MvPolynomial (Module.Basis.ofVectorSpaceIndex k B) k) =
        MvPolynomial.monomial (κ f) 1 := (MvPolynomial.monomial_sum_one _ _).symm
    rw [hm, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  have hinv : ∀ f f0, κ f = κ f0 → c f = c f0 := by
    intro f f0 hff
    obtain ⟨σ, hσ⟩ := exists_perm_of_mset_eq f0 f (mset_eq_of_sum_single_eq f0 f hff.symm)
    rw [hσ]
    show bT.repr t (f0 ∘ σ) = bT.repr t f0
    rw [← repr_permHom, ht]
  apply hℓt
  have ht' : ℓ t = ∑ f ∈ F, c f * ℓ (bT f) := by
    conv_lhs => rw [← bT.linearCombination_repr t]
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    simp only [map_smul, smul_eq_mul]
    rw [Finsupp.sum]
    exact Finset.sum_subset hsF fun f _ hf => by
      rw [Finsupp.notMem_support_iff.mp hf, zero_mul]
  rw [ht', ← Finset.sum_fiberwise_of_maps_to (g := κ) (t := F.image κ)
    (fun f hf => Finset.mem_image_of_mem κ hf)]
  refine Finset.sum_eq_zero fun e he => ?_
  obtain ⟨f0, -, rfl⟩ := Finset.mem_image.mp he
  rw [Finset.sum_congr rfl fun f hf => by rw [hinv f f0 (Finset.mem_filter.mp hf).2], ← Finset.mul_sum,
    hcoeff f0, mul_zero]

end Span

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacAlg_Norm =====
section

/-!
# Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)

For `D : DegreeData π g p`, `P_π = D.charPoly` (`P_π(n) = deg(n - π)`).
* `charPoly_monic`, `charPoly_natDegree`: `P_π` is monic of degree `2g`. Proof: for `a = 2^(2g)` the pencil
  `b ↦ deg(a - bX)` is a polynomial of degree `≤ 2g` which equals `Σ_k p_k a^k b^(2g-k)` at the `2g+1`
  divisors `b = 2^j` of `a`; at `b = 0` it gives `a^(2g) = p_(2g) a^(2g)`.
* `deg_eq_prod_roots`: over any algebraically closed field `K` of characteristic `0`,
  `deg F = ∏_{a ∈ roots P_π} F(a)` for every `F ∈ ℤ[X]` (Milne Lemma 10.22, without multivariable
  polynomial functions: induction on `deg F` with the pencil `s ↦ deg(F - F(s))`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial Finset

namespace DegreeData

variable {A : Type*} [AddCommGroup A] {π : Module.End ℤ A} {g p : ℕ} (D : DegreeData π g p)

theorem charPoly_natDegree : D.charPoly.natDegree = 2 * g :=
  le_antisymm D.charPoly_natDegree_le
    (le_natDegree_of_ne_zero (by rw [D.charPoly_coeff_top]; exact one_ne_zero))

theorem charPoly_monic : D.charPoly.Monic := by
  rw [Monic, leadingCoeff, D.charPoly_natDegree, D.charPoly_coeff_top]

section Roots

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem charPoly_map_eval (x : K) :
    (D.charPoly.map (algebraMap ℚ K)).eval x =
      ((D.charPoly.map (algebraMap ℚ K)).roots.map fun a => x - a).prod := by
  have hm : (D.charPoly.map (algebraMap ℚ K)).Monic := D.charPoly_monic.map _
  have hc : Multiset.card (D.charPoly.map (algebraMap ℚ K)).roots =
      (D.charPoly.map (algebraMap ℚ K)).natDegree := IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc]
  rw [eval_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  simp

theorem card_roots_charPoly : Multiset.card (D.charPoly.map (algebraMap ℚ K)).roots = 2 * g := by
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map, D.charPoly_natDegree]

/-- Milne Lemma 10.22 for `ℤ[π]`: `deg F = ∏_{a ∈ roots P_π} F(a)` in any algebraically closed `K ⊇ ℚ`. -/
theorem deg_eq_prod_roots (F : ℤ[X]) :
    (D.deg F : K) = ((D.charPoly.map (algebraMap ℚ K)).roots.map
      fun a => (F.map (Int.castRingHom K)).eval a).prod := by
  induction hd : F.natDegree using Nat.strong_induction_on generalizing F with
  | _ d IH =>
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · rw [h0] at hd
    rw [eq_C_of_natDegree_eq_zero hd]
    have h := D.deg_C_mul (F.coeff 0) 1
    rw [mul_one, D.deg_one, mul_one] at h
    rw [h, natAbs_pow_cast]
    simp only [Polynomial.map_C, eval_C, Multiset.map_const', Multiset.prod_replicate,
      D.card_roots_charPoly, Int.coe_castRingHom]
  · have hinj : Function.Injective (Int.castRingHom K) := Int.cast_injective
    set FK := F.map (Int.castRingHom K) with hFK
    set PK := D.charPoly.map (algebraMap ℚ K) with hPK
    set R := D.polyOf 1 F with hR
    have key : ∀ s : ℤ, (R.map (algebraMap ℚ K)).eval (((-(F.eval s) : ℤ)) : K) =
        (PK.roots.map fun a => FK.eval (s : K) - FK.eval a).prod := by
      intro s
      set G := (F - C (F.eval s)) /ₘ (X - C s) with hGdef
      have hG : (X - C s) * G = F - C (F.eval s) :=
        mul_divByMonic_eq_iff_isRoot.mpr (by simp [IsRoot])
      have hGdeg : G.natDegree < d := by
        rw [hGdef, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_sub_C, natDegree_X_sub_C, hd]
        omega
      have IHG := IH _ hGdeg G rfl
      have h1 : (D.deg (F - C (F.eval s)) : ℚ) = R.eval ((-(F.eval s) : ℤ) : ℚ) := by
        rw [hR, polyOf_eval, zsmul_one, Int.cast_neg, sub_eq_add_neg, add_comm, eq_intCast C]
      have hneg : -(X - C s) = ((s : ℤ[X]) - X) := by rw [eq_intCast C]; ring
      have h2 : D.deg (F - C (F.eval s)) = D.deg ((s : ℤ[X]) - X) * D.deg G := by
        rw [← hG, D.deg_mul, ← hneg, D.deg_neg]
      have h3 : (D.deg ((s : ℤ[X]) - X) : K) = PK.eval (s : K) := by
        rw [hPK, eval_map_algebraMap_intCast, charPoly_eval, map_natCast]
      have hGa : ∀ a : K, (s - a) * (G.map (Int.castRingHom K)).eval a = FK.eval (s : K) - FK.eval a := by
        intro a
        have := congrArg (fun P : ℤ[X] => (P.map (Int.castRingHom K)).eval a) hG
        simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, eval_mul, eval_sub, eval_X,
          eval_C] at this
        rw [hFK, eval_map_intCast]
        simp only [eq_intCast] at this ⊢
        linear_combination -this
      rw [eval_map_algebraMap_intCast, ← h1, map_natCast, h2, Nat.cast_mul, h3, IHG, charPoly_map_eval,
        ← Multiset.prod_map_mul]
      congr 1
      exact Multiset.map_congr rfl fun a _ => hGa a
    have hpoly : (R.map (algebraMap ℚ K)).comp (-FK) =
        (PK.roots.map fun a => FK - C (FK.eval a)).prod := by
      apply eq_of_infinite_eval_eq
      apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Int.cast_injective (α := K)))
      rintro _ ⟨s, rfl⟩
      simp only [Set.mem_setOf_eq, eval_comp, eval_neg, eval_multiset_prod, Multiset.map_map,
        Function.comp_def, eval_sub, eval_C]
      rw [hFK, eval_map_intCast, ← Int.cast_neg, key s, eval_map_intCast]
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root FK (by
      rw [hFK, degree_map_eq_of_injective hinj, degree_eq_natDegree (by rintro rfl; simp at hd; omega), hd]
      exact_mod_cast hpos.ne')
    have hc' := congrArg (eval c) hpoly
    simp only [eval_comp, eval_neg, hc.eq_zero, neg_zero, eval_multiset_prod, Multiset.map_map,
      Function.comp_def, eval_sub, eval_C, zero_sub] at hc'
    rw [show (PK.roots.map fun x => -eval x FK) = (PK.roots.map fun x => eval x FK).map Neg.neg by
      rw [Multiset.map_map]; rfl, Multiset.prod_map_neg, Multiset.card_map, D.card_roots_charPoly, pow_mul,
      neg_one_sq, one_pow, one_mul] at hc'
    rw [← hc', show (0 : K) = ((0 : ℤ) : K) by simp, eval_map_algebraMap_intCast, hR, polyOf_eval,
      zero_smul, zero_add, map_natCast]

end Roots

end DegreeData

end RamanujanPetersson.JacAlg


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

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- A5: `deg(1 - π^m) = ∏_j (1 - a_j^m)` over the roots `a_j` of `P_π` in `K`. -/
theorem deg_one_sub_X_pow (m : ℕ) :
    (D.deg (1 - X ^ m) : K) =
      ((D.charPoly.map (algebraMap ℚ K)).roots.map fun a => 1 - a ^ m).prod := by
  rw [D.deg_eq_prod_roots]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  simp

/-- `deg π = ∏_j a_j`. -/
theorem deg_X_eq_prod_roots :
    (D.deg X : K) = (D.charPoly.map (algebraMap ℚ K)).roots.prod := by
  rw [D.deg_eq_prod_roots]
  congr 1
  conv_rhs => rw [← Multiset.map_id (D.charPoly.map (algebraMap ℚ K)).roots]
  apply Multiset.map_congr rfl
  intro a _
  simp

/-- If `π` is injective, `0` is not a root of `P_π`. -/
theorem zero_not_mem_roots (hπ : Function.Injective π) :
    (0 : K) ∉ (D.charPoly.map (algebraMap ℚ K)).roots := by
  intro h0
  have h := D.deg_X_eq_prod_roots (K := K)
  rw [Multiset.prod_eq_zero h0, Nat.cast_eq_zero] at h
  exact D.deg_X_ne_zero hπ h

end Roots

end DegreeData

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_JacAlg_Charpoly =====
section

/-!
# Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)

* C1 `norm_resultant_eq_of_int`, `norm_resultant_eq_of_int_rat`: for monic `P, Q` over `ℤ_l`, equal norms
  `‖Res(P, F)‖ = ‖Res(Q, F)‖` for all integer `F` with `p ∤ F(0)` (`p ≠ l` prime) extend to all `G` over `ℤ_l`
  (approximation mod `l^K`) and then over `ℚ_l` (clearing denominators; the degrees agree via `F = l`).
* C2 `charpoly_eq_of_norm_det`: if `‖Res(P₀, F)‖_l = ‖det F(M)‖_l` for those `F`, then `charpoly M = P₀`.
  `DegreeData.deg_eq_resultant`: `deg F = Res(P₀, F)` when `P_π = P₀` (Milne 10.22).
  `DegreeData.charpoly_eq`: `‖deg F‖_l = ‖det F(M)‖_l` for `p ∤ F(0)` gives `charpoly(M) = P_π` (Milne 10.20),
  and `DegreeData.finrank_eq`: the rank is `2g`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial

variable {l : ℕ} [hl : Fact l.Prime]

namespace DegreeData

variable {A : Type*} [AddCommGroup A] {π : Module.End ℤ A} {g p : ℕ} (D : DegreeData π g p)

/-- Milne 10.22 in resultant form: `deg F = Res(P₀, F)` when `P_π = P₀ ∈ ℤ[X]`. -/
theorem deg_eq_resultant {P0 : ℤ[X]} (hP0 : D.charPoly = P0.map (Int.castRingHom ℚ)) (F : ℤ[X]) :
    (D.deg F : ℤ) = resultant P0 F := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := (Int.castRingHom ℂ).injective_int
  have hmono : P0.Monic := monic_of_injective (Int.castRingHom ℚ).injective_int (hP0 ▸ D.charPoly_monic)
  have hmap : D.charPoly.map (algebraMap ℚ ℂ) = P0.map (Int.castRingHom ℂ) := by
    rw [hP0, Polynomial.map_map]
    congr 1
  have h1 := D.deg_eq_prod_roots (K := ℂ) F
  rw [hmap] at h1
  have h2 := resultant_eq_prod_eval (P0.map (Int.castRingHom ℂ)) (F.map (Int.castRingHom ℂ)) F.natDegree
    natDegree_map_le (IsAlgClosed.splits _)
  rw [(hmono.map _).leadingCoeff, one_pow, one_mul, natDegree_map_eq_of_injective hinj,
    resultant_map_map] at h2
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_natCast]
  exact h1.trans (h2.symm.trans (eq_intCast _ _))

end DegreeData

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_CoreB_Pert =====
section

/-!
# Core B, O7: `charpoly(M) = P₀` from the norm identity for `deg F ≠ 0` only

`DegreeData.charpoly_eq` asks for `‖deg F‖_l = ‖det F(M)‖_l` for every `F` with `p ∤ F(0)`. When `deg F = 0`
(so `Res(P₀, F) = 0`) we perturb: `F + C (l^K p k)` keeps `p ∤ F(0)`, has `deg ≠ 0` for some `k` (a monic polynomial
in `c` has finitely many roots), and moves both resultants by at most `l^-K`; hence `det F(M) = 0`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg

variable {l : ℕ} [hl : Fact l.Prime]

variable {A : Type*} [AddCommGroup A] {π : Module.End ℤ A} {g p : ℕ}

omit hl in
/-- Some `F + C (a k)` has nonzero degree (`a ≠ 0`). -/
theorem exists_deg_add_ne (D : DegreeData π g p) (F : ℤ[X]) (a : ℤ) (ha : a ≠ 0) :
    ∃ k : ℕ, D.deg (F + C (a * k)) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set R : ℂ[X] := ((D.charPoly.map (algebraMap ℚ ℂ)).roots.map
    fun z => X + C ((F.map (Int.castRingHom ℂ)).eval z)).prod with hR_def
  have hR : R.Monic := monic_multiset_prod_of_monic _ _ fun z _ => monic_X_add_C _
  have hroot : ∀ k : ℕ, R.IsRoot ((a * k : ℤ) : ℂ) := by
    intro k
    have h := D.deg_eq_prod_roots (K := ℂ) (F + C (a * k))
    rw [hcon k, Nat.cast_zero] at h
    rw [Polynomial.IsRoot.def, hR_def, eval_multiset_prod, Multiset.map_map, h]
    congr 1
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp_apply, eval_add, eval_X, eval_C, Polynomial.map_add, eq_intCast]
    rw [Polynomial.map_intCast, Polynomial.eval_intCast]
    exact add_comm _ _
  apply hR.ne_zero
  refine eq_zero_of_infinite_isRoot R
    (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((a * k : ℤ) : ℂ)) ?_ hroot)
  intro k1 k2 h
  have h' : ((a * k1 : ℤ) : ℂ) = ((a * k2 : ℤ) : ℂ) := h
  exact_mod_cast mul_left_cancel₀ ha (Int.cast_injective h')

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_PerfectCx_CxAlg =====
section

/-!
# S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module

* `repPi`: the pointwise representation on a dependent product; `isProj_prod`, `isProj_pi`;
* `coinvProd`, `coinvPi`: `((P × Q) ⊗ M)_G ≃ (P ⊗ M)_G × (Q ⊗ M)_G` and the same for finite products;
* `rRep`: `Gf` acting on `k[Gf]` by right multiplication by `h⁻¹`; `isProj_rRep`; balancedness `mk_mul_tmul`;
  `coinvA : (k[Gf] ⊗ M)_{Gf} ≃ M`, `⟦a ⊗ m⟧ ↦ a · m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open MonoidAlgebra TensorProduct HattoriStallings Representation

noncomputable section

section Gen

variable {k : Type} [CommRing k] {Gf : Type} [Group Gf]

variable {M : Type} [AddCommGroup M] [Module k M] (τ : Representation k Gf M)

section Prod

end Prod

section Pi

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (σ : ∀ i, Representation k Gf (V i))

/-- The `i`-th projection as an intertwining map. -/
def projI (i : ι) : IntertwiningMap (repPi σ) (σ i) :=
  ⟨LinearMap.proj i, fun _ => LinearMap.ext fun _ => rfl⟩

theorem projI_apply (i : ι) (f : ∀ i, V i) : projI σ i f = f i := rfl

/-- Forward map of `coinvPi`. -/
def piFwd : Coinvariants ((repPi σ).tprod τ) →ₗ[k] ∀ i, Coinvariants ((σ i).tprod τ) :=
  LinearMap.pi fun i => Coinvariants.map _ _ ((projI σ i).rTensor τ)

theorem piFwd_mk (x : ∀ i, V i) (m : M) (j : ι) :
    piFwd τ σ (Coinvariants.mk _ (x ⊗ₜ m)) j = Coinvariants.mk _ (x j ⊗ₜ m) := rfl

end Pi

end Gen

section Right

end Right

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_GlobVal =====
section

/-!
# S4-Swan (K2), part 16: the valuation condition for subgroups of an inertia group

For `S / R` finite Dedekind with Galois group `G`, `Q` a height-one prime of `S` with finite residue field, and
`H ≤ Q.inertia G`, every nonzero `H`-fixed `x ∈ L = Frac S` has `v_Q(x) ∈ |H| ℤ`
(`exists_adicAdd_fixed_eq`): write `x = c1 / c2` with `c_i ∈ S^H` (`exists_fixed_mul_eq`), and use that
`S^H` is Dedekind (`isDedekindDomain_fixed`) with `e(Q | Q ∩ S^H) = |Q.inertia H| = |H|` (`GlobE`).
For the local data `inertiaLocData` this is the `val` condition of `QData` and of `Tower`
(`inertiaLocData_val`), and the norm of the uniformizer is quotient data (`inertiaQData`).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.Swan

namespace LocData

end LocData

section Val

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S]
  {G : Type*} [Group G] [MulSemiringAction G S] [IsGaloisGroup G R S] [Finite G]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (Q : HeightOneSpectrum S) [Finite (S ⧸ Q.asIdeal)]

include R hc in
/-- For `H ≤ Q.inertia G`, `v_Q(x) ∈ |H| ℤ` for every nonzero `H`-fixed `x ∈ L`. -/
theorem exists_adicAdd_fixed_eq (H : Subgroup G) (hH : H ≤ Q.asIdeal.inertia G) (x : L)
    (hx : ∀ h ∈ H, h • x = x) (hx0 : x ≠ 0) :
    ∃ k : ℤ, adicAdd Q x = (((Nat.card H : ℤ) * k : ℤ) : WithTop ℤ) := by
  obtain ⟨c1, c2, h1, h2, hc2, hx12⟩ := exists_fixed_mul_eq hc H x hx
  let A := FixedPoints.subalgebra R S H
  haveI : IsDedekindDomain A := isDedekindDomain_fixed H
  haveI : Module.Finite A S := finite_fixed H
  have hI : Nat.card (Q.asIdeal.inertia H) = Nat.card H := by
    have : Q.asIdeal.inertia H = ⊤ := by
      ext σ
      simp only [Subgroup.mem_top, iff_true]
      exact hH σ.2
    rw [this, Subgroup.card_top]
  have hinj := IsFractionRing.injective S L
  have hc1 : c1 ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx12
    exact hx0 ((mul_eq_zero.1 hx12).resolve_right ((map_ne_zero_iff _ hinj).2 hc2))
  let a1 : A := ⟨c1, (mem_fixedSubalgebra_iff H c1).2 fun h => h1 h h.2⟩
  let a2 : A := ⟨c2, (mem_fixedSubalgebra_iff H c2).2 fun h => h2 h h.2⟩
  obtain ⟨k1, hk1⟩ := exists_adicAdd_algebraMap_eq (L := L) H Q a1
    (fun h => hc1 (congrArg Subtype.val h))
  obtain ⟨k2, hk2⟩ := exists_adicAdd_algebraMap_eq (L := L) H Q a2
    (fun h => hc2 (congrArg Subtype.val h))
  rw [hI] at hk1 hk2
  change adicAdd Q (algebraMap S L c1) = _ at hk1
  change adicAdd Q (algebraMap S L c2) = _ at hk2
  have hv := congrArg (adicAdd Q) hx12
  rw [AddValuation.map_mul, hk1, hk2] at hv
  obtain ⟨t, ht⟩ : ∃ t : ℤ, adicAdd Q x = t := by
    induction h : adicAdd Q x with
    | top => exact absurd ((AddValuation.top_iff _).1 h) hx0
    | coe t => exact ⟨t, rfl⟩
  rw [ht, ← WithTop.coe_add, WithTop.coe_inj] at hv
  refine ⟨k1 - k2, ?_⟩
  rw [ht, WithTop.coe_inj]
  linarith [mul_sub (Nat.card H : ℤ) k1 k2]

end Val

end RamanujanPetersson.Swan

end

end

-- ===== S4.Def_RP_TameInertia_Count =====
section

/-!
# Tame inertia, part Count: the inertia orbit of an `N`-th root of the small root is full (S4-PD item (2), T8 count)

Let `S / R` be a finite Galois extension of Dedekind domains with group `G`, `P` a prime of `S` with finite residue
field, `F = a ∈ K = Frac R` a pole of order `c` at `P ∩ R` with `gcd(c, N) = 1`, `w` the unique root of
`X^(p+1) - F X + 1` with `v_P(w) < 1`, and `z^N = w`. Then `v_P(w) = |I| c` (`adicAdd_small_root`), while `v_P(z)`
is divisible by the order of the stabilizer `H` of `z` in `I = I(P)` (Swan `exists_adicAdd_fixed_eq`), so
`N |H| k = |I| c = |I : H| |H| c`, hence `N ∣ |I z|`; the orbit lies in the `N`-th roots of `w`, so it is all of them:
`∃ τ ∈ I, τ z = ζ z` for every `ζ` with `ζ^N = 1` (`exists_inertia_smul_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain WithZero

namespace RamanujanPetersson
namespace TameInertia

open Swan

noncomputable section

section Small

end Small

section Count

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  {G : Type*} [Group G] [MulSemiringAction G S] [IsGaloisGroup G R S] [Finite G]
  {K L : Type*} [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
  [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (P : HeightOneSpectrum S) [Finite (S ⧸ P.asIdeal)]

include R hc in
/-- **T8 count.** The inertia orbit of an `N`-th root `z` of the small root `w` contains `ζ z` for every
`N`-th root of unity `ζ`, when the pole order `c` of `a` at `P ∩ R` is prime to `N`. -/
theorem exists_inertia_smul_eq {p : ℕ} (hp : 0 < p) {N : ℕ} (hN : 0 < N) {a : K} {c : ℕ}
    (hcN : Nat.Coprime c N) (ha : adicAdd (P.under R) a = ((-(c : ℤ) : ℤ) : WithTop ℤ))
    (hF : 1 < P.valuation L (algebraMap K L a)) (hs : (trin p (algebraMap K L a)).Splits)
    (hfix : ∀ σ : G, σ • algebraMap K L a = algebraMap K L a)
    {w z ζ : L} (hw : (trin p (algebraMap K L a)).IsRoot w) (hwv : P.valuation L w < 1)
    (hz : z ^ N = w) (hζ : ζ ^ N = 1) :
    ∃ τ ∈ P.asIdeal.inertia G, τ • z = ζ * z := by
  classical
  have hw0 : w ≠ 0 := by
    rintro rfl
    have hw' := (trin_isRoot_iff p _ _).1 hw
    simp at hw'
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hz
    exact hw0 hz.symm
  -- the stabilizer of `z` in the inertia group
  set I := P.asIdeal.inertia G with hIdef
  let St : Subgroup I := MulAction.stabilizer I z
  let H : Subgroup G := St.map I.subtype
  have hH : H ≤ I := Subgroup.map_subtype_le _
  have hzH : ∀ h ∈ H, h • z = z := by
    rintro _ ⟨h, hh, rfl⟩
    exact hh
  have hHSt : Nat.card H = Nat.card St := Subgroup.card_map_of_injective (Subgroup.subtype_injective _)
  have hcard : Nat.card St * (MulAction.orbit I z).ncard = Nat.card I := by
    rw [← MulAction.index_stabilizer]
    exact Subgroup.card_mul_index St
  -- valuations
  obtain ⟨k, hk⟩ := exists_adicAdd_fixed_eq (R := R) hc P H hH z hzH hz0
  have hFv := adicAdd_algebraMap_eq (A := R) (L := L) G P a (-(c : ℤ)) ha
  have h1 : adicAdd P w = (((N : ℤ) * ((Nat.card H : ℤ) * k) : ℤ) : WithTop ℤ) := by
    rw [← hz, AddValuation.map_pow, hk, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have h2 : adicAdd P w = (((Nat.card I : ℤ) * c : ℤ) : WithTop ℤ) :=
    adicAdd_small_root P hp hF hw hwv _ (by rw [hFv]; congr 1; ring)
  have h3 : (N : ℤ) * ((Nat.card H : ℤ) * k) = (Nat.card I : ℤ) * c := WithTop.coe_inj.1 (h1.symm.trans h2)
  set O := (MulAction.orbit I z).ncard with hOdef
  have hH0 : (Nat.card H : ℤ) ≠ 0 := by
    have : 0 < Nat.card H := Nat.card_pos
    exact_mod_cast this.ne'
  have h4 : (Nat.card H : ℤ) * ((N : ℤ) * k) = (Nat.card H : ℤ) * ((O : ℤ) * c) := by
    rw [← hcard, ← hHSt] at h3
    push_cast at h3
    linear_combination h3
  have h5 := mul_left_cancel₀ hH0 h4
  have h6 : (N : ℤ) ∣ ((O * c : ℕ) : ℤ) := ⟨k, by push_cast; linarith⟩
  have h7 : N ∣ O := Nat.Coprime.dvd_of_dvd_mul_right hcN.symm (Int.natCast_dvd_natCast.1 h6)
  have hOfin : (MulAction.orbit I z).Finite := Set.finite_range _
  have hOpos : 0 < O := (Set.ncard_pos hOfin).2 ⟨z, MulAction.mem_orbit_self z⟩
  have hNO : N ≤ O := Nat.le_of_dvd hOpos h7
  -- the orbit lies in the `N`-th roots of `w`
  by_contra hne
  have hmem : ζ * z ∈ (nthRoots N w).toFinset := by
    rw [Multiset.mem_toFinset, mem_nthRoots hN, mul_pow, hζ, one_mul, hz]
  have hsub : MulAction.orbit I z ⊆ (((nthRoots N w).toFinset.erase (ζ * z) : Finset L) : Set L) := by
    rintro y ⟨τ, rfl⟩
    rw [Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff, Finset.mem_coe, Multiset.mem_toFinset,
      mem_nthRoots hN]
    refine ⟨?_, fun h => hne ⟨τ, τ.2, h⟩⟩
    have hτw : (τ : G) • w = w := fix_small_root hc P hp hF hs τ.2 (hfix τ) hw hwv
    show ((τ : G) • z) ^ N = w
    rw [← smul_pow', hz, hτw]
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hmem] at hle
  have hcardN : (nthRoots N w).toFinset.card ≤ N := (Multiset.toFinset_card_le _).trans (card_nthRoots N w)
  omega

end Count

end

end TameInertia
end RamanujanPetersson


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

omit [IsDedekindDomain A] [Module.Finite A S] [Module.IsTorsionFree A S] in
include hI in
theorem exists_adjoin_sub_mem [Finite (S ⧸ Q.asIdeal)] {ϖ : S} (h1 : ϖ ∈ Q.asIdeal)
    (h2 : ϖ ∉ Q.asIdeal ^ 2) (n : ℕ) (s : S) :
    ∃ m ∈ Algebra.adjoin A {ϖ}, s - m ∈ Q.asIdeal ^ n := by
  induction n with
  | zero => exact ⟨0, Subalgebra.zero_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm, hsm⟩ := ih
    obtain ⟨y, hy⟩ := exists_sub_mul_pow_mem Q h1 h2 hsm
    obtain ⟨a, ha⟩ := exists_algebraMap_sub_mem (A := A) Q hI y
    have hϖm : ϖ ∈ Algebra.adjoin A {ϖ} := Algebra.self_mem_adjoin_singleton A ϖ
    refine ⟨m + algebraMap A S a * ϖ ^ n, Subalgebra.add_mem _ hm (Subalgebra.mul_mem _
      (Subalgebra.algebraMap_mem _ a) (Subalgebra.pow_mem _ hϖm n)), ?_⟩
    have e : s - (m + algebraMap A S a * ϖ ^ n) =
        (s - m - y * ϖ ^ n) + (y - algebraMap A S a) * ϖ ^ n := by ring
    rw [e]
    refine Ideal.add_mem _ hy ?_
    have := Ideal.mul_mem_mul ha (Ideal.pow_mem_pow h1 n)
    rwa [← pow_succ'] at this

include hI in
/-- The conductor of `A[ϖ]` in `S` is prime to `Q` (Nakayama over `Q ∩ A`). -/
theorem exists_mem_conductor_not_mem [Finite (S ⧸ Q.asIdeal)] {ϖ : S} (h1 : ϖ ∈ Q.asIdeal)
    (h2 : ϖ ∉ Q.asIdeal ^ 2) : ∃ t ∈ conductor A ϖ, t ∉ Q.asIdeal := by
  obtain ⟨k, hk⟩ := exists_pow_le_map (A := A) Q hI
  let N : Submodule A S := Subalgebra.toSubmodule (Algebra.adjoin A {ϖ})
  have hfg : (⊤ : Submodule A (S ⧸ N)).FG := Module.Finite.fg_top
  have hle : (⊤ : Submodule A (S ⧸ N)) ≤ (Q.under A).asIdeal • ⊤ := by
    rintro z -
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective N z
    obtain ⟨m, hm, hsm⟩ := exists_adjoin_sub_mem (A := A) Q hI h1 h2 k s
    have hw : s - m ∈ (Q.under A).asIdeal • (⊤ : Submodule A S) := by
      rw [Ideal.smul_top_eq_map]; exact hk hsm
    have e : (Submodule.Quotient.mk s : S ⧸ N) = N.mkQ (s - m) := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.eq, sub_sub_cancel]
      exact hm
    rw [e]
    have := Submodule.mem_map_of_mem (f := N.mkQ) hw
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this
  obtain ⟨r, hr1, hr⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ ⊤ hfg hle
  refine ⟨algebraMap A S r, mem_conductor_iff.2 fun b => ?_, fun hr' => ?_⟩
  · have := hr (Submodule.Quotient.mk b) Submodule.mem_top
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def] at this
    exact this
  · have hr2 : r ∈ (Q.under A).asIdeal := hr'
    exact (Q.under A).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem hr2 hr1))

end Tot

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

variable (Q : HeightOneSpectrum S) (hI : ∀ σ : G, σ ∈ Q.asIdeal.inertia G)

include hI in
/-- **Hilbert's different formula, totally ramified case**: for a uniformizer `ϖ` of `Q`,
`v_Q(𝔇_{S/A}) = ∑_{σ ≠ 1} v_Q(ϖ - σ ϖ)`. -/
theorem ordI_differentIdeal_of_totally [Finite (S ⧸ Q.asIdeal)] {ϖ : S} (h1 : ϖ ∈ Q.asIdeal)
    (h2 : ϖ ∉ Q.asIdeal ^ 2) :
    ordI Q (differentIdeal A S) =
      ∑ σ ∈ Finset.univ.erase (1 : G), ordI Q (Ideal.span {ϖ - σ • ϖ}) := by
  obtain ⟨t, ht, htQ⟩ := exists_mem_conductor_not_mem (A := A) Q hI h1 h2
  have ht0 : t ≠ 0 := fun h => htQ (h ▸ Q.asIdeal.zero_mem)
  have hst : ∀ σ : G, σ • ϖ = ϖ → σ = 1 := fun σ hσ => eq_one_of_smul_eq ht ht0 σ hσ
  have := isSeparable_frac A S G
  have : FiniteDimensional (FractionRing A) (FractionRing S) := .of_isLocalization A S A⁰
  have : IsIntegralClosure S A (FractionRing S) :=
    IsIntegralClosure.of_isIntegrallyClosed S A (FractionRing S)
  have hcd := conductor_mul_differentIdeal A (FractionRing A) (FractionRing S) ϖ (adjoin_eq_top hst)
  rw [aeval_derivative_minpoly hst] at hcd
  have hne : ∀ σ ∈ Finset.univ.erase (1 : G), ϖ - σ • ϖ ≠ 0 := by
    intro σ hσ h
    exact (Finset.mem_erase.1 hσ).1 (hst σ (sub_eq_zero.1 h).symm)
  have hc0 : conductor A ϖ ≠ ⊥ := fun h => ht0 (Ideal.mem_bot.1 (h ▸ ht))
  rw [← ordI_span_prod Q _ _ hne, ← hcd, ordI_mul Q hc0 (differentIdeal_ne_bot (A := A) (B := S)),
    (ordI_eq_zero_iff Q hc0).2 (fun h => htQ (h ht)), zero_add]

end Tot

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_A_Unr =====
section

/-!
# S4-GOS-A, part 5: the inertia ring is unramified

For `S / R` Dedekind with Galois group `G` and `Q` a height-one prime of `S` with finite residue field, the inertia
ring `S ^ (I_Q)` (`inertiaRing R G Q`) is Dedekind and finite over `R` (global instances `fixed_*`), the prime
`Q ∩ S^(I_Q)` has ramification index one over `R` (`ramificationIdx_inertiaRing`), so `Q` does not divide the
extended different of `S^(I_Q) / R` (`not_dvd_map_differentIdeal`).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain
open scoped Classical Pointwise nonZeroDivisors

namespace RamanujanPetersson.GOS

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

section Instances

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {G : Type*} [Group G]
  [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G) [Module.Finite R S]

variable [IsDedekindDomain R] [IsDedekindDomain S]

instance fixed_isDedekindDomain : IsDedekindDomain (FixedPoints.subalgebra R S H) :=
  Swan.isDedekindDomain_fixed H

instance fixed_finite_bot : Module.Finite R (FixedPoints.subalgebra R S H) :=
  have : IsNoetherian R (FixedPoints.subalgebra R S H) :=
    isNoetherian_of_injective (FixedPoints.subalgebra R S H).val.toLinearMap Subtype.val_injective
  Module.IsNoetherian.finite R _

end Instances

section Unr

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G R S]
  (Q : HeightOneSpectrum S) [Finite (S ⧸ Q.asIdeal)]

variable (R G) in
/-- The inertia ring `S ^ (I_Q)`. -/
abbrev inertiaRing : Subalgebra R S := FixedPoints.subalgebra R S (Q.asIdeal.inertia G)

omit [IsDedekindDomain R] [IsDedekindDomain S] [Module.Finite R S] [Module.IsTorsionFree R S] in
attribute [local instance] Ideal.Quotient.field in
theorem finite_residueField {T : Type*} [CommRing T] [Algebra T S] (p : Ideal T) [p.IsMaximal]
    [Q.asIdeal.LiesOver p] : Finite p.ResidueField := by
  have : Finite (T ⧸ p) :=
    Finite.of_injective (algebraMap (T ⧸ p) (S ⧸ Q.asIdeal)) (RingHom.injective _)
  exact Finite.of_surjective _ (Ideal.bijective_algebraMap_quotient_residueField p).2

/-- The prime `Q ∩ S^(I_Q)` has ramification index `1` over `R`. -/
theorem ramificationIdx_inertiaRing :
    (Q.asIdeal.under (inertiaRing R G Q)).ramificationIdx R = 1 := by
  have := Q.isMaximal
  have hQ : Q.asIdeal.LiesOver (Q.asIdeal.under (inertiaRing R G Q)) := ⟨rfl⟩
  have hQR : Q.asIdeal.LiesOver (Q.asIdeal.under R) := ⟨rfl⟩
  have : (Q.asIdeal.under R).IsMaximal := Ideal.IsMaximal.under R Q.asIdeal
  have : (Q.asIdeal.under (inertiaRing R G Q)).IsMaximal :=
    Ideal.IsMaximal.under (inertiaRing R G Q) Q.asIdeal
  have := finite_residueField Q (Q.asIdeal.under R)
  have := finite_residueField Q (Q.asIdeal.under (inertiaRing R G Q))
  have h1 : Q.asIdeal.ramificationIdx R = Nat.card (Q.asIdeal.inertia G) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := G) (Q.asIdeal.under R) Q.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx (Q.asIdeal.under R) Q.asIdeal G]
  have htop : Q.asIdeal.inertia (Q.asIdeal.inertia G) = ⊤ :=
    eq_top_iff.2 fun σ _ => AddSubgroup.coe_mem_inertia.1 σ.2
  have h2 : Q.asIdeal.ramificationIdx (inertiaRing R G Q) = Nat.card (Q.asIdeal.inertia G) := by
    rw [← Subgroup.card_top (G := Q.asIdeal.inertia G), ← htop,
      Ideal.card_inertia_eq_ramificationIdxIn (G := Q.asIdeal.inertia G)
        (Q.asIdeal.under (inertiaRing R G Q)) Q.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx (Q.asIdeal.under (inertiaRing R G Q)) Q.asIdeal
        (Q.asIdeal.inertia G)]
  have h3 := Ideal.ramificationIdx_tower (R := R) (Q.asIdeal.under (inertiaRing R G Q)) Q.asIdeal
  rw [h1, h2] at h3
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (by rw [one_mul]; exact h3.symm)

/-- The inertia ring is unramified at `Q ∩ S^(I_Q)`, so `Q` does not divide the extended different of
`S^(I_Q) / R`. -/
theorem not_dvd_map_differentIdeal :
    ¬ Q.asIdeal ∣ (differentIdeal R (inertiaRing R G Q)).map (algebraMap (inertiaRing R G Q) S) := by
  have := Q.isMaximal
  have := isSeparable_frac R S G
  have : Algebra.IsSeparable (FractionRing R) (FractionRing (inertiaRing R G Q)) :=
    Algebra.isSeparable_tower_bot_of_isSeparable _ _ (FractionRing S)
  have : (Q.asIdeal.under (inertiaRing R G Q)).IsMaximal :=
    Ideal.IsMaximal.under (inertiaRing R G Q) Q.asIdeal
  have : ((Q.asIdeal.under (inertiaRing R G Q)).under R).IsMaximal :=
    Ideal.IsMaximal.under R _
  have : Q.asIdeal.LiesOver ((Q.asIdeal.under (inertiaRing R G Q)).under R) := ⟨rfl⟩
  have := finite_residueField Q ((Q.asIdeal.under (inertiaRing R G Q)).under R)
  have hq : Algebra.IsUnramifiedAt R (Q.asIdeal.under (inertiaRing R G Q)) :=
    Ideal.ramificationIdx_eq_one_iff.1 (ramificationIdx_inertiaRing Q)
  have hnd := (not_dvd_differentIdeal_iff (A := R) (B := inertiaRing R G Q)).2 hq
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
  rwa [Ideal.dvd_iff_le] at hnd

end Unr

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_A_Hilb =====
section

/-!
# S4-GOS-A, part 6: Hilbert's different formula

`S / R` finite torsion-free extension of Dedekind domains with Galois group `G`, `Q` a height-one prime of `S` with
finite residue field and inertia group `I_Q`. The different of `S / R` has the same `Q`-exponent as that of
`S / S^(I_Q)` (part 5: `S^(I_Q)` is unramified at `Q`), and `S / S^(I_Q)` is totally ramified (part 4), so
* `ordI_differentIdeal`: `v_Q(𝔇_{S/R}) = ∑_{σ ∈ I_Q, σ ≠ 1} v_Q(ϖ - σ ϖ)` for any uniformizer `ϖ`;
* `ordI_differentIdeal_eq_sum_ramFn`: `v_Q(𝔇_{S/R}) = ∑_{σ ∈ I_Q, σ ≠ 1} i_Q(σ)` with S4-Swan's ramification
  function of `Swan.inertiaLocData`;
* `ordI_differentIdeal_eq_sum_lower`: `v_Q(𝔇_{S/R}) = ∑_{u ≥ 0} (|G_u| - 1)` (lower numbering).
The subgroup version (`S^H ⊆ S`) is the case `R := FixedPoints.subalgebra R S H`, `G := H` (instances of part 5).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain
open scoped Classical Pointwise nonZeroDivisors

namespace RamanujanPetersson.GOS

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

section Hilb

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G R S]
  (Q : HeightOneSpectrum S) [Finite (S ⧸ Q.asIdeal)] [Fintype (Q.asIdeal.inertia G)]

omit [Fintype (Q.asIdeal.inertia G)] in
/-- `𝔇_{S/R}` and `𝔇_{S/S^(I_Q)}` have the same `Q`-exponent. -/
theorem ordI_differentIdeal_eq_inertiaRing :
    ordI Q (differentIdeal R S) = ordI Q (differentIdeal (inertiaRing R G Q) S) := by
  have := isSeparable_frac R S G
  have h := differentIdeal_eq_differentIdeal_mul_differentIdeal R (inertiaRing R G Q) S
  have hne : differentIdeal R S ≠ ⊥ := differentIdeal_ne_bot
  rw [h] at hne ⊢
  have hne' := hne
  rw [Ne, Ideal.mul_eq_bot, not_or] at hne'
  have h0 : ordI Q ((differentIdeal R (inertiaRing R G Q)).map
      (algebraMap (inertiaRing R G Q) S)) = 0 :=
    (ordI_eq_zero_iff Q hne'.2).2 fun hle =>
      not_dvd_map_differentIdeal (R := R) (G := G) Q (Ideal.dvd_iff_le.2 hle)
  rw [ordI_mul Q hne'.1 hne'.2, h0, add_zero]

/-- **Hilbert's different formula**: for a uniformizer `ϖ` of `Q`,
`v_Q(𝔇_{S/R}) = ∑_{σ ∈ I_Q, σ ≠ 1} v_Q(ϖ - σ ϖ)`. -/
theorem ordI_differentIdeal {ϖ : S} (h1 : ϖ ∈ Q.asIdeal) (h2 : ϖ ∉ Q.asIdeal ^ 2) :
    ordI Q (differentIdeal R S) = ∑ σ ∈ Finset.univ.erase (1 : Q.asIdeal.inertia G),
      ordI Q (Ideal.span {ϖ - (σ : G) • ϖ}) := by
  rw [ordI_differentIdeal_eq_inertiaRing (G := G) Q, ordI_differentIdeal_of_totally
    (A := inertiaRing R G Q) (G := Q.asIdeal.inertia G) Q
    (fun σ => AddSubgroup.coe_mem_inertia.1 σ.2) h1 h2]
  exact Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun _ _ => rfl

end Hilb

section Lower

end Lower

section Ram

end Ram

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_EtPi1Geo_ChB =====
section

/-!
# S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point

* `p1Chart_infPt`: the chart at `∞` is `chartA1'`; **`X_mem_p1Pt_infPt`**: `X ∈ p1Pt ∞` (else `p1Pt ∞` lies in
  `D(X) = range Spec(K[X] → K[X][1/X])`, and `chart_square` puts `∞` in the range of `chartA1`).
* `resA R x a`: the residue of `a : R` at a point `x` of `Spec R`; `resA_congr` (moving the point).
* **`trSep_resA`**: if `ψ : W ⟶ U'` hits `η` at `w`, a relation `a · b = b'` between residues read in `κ(w)` through
  `ψ ≫ j'` and `ψ ≫ i` holds for `trSep` (`subst`, `residueFieldMap_comp`, `sepO_algebraMap`).
* `sepE_symm_algebraMap`: `sepE⁻¹ (algebraMap A Ω a) = algebraMap (resA A η a)` at the generic point.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GenPt

section ChB

end ChB

section Res

end Res

section TS

variable {A0 A : Type} [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

omit [IsDomain A0] [IsDomain A] in
/-- **`trSep` read through a test point `w` of `ψ : W ⟶ U'` over `η`.** -/
theorem trSep_resA {W : Scheme.{0}} (ψ : W ⟶ U') (w : W) {η : U'} (hw : ψ w = η)
    {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0) (h1 : i η = x1)
    (a : A0) (b b' : A)
    (H : ((ψ ≫ j').residueFieldMap w).hom (resA A0 ((ψ ≫ j') w) a) *
        ((ψ ≫ i).residueFieldMap w).hom (resA A ((ψ ≫ i) w) b) =
      ((ψ ≫ i).residueFieldMap w).hom (resA A ((ψ ≫ i) w) b')) :
    trSep A0 A j' i η h0 h1 (algebraMap _ _ (resA A0 x0 a)) * algebraMap _ _ (resA A x1 b) =
      algebraMap _ _ (resA A x1 b') := by
  subst hw h0 h1
  rw [Scheme.residueFieldMap_comp, Scheme.residueFieldMap_comp] at H
  have H0 : (ψ.residueFieldMap w).hom ((j'.residueFieldMap (ψ w)).hom (resA A0 (j' (ψ w)) a) *
      (i.residueFieldMap (ψ w)).hom (resA A (i (ψ w)) b)) =
      (ψ.residueFieldMap w).hom ((i.residueFieldMap (ψ w)).hom (resA A (i (ψ w)) b')) := by
    rw [map_mul]
    exact H
  have H' := (ψ.residueFieldMap w).hom.injective H0
  show (sepO i (ψ w)).symm (sepO j' (ψ w) (algebraMap _ _ (resA A0 (j' (ψ w)) a))) *
      algebraMap _ _ (resA A (i (ψ w)) b) = algebraMap _ _ (resA A (i (ψ w)) b')
  apply (sepO i (ψ w)).injective
  rw [map_mul, RingEquiv.apply_symm_apply, sepO_algebraMap, sepO_algebraMap, sepO_algebraMap, ← map_mul, H']

end TS

section SpE

end SpE

end RamanujanPetersson.EtPi1Geo

end


end


