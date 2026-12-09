-- Prove2me | Definitions.hex_65.hex_08.Def_RPLib_FX_Lisse2D_081
-- name    : RPLib_FX_Lisse2D_081
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:50:23.486006+00:00
-- url     : https://prove2.me/theorems/650812b1-8693-5f48-8474-66751bbd63a4
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 081
-- statement:
--   File 081 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_JacSymB_Sep`: S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)
--   * `S4.Def_RP_Cone_ResBdry2`: S4-PD (4), E4B part 3c (end): exact boundary residue degrees at a constant extension of a level
--   * `S4.Def_RP_Cone_ResSum`: S4-PD (4), E4B part 4: the residue theorem at a level
--   * `S4.Def_RP_GOS_B_FF`: S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`
--   * `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
--   * `S4.Def_RP_GOS_B_Hil`: S4-GOS-B, part Hil: Hilbert's formula and `e = |I|` on the charts of a Galois extension
--   * `S4.Def_RP_EtPi1Geo_ChC`: S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`
--   * `S4.Def_RP_EtPi1Geo_FmP`: S4-EtPi1Geo, part (2): the prime matching at `∞` for `Inert.inertP1`
--   * `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_fc.hex_9b.Def_RPLib_FX_Lisse2D_077
import Definitions.hex_9a.hex_76.Def_RPLib_FX_Lisse2D_078

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 081

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_JacSymB_Sep`: S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)
* `S4.Def_RP_Cone_ResBdry2`: S4-PD (4), E4B part 3c (end): exact boundary residue degrees at a constant extension of a level
* `S4.Def_RP_Cone_ResSum`: S4-PD (4), E4B part 4: the residue theorem at a level
* `S4.Def_RP_GOS_B_FF`: S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`
* `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
* `S4.Def_RP_GOS_B_Hil`: S4-GOS-B, part Hil: Hilbert's formula and `e = |I|` on the charts of a Galois extension
* `S4.Def_RP_EtPi1Geo_ChC`: S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`
* `S4.Def_RP_EtPi1Geo_FmP`: S4-EtPi1Geo, part (2): the prime matching at `∞` for `Inert.inertP1`
* `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
-/

set_option autoImplicit false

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

end Gen

section Rep

end Rep

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)

/-- **The inertia group `I_s ≤ π₁(U)` at the boundary point `s`**: the inertia of the prime `P_s` of the
pro-chart `proChart A K k[X]`, with `k[X]` acting through the base map `iotaP1 j s` of the chart at `s`. -/
def inertP1 : Subgroup (Pi1 A K) :=
  letI : Algebra (Polynomial k) (GenBr.genField A) := (iotaP1 j s).toAlgebra
  letI : Algebra (Polynomial k) K := ((GenBr.fracIso A K).symm.toRingHom.comp (iotaP1 j s)).toAlgebra
  letI : Algebra (Polynomial k) (maxUnram A K) :=
    ((algebraMap K (maxUnram A K)).comp (algebraMap (Polynomial k) K)).toAlgebra
  letI : Algebra (Polynomial k) (SeparableClosure (GenBr.genField A)) :=
    ((algebraMap (GenBr.genField A) (SeparableClosure (GenBr.genField A))).comp (iotaP1 j s)).toAlgebra
  haveI : IsScalarTower (Polynomial k) K (maxUnram A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun a => congrArg (algebraMap (GenBr.genField A)
      (SeparableClosure (GenBr.genField A))) ((GenBr.fracIso A K).apply_symm_apply (iotaP1 j s a)).symm
  haveI : IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  (chartPrime K j s (fun a => (iotaP1_spec j s a).symm)).inertia (Pi1 A K)

/-- **`θ_s(II)` maps onto `I_s`.** -/
theorem map_II_eq_inertP1 (hs : IsClosed ({s} : Set (P1 k))) :
    ((II (Polynomial k) (p1Pt k s)).map
      (thetaP1 j s : Gal (GenBr.genPt (Polynomial k)) →* Gal (GenBr.genPt A))).map (GenBr.genToPi1 A K) =
      inertP1 K j s := by
  letI : Algebra (Polynomial k) (GenBr.genField A) := (iotaP1 j s).toAlgebra
  letI : Algebra (Polynomial k) K := ((GenBr.fracIso A K).symm.toRingHom.comp (iotaP1 j s)).toAlgebra
  letI : Algebra (Polynomial k) (maxUnram A K) :=
    ((algebraMap K (maxUnram A K)).comp (algebraMap (Polynomial k) K)).toAlgebra
  letI : Algebra (Polynomial k) (SeparableClosure (GenBr.genField A)) :=
    ((algebraMap (GenBr.genField A) (SeparableClosure (GenBr.genField A))).comp (iotaP1 j s)).toAlgebra
  haveI : IsScalarTower (Polynomial k) K (maxUnram A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun a => congrArg (algebraMap (GenBr.genField A)
      (SeparableClosure (GenBr.genField A))) ((GenBr.fracIso A K).apply_symm_apply (iotaP1 j s a)).symm
  haveI : IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact map_II_eq K j s (fun a => (iotaP1_spec j s a).symm) hs

end P1

end RamanujanPetersson.EtCompact.Inert

end

end

-- ===== S4.Def_RP_JacSymB_Sep =====
section

/-!
# S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)

Template: Mathlib `ProjectiveSpectrum/Proper.lean` (`isSeparated`). For charts `A, A'` the overlap of `Spec S_A` and
`Spec S_A'` in `Sym^g X` is `Spec S_{A ∪ A'}` (`isPullback_ι_ι`, from `ι_eq_ι_iff`), and
`S_A ⊗_k S_A' → S_{A ∪ A'}` is surjective: `S_{A ∪ A'} = S_A[1/N w]` and `1/N w = N(1/w)` comes from `S_A'`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section SepAlg

end SepAlg

section SepScheme

universe u

variable (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F] (x : F) (g : ℕ) [hx : Fact (Transcendental k x)]

set_option backward.isDefEq.respectTransparency.types false in
instance isSeparated_toSpecK : IsSeparated (toSpecK k x g) := by
  classical
  change @IsSeparated (colimit (symDiagram k x g)) _ (toSpecK k x g)
  refine ⟨IsZariskiLocalAtTarget.of_openCover (Scheme.Pullback.openCoverOfLeftRight
    (Scheme.IsLocallyDirected.openCover (symDiagram k x g)) (Scheme.IsLocallyDirected.openCover (symDiagram k x g))
    _ _) ?_⟩
  rintro ⟨(i : (ChartIdx k)ᵒᵖ), (j : (ChartIdx k)ᵒᵖ)⟩
  dsimp [Scheme, Scheme.Cover.pullbackHom]
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (f := (pullbackDiagonalMapIdIso ..).inv) _).mp ?_
  change IsClosedImmersion ((pullbackDiagonalMapIdIso (colimit.ι (symDiagram k x g) i)
    (colimit.ι (symDiagram k x g) j) (toSpecK k x g)).inv ≫ pullback.snd _ _)
  have hP := isPullback_ι_ι k x g i j
  refine isClosedImmersion_of_tensor (S := SymRing k (chartRing x i.unop.1) g) (T := SymRing k (chartRing x j.unop.1) g)
    (U := SymRing k (chartRing x (i.unop.1 ∪ j.unop.1)) g) (overlapHom k x g i j).hom
    (lift_chartMap_surjective (g := g) hx.out i.unop.2) _ _ (ι_toSpecK k x g i) (ι_toSpecK k x g j)
    hP.isoPullback.symm _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((pullbackDiagonalMapIdIso_inv_snd_fst _ _ _).trans ?_)
    refine (Iso.eq_inv_comp hP.isoPullback).mpr ?_
    exact hP.isoPullback_hom_fst.trans (overlap_fst k x g i j)
  · refine (Category.assoc _ _ _).trans ((pullbackDiagonalMapIdIso_inv_snd_snd _ _ _).trans ?_)
    refine (Iso.eq_inv_comp hP.isoPullback).mpr ?_
    exact hP.isoPullback_hom_snd.trans (overlap_snd k x g i j)

end SepScheme

end RamanujanPetersson.JacSym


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

end Chart

section Level

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable (hζc : ∀ a, 0 < a → ∃ z : maxUnram (Places.Rfin Fq F) F, IsPrimitiveRoot z ((p ^ e) ^ a - 1))

include hq he hζc in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **Exact boundary residue degrees**: if `y ^ (q^m) ≡ y` modulo every boundary prime of `L`, every boundary residue
field of `L ⊔ K(𝔽_{p^(e m)})` has exactly `q^m` elements (the hypothesis `hdi` of `dvd_sum_bdry`). The place is a
`HeightOneSpectrum` point (bare ideal binders lose `HasQuotient` in this setting, probe 11-14). -/
theorem card_bdry_sup {L : IntermediateField F (AlgebraicClosure F)} (hLU : L ≤ maxUnram (Places.Rfin Fq F) F)
    [FiniteDimensional F L] {m : ℕ} (hm : 0 < m)
    (hres : ∀ w : Ideal (integralClosure (Places.Rinf Fq F) L), w.IsPrime → w ≠ ⊥ →
      ∀ y : integralClosure (Places.Rinf Fq F) L, y ^ (Fintype.card Fq ^ m) - y ∈ w)
    (hCU : constLevel F p (e * m) ≤ maxUnram (Places.Rfin Fq F) F)
    [IsDedekindDomain (integralClosure (Places.Rinf Fq F) ↥(L ⊔ constLevel F p (e * m)))]
    (w' : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(L ⊔ constLevel F p (e * m)))) :
    Nat.card (integralClosure (Places.Rinf Fq F) ↥(L ⊔ constLevel F p (e * m)) ⧸ w'.asIdeal) =
      Fintype.card Fq ^ m := by
  have := hasFiniteQuotients_of_finiteQuot (S := Places.Rinf Fq F)
  have : w'.asIdeal.IsPrime := w'.isPrime
  have hk : 0 < e * m := Nat.mul_pos he hm
  have hres' : ∀ w : Ideal (integralClosure (Places.Rinf Fq F) L), w.IsPrime → w ≠ ⊥ →
      ∀ y : integralClosure (Places.Rinf Fq F) L, y ^ (p ^ (e * m)) - y ∈ w := fun w hw hw0 y => by
    rw [pow_mul, ← hq]
    exact hres w hw hw0 y
  obtain ⟨hfin0, hle0, -⟩ := card_quot_sup_bdry hLU hk hCU hres' w'.asIdeal (hwP := w'.isPrime) w'.ne_bot
  -- restate along the `HeightOneSpectrum` instance path (the generic one differs at instance transparency)
  have hfin : Finite (integralClosure (Places.Rinf Fq F) ↥(L ⊔ constLevel F p (e * m)) ⧸ w'.asIdeal) := hfin0
  have hle : Nat.card (integralClosure (Places.Rinf Fq F) ↥(L ⊔ constLevel F p (e * m)) ⧸ w'.asIdeal) ≤
      p ^ (e * m) := hle0
  have : w'.asIdeal.IsMaximal := w'.isMaximal
  obtain ⟨ζ, hζ⟩ := exists_prim_sup hq he hζc hm (le_sup_right : constLevel F p (e * m) ≤ L ⊔ _)
  obtain ⟨k, hk'⟩ := card_quot_levelField (R := Places.Rinf Fq F) hm hζ w'.asIdeal
  letI : Field (integralClosure (Places.Rinf Fq F) ↥(L ⊔ constLevel F p (e * m)) ⧸ w'.asIdeal) :=
    Ideal.Quotient.field w'.asIdeal
  have h1 : 1 < Nat.card (integralClosure (Places.Rinf Fq F) ↥(L ⊔ constLevel F p (e * m)) ⧸ w'.asIdeal) :=
    Finite.one_lt_card
  have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
  rw [hk'] at h1 hle ⊢
  rw [pow_mul p e m, ← hq] at hle
  have hk1 : m * k ≤ m * 1 := by
    rw [mul_one]
    by_contra hc
    exact absurd hle (not_le.2 (pow_lt_pow_right₀ hq2 (not_le.1 hc)))
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at h1
  have : k = 1 := by
    have := Nat.le_of_mul_le_mul_left hk1 hm
    omega
  rw [this, mul_one]

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResSum =====
section

/-!
# S4-PD (4), E4B part 4: the residue theorem at a level

* `comap_inclU_ne_bot`, `exists_bdry_comap_eq` (any chart): boundary primes of the pro-chart restrict to nonzero
  primes of `B_L`, and every nonzero prime of `B_L` is such a restriction (lying over).
* `eq_of_comap_eq_reps`, `exists_rep_comap_eq` (any chart): for representatives `Q t` of the
  `π₁^geo ∩ Gal(K_U/L)`-orbits of boundary primes, `t ↦ Q t ∩ B_L` is injective (when `L ⊇ K(𝔽_{p^k})` and
  `y ^ (p^k) ≡ y` at the boundary of `L`) and onto the nonzero primes of `B_L`.
* `dvd_sum_reps` (S3 chart, `R0 = O_∞`): if every boundary residue field of `L` has `q^m` elements and
  `L ⊇ F(𝔽_{q^m})`, then for `α ∈ K_U` with `α ^ N = b ∈ L`, `N ∣ Σ_t v_t(b)` over the representatives.
* `sum_reps_eq_zero`: the same for any `χ` with `χ(τ_t) = v_t(b) mod N` (normalised tame generators).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a

noncomputable section

section Chart

end Chart

section Level

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable (hζc : ∀ a, 0 < a → ∃ z : maxUnram (Places.Rfin Fq F) F, IsPrimitiveRoot z ((p ^ e) ^ a - 1))

include hq he hζc in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **Residue theorem at a level** (S3 chart): if `L ⊇ F(𝔽_{q^m})` is unramified over `U` and every boundary residue
field of `L` has `q^m` elements, then for representatives `Q t` of the `π₁^geo ∩ Gal(K_U/L)`-orbits of boundary
primes (places `v t` of `L` under them) and `α ∈ K_U` with `α ^ N = b ∈ L`, `N ∣ Σ_t v_t(b)`. -/
theorem dvd_sum_reps {L : IntermediateField F (AlgebraicClosure F)} (hLU : L ≤ maxUnram (Places.Rfin Fq F) F)
    (hL : L ∈ unramSet (Places.Rfin Fq F) F) [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [IsDedekindDomain (integralClosure (Places.Rfin Fq F) L)]
    [IsFractionRing (integralClosure (Places.Rfin Fq F) L) L]
    [IsDedekindDomain (integralClosure (Places.Rinf Fq F) L)]
    [IsFractionRing (integralClosure (Places.Rinf Fq F) L) L]
    {m : ℕ} (hm : 0 < m) (hC : constLevel F p (e * m) ≤ L)
    (hdi : ∀ w : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) L),
      Nat.card (integralClosure (Places.Rinf Fq F) L ⧸ w.asIdeal) = Fintype.card Fq ^ m)
    {T : Type} [Fintype T] (Qt : T → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F)))
    (hQt : ∀ t, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (Qt t))
    (hcover : ∀ Q, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q → ∃ t,
      ∃ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
        g ∈ (IntermediateField.restrict hLU).fixingSubgroup ∧ Q = g • Qt t)
    (hdisj : ∀ t t', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
      g ∈ (IntermediateField.restrict hLU).fixingSubgroup → Qt t' = g • Qt t → t = t')
    (v : T → HeightOneSpectrum (integralClosure (Places.Rinf Fq F) L))
    (hv : ∀ t, (v t).asIdeal = (Qt t).comap (inclU (Places.Rinf Fq F) hLU))
    {N : ℕ} {α : AlgebraicClosure F} (hαU : α ∈ maxUnram (Places.Rfin Fq F) F) {b : L} (hb : b ≠ 0)
    (hα : α ^ N = (b : AlgebraicClosure F)) :
    (N : ℤ) ∣ ∑ t, WithZero.log ((v t).valuation L b) := by
  have := hasFiniteQuotients_of_finiteQuot (S := Places.Rinf Fq F)
  have hres : ∀ w : Ideal (integralClosure (Places.Rinf Fq F) L), w.IsPrime → w ≠ ⊥ →
      ∀ y : integralClosure (Places.Rinf Fq F) L, y ^ (p ^ (e * m)) - y ∈ w := by
    intro w hw hw0 y
    obtain ⟨w', rfl⟩ : ∃ w' : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) L), w'.asIdeal = w :=
      ⟨⟨w, hw, hw0⟩, rfl⟩
    have h1 := hdi w'
    have : w'.asIdeal.IsMaximal := w'.isMaximal
    have : Finite (integralClosure (Places.Rinf Fq F) L ⧸ w'.asIdeal) :=
      Nat.finite_of_card_ne_zero (by rw [h1]; exact pow_ne_zero _ Fintype.card_ne_zero)
    have h2 := pow_card_pow_sub_mem w'.asIdeal 1 y
    rw [h1, pow_one, hq, ← pow_mul] at h2
    exact h2
  have hk : 0 < e * m := Nat.mul_pos he hm
  have hdisj' : ∀ t t', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (p ^ e),
      g ∈ (IntermediateField.restrict hLU).fixingSubgroup → Qt t' = g • Qt t → t = t' := by
    rw [← hq]; exact hdisj
  have hinj : Function.Injective v := by
    intro t t' h
    apply eq_of_comap_eq_reps he hζc (fun Q hQ => good_inf hq Q hQ) hLU hk hC hres Qt hQt hdisj'
    exact (hv t).symm.trans ((congrArg HeightOneSpectrum.asIdeal h).trans (hv t'))
  have hsurj : Function.Surjective v := by
    intro w
    obtain ⟨t, ht⟩ := exists_rep_comap_eq hLU Qt hcover w.asIdeal (hwP := w.isPrime) w.ne_bot
    exact ⟨t, HeightOneSpectrum.ext ((hv t).trans ht)⟩
  have hsum : ∑ t, WithZero.log ((v t).valuation L b) =
      ∑ᶠ w : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) L), WithZero.log (w.valuation L b) := by
    rw [← finsum_eq_sum_of_fintype]
    exact finsum_comp_equiv (f := fun w => WithZero.log (w.valuation L b)) (Equiv.ofBijective v ⟨hinj, hsurj⟩)
  rw [hsum]
  obtain ⟨ζ, hζ⟩ := exists_prim_sup hq he hζc hm hC
  have hfin : ∀ y : HeightOneSpectrum (integralClosure (Places.Rfin Fq F) L),
      (N : ℤ) ∣ WithZero.log (y.valuation L b) := by
    intro y
    refine dvd_of_mem_maxUnram (Places.Rfin Fq F) hL (perfect_Rfin Fq F) (fun x => ?_) hαU hα y
    rw [RingHom.mem_range]
    refine ⟨fun h => ⟨⟨x, h⟩, rfl⟩, ?_⟩
    rintro ⟨z, rfl⟩
    exact z.2
  exact dvd_sum_bdry Fq L hm hb hfin
    (fun y => card_fin_level L hm hζ y) hdi

end Level

end

end Residue
end RamanujanPetersson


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

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)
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

/-- The different divisor of `L / K` (finite part from `Rfin`, infinite part from `Rinf`). -/
def diffDiv : Divisor Fq L :=
  (ordDiv (differentIdeal (Rfin Fq K) (Rfin Fq L))).sumElim (ordDiv (differentIdeal (Rinf Fq K) (Rinf Fq L)))

theorem ffCotrace_d : (ffCotrace Fq K L).d = diffDiv Fq K L := rfl

theorem ffCotrace_hdeg (P : Place Fq K) :
    ∑ Q ∈ ((ffCotrace Fq K L).fib_finite P).toFinset, ((ffCotrace Fq K L).e Q : ℤ) * (ffData Fq L).deg Q =
      (Module.finrank K L : ℤ) * (ffData Fq K).deg P := by
  classical
  rcases P with P | P
  · have hset : ((ffCotrace Fq K L).fib_finite (Sum.inl P)).toFinset =
        (finite_under_eq (Rfin Fq K) (B := Rfin Fq L) P).toFinset.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext Q
      rw [Set.Finite.mem_toFinset, Finset.mem_map, Set.mem_setOf_eq]
      rcases Q with Q | Q
      · rw [ffCotrace_pr_inl]
        constructor
        · intro h
          exact ⟨Q, (Set.Finite.mem_toFinset _).2 (Sum.inl.inj h), rfl⟩
        · rintro ⟨Q', hQ', hQQ'⟩
          simp only [Function.Embedding.coeFn_mk, Sum.inl.injEq] at hQQ'
          subst hQQ'
          have h := (Set.Finite.mem_toFinset _).1 hQ'
          exact congrArg Sum.inl h
      · rw [ffCotrace_pr_inr]
        simp
    have := finiteDimensional_ff Fq K L
    have := isSeparable_ff Fq K L
    rw [hset, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, ffCotrace_e_inl, ffData_deg, Places.Place.deg_inl]
    exact sum_under_eq_deg Fq (Rfin Fq K) (K := K) (L := L) P
  · have hset : ((ffCotrace Fq K L).fib_finite (Sum.inr P)).toFinset =
        (finite_under_eq (Rinf Fq K) (B := Rinf Fq L) P).toFinset.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext Q
      rw [Set.Finite.mem_toFinset, Finset.mem_map, Set.mem_setOf_eq]
      rcases Q with Q | Q
      · rw [ffCotrace_pr_inl]
        simp
      · rw [ffCotrace_pr_inr]
        constructor
        · intro h
          exact ⟨Q, (Set.Finite.mem_toFinset _).2 (Sum.inr.inj h), rfl⟩
        · rintro ⟨Q', hQ', hQQ'⟩
          simp only [Function.Embedding.coeFn_mk, Sum.inr.injEq] at hQQ'
          subst hQQ'
          have h := (Set.Finite.mem_toFinset _).1 hQ'
          exact congrArg Sum.inr h
    have := finiteDimensional_ff Fq K L
    have := isSeparable_ff Fq K L
    rw [hset, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, ffCotrace_e_inr, ffData_deg, Places.Place.deg_inr]
    exact sum_under_eq_deg Fq (Rinf Fq K) (K := K) (L := L) P

end FF

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_Lefschetz_ChartE2 =====
section

/-!
# S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover

`E ⊆ K_U` a finite subextension of `K̄`, `k' = Kc 𝔽_q E`. Value lemmas for `jE`, `theta`, `pi1CongrEquiv`
(proved generically, never through `equivOfEq` composites), then:
* `thetaE_val`, `uE_smul`: `uE (σ y) = thetaE σ (uE y)`;
* `isIntegral_chartE_iff`: `IsIntegral R_∞(k', E) y ↔ IsIntegral O_∞(𝔽_q) (y : Ē)`; `isIntegral_iotaE_iff`;
* `chartE : proChart(E) ≃+* proChart(K)` (charts over `∞`), `chartE_smul`, `chartE_symm_smul`;
* boundary primes and inertia correspond: `chartQ`/`chartP`, `isBdryPrime_chartQ/P`, `mem_inertia_chartQ_iff`
  (generic forms `isBdryPrime_comap`, `mem_inertia_comap_iff` for any isomorphism of pro-charts).
Concrete `Ideal.inertia` statements on these charts need `(α := proChart ..)` explicitly (else `α` stays a
metavariable: the chart's `Subalgebra.toSemiring` does not unify with `Ring.toSemiring ?_`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh

noncomputable section

section ValGen

end ValGen

section EqVal

end EqVal

section CongrVal

end CongrVal

section ChartGen

end ChartGen

section ChartE2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-! ### The chart of `E` over `∞` -/

instance towerChartE : IsScalarTower (Oinf Fq) (Rinf Fq E) (maxUnram (Rfin (Kc Fq E) E) E) :=
  IsScalarTower.of_algebraMap_eq fun g => Subtype.ext <| by
    show algebraMap (Oinf Fq) (AlgebraicClosure E) g =
      algebraMap (Rinf Fq E) (AlgebraicClosure E) (algebraMap (Oinf Fq) (Rinf Fq E) g)
    rw [IsScalarTower.algebraMap_apply (Oinf Fq) E (AlgebraicClosure E),
      IsScalarTower.algebraMap_apply (Rinf Fq E) E (AlgebraicClosure E)]
    rfl

theorem algebraMap_rinf_val (r : Rinf Fq E) :
    ((algebraMap (Rinf Fq E) (maxUnram (Rfin (Kc Fq E) E) E) r : maxUnram (Rfin (Kc Fq E) E) E) :
      AlgebraicClosure E) = algebraMap E (AlgebraicClosure E) (r : E) := by
  show algebraMap (Rinf Fq E) (AlgebraicClosure E) r = _
  rw [IsScalarTower.algebraMap_apply (Rinf Fq E) E (AlgebraicClosure E)]
  rfl

theorem algebraMap_rinfKc_val (r : Rinf (Kc Fq E) E) :
    ((algebraMap (Rinf (Kc Fq E) E) (maxUnram (Rfin (Kc Fq E) E) E) r : maxUnram (Rfin (Kc Fq E) E) E) :
      AlgebraicClosure E) = algebraMap E (AlgebraicClosure E) (r : E) := by
  show algebraMap (Rinf (Kc Fq E) E) (AlgebraicClosure E) r = _
  rw [IsScalarTower.algebraMap_apply (Rinf (Kc Fq E) E) E (AlgebraicClosure E)]
  rfl

/-! ### Boundary primes and inertia -/

end ChartE2

end

end Lefschetz
end RamanujanPetersson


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

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)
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

/-- `deg Diff(L/K) = Σ_{Q | ∞} d_Q deg Q` when all finite places are unramified. -/
theorem deg_diffDiv (hfin : letI := actRfin Fq K L G;
      ∀ Q : HeightOneSpectrum (Rfin Fq L), Q.asIdeal.inertia G = ⊥) :
    (diffDiv Fq K L).deg = ∑ Q : HeightOneSpectrum (Rinf Fq L),
      (ordI Q (differentIdeal (Rinf Fq K) (Rinf Fq L)) : ℤ) * Places.deg Fq Q := by
  have := finiteDimensional_ff Fq K L
  have := isSeparable_ff Fq K L
  have h0 : ordDiv (differentIdeal (Rfin Fq K) (Rfin Fq L)) = 0 := by
    ext Q
    rw [ordDiv_apply (differentIdeal_ne_bot' (L := L) (Rfin Fq K) K (Rfin Fq L)),
      ordI_differentIdeal_rfin_eq_zero Fq K L G Q (hfin Q)]
    rfl
  unfold diffDiv
  rw [Places.Divisor.deg_sumElim, h0]
  unfold Places.degS
  rw [Finsupp.sum_zero_index, zero_add, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  exact Finset.sum_congr rfl fun Q _ => by
    rw [ordDiv_apply (differentIdeal_ne_bot' (L := L) (Rinf Fq K) K (Rinf Fq L))]

end Hil

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_EtPi1Geo_ChC =====
section

/-!
# S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`

`psiInf K : Spec K[X][1/X] ⟶ pullback (p1Chart ∞) chartA1` (from `chart_square`) hits `genEta` at the generic
point (`psiInf_w`); reading residues there (`psi_res_fst`, `psi_res_snd`) and `trSep_resA` give
**`iotaP1_inf_mul`**: `α(a) β(b) = β(b')` in `K[X][1/X]` ⇒ `ι(a) · b = b'` in `κ(η_{K[T]})`; hence
**`iotaP1_inf_X`** (`ι(X) · T = 1`), **`iotaP1_inf_C`** (`ι(c) = c`) and their `fracIso` forms
**`fracIso_symm_iotaP1_X`** (`ι(X) = 1/T` in `FK`) and **`fracIso_symm_iotaP1_C`**.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenTr

section ChC

variable (K : Type) [Field K]

variable [IsAlgClosed K]

/-- **The base map of the chart at `∞`**: a relation `α(a) β(b) = β(b')` on the overlap holds for `ι`. -/
theorem iotaP1_inf_mul (a b b' : Polynomial K) (h : algebraMap _ (Lx K) a * betaA1 K b = betaA1 K b') :
    iotaP1 (chartA1 K) (P1.infPt K) a * resA (Polynomial K) (GenBr.genPt _) b =
      resA (Polynomial K) (GenBr.genPt _) b' := by
  apply (algebraMap (GenBr.genField (Polynomial K)) (SeparableClosure (GenBr.genField (Polynomial K)))).injective
  rw [map_mul, iotaP1_spec]
  show sepP1 (chartA1 K) (P1.infPt K) ((sepE (Polynomial K)).symm (algebraMap _ _ a)) * _ = _
  rw [sepE_symm_algebraMap]
  unfold sepP1
  refine trSep_resA _ _ (psiInf K) (GenBr.genPt (Lx K)) (psiInf_w K (genEta_fst _ _ _ _)) _ _ a b b' ?_
  rw [psi_res_fst, psi_res_snd, psi_res_snd, ← map_mul, h]

theorem iotaP1_inf_X :
    iotaP1 (chartA1 K) (P1.infPt K) Polynomial.X * resA (Polynomial K) (GenBr.genPt _) Polynomial.X = 1 := by
  have h := iotaP1_inf_mul K Polynomial.X Polynomial.X 1 (by
    rw [betaA1_X, map_one, IsLocalization.Away.mul_invSelf])
  rwa [map_one] at h

theorem iotaP1_inf_C (c : K) :
    iotaP1 (chartA1 K) (P1.infPt K) (Polynomial.C c) = resA (Polynomial K) (GenBr.genPt _) (Polynomial.C c) := by
  have h := iotaP1_inf_mul K (Polynomial.C c) 1 (Polynomial.C c) (by
    rw [map_one, mul_one, betaA1_C, IsScalarTower.algebraMap_apply K (Polynomial K) (Lx K) c,
      Polynomial.algebraMap_eq])
  rwa [map_one, mul_one] at h

variable (FK : Type) [Field FK] [Algebra (Polynomial K) FK] [IsFractionRing (Polynomial K) FK]

/-- **`ι(X) = 1/T`** in the function field. -/
theorem fracIso_symm_iotaP1_X :
    (GenBr.fracIso (Polynomial K) FK).symm (iotaP1 (chartA1 K) (P1.infPt K) Polynomial.X) =
      (algebraMap (Polynomial K) FK Polynomial.X)⁻¹ := by
  have e : resA (Polynomial K) (GenBr.genPt _) Polynomial.X =
      GenBr.fracIso (Polynomial K) FK (algebraMap _ FK Polynomial.X) :=
    (TorSec.fracIso_algebraMap (Polynomial K) FK Polynomial.X).symm
  have h := iotaP1_inf_X K
  rw [e] at h
  have h2 : (GenBr.fracIso (Polynomial K) FK).symm (iotaP1 (chartA1 K) (P1.infPt K) Polynomial.X *
      GenBr.fracIso (Polynomial K) FK (algebraMap (Polynomial K) FK Polynomial.X)) = 1 := by rw [h, map_one]
  rw [map_mul, RingEquiv.symm_apply_apply] at h2
  exact eq_inv_of_mul_eq_one_left h2

theorem fracIso_symm_iotaP1_C (c : K) :
    (GenBr.fracIso (Polynomial K) FK).symm (iotaP1 (chartA1 K) (P1.infPt K) (Polynomial.C c)) =
      algebraMap (Polynomial K) FK (Polynomial.C c) := by
  rw [iotaP1_inf_C, RingEquiv.symm_apply_eq]
  exact (TorSec.fracIso_algebraMap (Polynomial K) FK (Polynomial.C c)).symm

end ChC

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_FmP =====
section

/-!
# S4-EtPi1Geo, part (2): the prime matching at `∞` for `Inert.inertP1`

`Fm` with the chart algebra at `∞` of `Inert.inertP1` (the base map `iotaP1 j ∞`, as `chartM`) in place of
instance variables: **`isBdryPrime_primeP1`** and **`mem_inertP1_inf_iff`**:
`σ ∈ inertP1 K j ∞ ↔ r σ ∈ I(primeP1)`.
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
  (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra Fq k]

/-- The chart algebra at `∞`, `k[X] → K → K_U` (`X ↦ ι_∞(X)`), as in `Inert.inertP1`. -/
def chartM : Polynomial k →+* maxUnram A K :=
  (algebraMap K (maxUnram A K)).comp ((GenBr.fracIso A K).symm.toRingHom.comp (iotaP1 j (P1.infPt k)))

variable (ι : maxUnram A K ≃+* MF Fq)
  (hgen : ∀ a : Polynomial k, IsIntegral (Rinf Fq (RatFunc Fq)) (ι (chartM K j a)))
  (hev : ∀ s : Fq[X], ι (chartM K j (s.map (algebraMap Fq k))) =
    algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq s))

/-- The boundary prime of `𝔽_q(T)` over the chart prime `P_∞` of `j`. -/
def primeP1 : Ideal (BInf Fq) :=
  letI : Algebra (Polynomial k) (GenBr.genField A) := (iotaP1 j (P1.infPt k)).toAlgebra
  letI : Algebra (Polynomial k) K := ((GenBr.fracIso A K).symm.toRingHom.comp (iotaP1 j (P1.infPt k))).toAlgebra
  letI : Algebra (Polynomial k) (maxUnram A K) :=
    ((algebraMap K (maxUnram A K)).comp (algebraMap (Polynomial k) K)).toAlgebra
  letI : Algebra (Polynomial k) (SeparableClosure (GenBr.genField A)) :=
    ((algebraMap (GenBr.genField A) (SeparableClosure (GenBr.genField A))).comp (iotaP1 j (P1.infPt k))).toAlgebra
  haveI : IsScalarTower (Polynomial k) K (maxUnram A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun a => congrArg (algebraMap (GenBr.genField A)
      (SeparableClosure (GenBr.genField A))) ((GenBr.fracIso A K).apply_symm_apply (iotaP1 j (P1.infPt k) a)).symm
  haveI : IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  primeInf K j (fun a => (iotaP1_spec j (P1.infPt k) a).symm) Fq ι hgen hev

theorem isBdryPrime_primeP1 : IsBdryPrime (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq))
    (primeP1 K j Fq ι hgen hev) := by
  letI : Algebra (Polynomial k) (GenBr.genField A) := (iotaP1 j (P1.infPt k)).toAlgebra
  letI : Algebra (Polynomial k) K := ((GenBr.fracIso A K).symm.toRingHom.comp (iotaP1 j (P1.infPt k))).toAlgebra
  letI : Algebra (Polynomial k) (maxUnram A K) :=
    ((algebraMap K (maxUnram A K)).comp (algebraMap (Polynomial k) K)).toAlgebra
  letI : Algebra (Polynomial k) (SeparableClosure (GenBr.genField A)) :=
    ((algebraMap (GenBr.genField A) (SeparableClosure (GenBr.genField A))).comp (iotaP1 j (P1.infPt k))).toAlgebra
  haveI : IsScalarTower (Polynomial k) K (maxUnram A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun a => congrArg (algebraMap (GenBr.genField A)
      (SeparableClosure (GenBr.genField A))) ((GenBr.fracIso A K).apply_symm_apply (iotaP1 j (P1.infPt k) a)).symm
  haveI : IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isBdryPrime_primeInf K j (fun a => (iotaP1_spec j (P1.infPt k) a).symm) Fq ι hgen hev

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Asm1 =====
section

/-!
# S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`

The concrete field identification **`iotaR : maxUnram k[X] FK ≃+* maxUnram R_fin 𝔽_q(T)`** (`iotaA1`
followed by `maxUnram 𝔽_q[X] = maxUnram R_fin`), the matching **`rA1 σ = pi1Congr (cmpA1 σ)`** with
`hrA1 : iotaR (σ y) = rA1 σ (iotaR y)`, the chart hypotheses `hevA` (`s ↦ s(1/T)`) and `hgenA`, and the
resulting boundary prime **`primeA1`** of `𝔽_q(T)` with **`mem_inertP1_A1_iff`**:
`σ ∈ inertP1 FK (chartA1 k) ∞ ↔ rA1 σ ∈ I(primeA1)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.Lefschetz Polynomial CurveCoh Places

section Asm1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

theorem chartM_apply (a : k[X]) : chartM FK (chartA1 k) a = algebraMap FK (maxUnram k[X] FK)
    ((GenBr.fracIso k[X] FK).symm (iotaP1 (chartA1 k) (P1.infPt k) a)) := rfl

end Asm1

end RamanujanPetersson.EtPi1Geo

end


end


