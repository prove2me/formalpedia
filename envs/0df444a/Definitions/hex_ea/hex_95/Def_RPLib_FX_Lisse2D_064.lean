-- Prove2me | Definitions.hex_ea.hex_95.Def_RPLib_FX_Lisse2D_064
-- name    : RPLib_FX_Lisse2D_064
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:18:50.210102+00:00
-- url     : https://prove2.me/theorems/ea958973-c314-5595-bc77-519670c45784
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 064
-- statement:
--   File 064 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
--   * `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_8d.hex_c4.Def_RPLib_FX_Lisse2D_048
import Definitions.hex_6f.hex_4f.Def_RPLib_FX_Lisse2D_049

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 064

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
* `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
-/

set_option autoImplicit false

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

end CosA

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option maxHeartbeats 400000 in
/-- The inertia groups `I s = I(P s)` lie in `π₁^geo`. -/
theorem ile_S3 {S : Type} (P : S → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F)))
    (hP : ∀ s, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (P s))
    (I : S → Subgroup (Pi1 (Places.Rfin Fq F) F)) (hI : ∀ s, I s = Inert (P s)) (s : S) :
    I s ≤ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) :=
  i_le_of_bdry _ I P hI (fun _ hQ => inertia_le_geo_S3 hq he hQ) hP s

end S3

end

end Residue
end RamanujanPetersson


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

/-- The map of pro-charts `x ↦ ι x`. -/
def fMap : proChart A K (Polynomial k) →+* BInf Fq where
  toFun c := ⟨ι c, isIntegral_iota K Fq ι hgen c⟩
  map_one' := Subtype.ext (map_one ι)
  map_mul' x y := Subtype.ext (map_mul ι (x : maxUnram A K) y)
  map_zero' := Subtype.ext (map_zero ι)
  map_add' x y := Subtype.ext (map_add ι (x : maxUnram A K) y)

theorem coe_fMap (c : proChart A K (Polynomial k)) : ((fMap K Fq ι hgen c : BInf Fq) : MF Fq) = ι c := rfl

theorem fMap_injective : Function.Injective (fMap K Fq ι hgen) := fun a b h =>
  Subtype.ext (ι.injective (congrArg Subtype.val h))

include hev in
theorem hloc_fMap (b : BInf Fq) :
    ∃ s ∈ SmInf K, ∃ y : proChart A K (Polynomial k), fMap K Fq ι hgen s * b = fMap K Fq ι hgen y := by
  obtain ⟨s, hs, p, hp, hpw⟩ := exists_den_mul Fq b
  set w := algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq s) * (b : MF Fq) with hw
  have hcomp : (ι.symm.toRingHom).comp ((algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq)).comp (phiR Fq)) =
      (algebraMap (Polynomial k) (maxUnram A K)).comp (mapRingHom (algebraMap Fq k)) := by
    refine RingHom.ext fun t => ?_
    show ι.symm (algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq t)) = _
    rw [← hev, RingEquiv.symm_apply_apply]
    rfl
  have hy : IsIntegral (Polynomial k) (ι.symm w) := by
    refine ⟨p.map (mapRingHom (algebraMap Fq k)), hp.map _, ?_⟩
    rw [eval₂_map, ← hcomp]
    have key := (hom_eval₂ p ((algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq)).comp (phiR Fq)) ι.symm.toRingHom w).symm
    rw [hpw, map_zero] at key
    exact key
  refine ⟨algebraMap (Polynomial k) _ (s.map (algebraMap Fq k)), ⟨_, ?_, rfl⟩, ⟨ι.symm w, hy⟩, ?_⟩
  · show (s.map (algebraMap Fq k)).coeff 0 ≠ 0
    rw [coeff_map]
    exact (_root_.map_ne_zero _).2 hs
  · apply Subtype.ext
    show ι (algebraMap (Polynomial k) (maxUnram A K) (s.map (algebraMap Fq k))) * (b : MF Fq) = ι (ι.symm w)
    rw [hev, RingEquiv.apply_symm_apply]

/-- **The boundary prime of `𝔽_q(T)` over the chart prime `P_∞`.** -/
def primeInf : Ideal (BInf Fq) :=
  locIdealP (fMap K Fq ι hgen) (SmInf K) (chartPrime K j (P1.infPt k) hΦ) (hloc_fMap K Fq ι hgen hev)

variable {r : Pi1 A K → Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)} (hr : ∀ (σ : Pi1 A K) (y : maxUnram A K),
  ι (σ y) = r σ (ι y))

set_option synthInstance.maxHeartbeats 400000 in
include hr in
theorem fMap_smul (σ : Pi1 A K) (c : proChart A K (Polynomial k)) :
    fMap K Fq ι hgen (σ • c) = r σ • fMap K Fq ι hgen c := by
  apply Subtype.ext
  show ι (σ (c : maxUnram A K)) = r σ (ι c)
  exact hr σ c

end RamanujanPetersson.EtPi1Geo

end


end


