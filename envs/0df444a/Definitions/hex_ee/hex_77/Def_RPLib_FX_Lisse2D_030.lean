-- Prove2me | Definitions.hex_ee.hex_77.Def_RPLib_FX_Lisse2D_030
-- name    : RPLib_FX_Lisse2D_030
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:03:32.853843+00:00
-- url     : https://prove2.me/theorems/ee77a323-00e2-5642-8e5a-8f25be23e4d8
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 030
-- statement:
--   File 030 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
--   * `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
--   * `S4.Def_RP_PicDescent_B3`: S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`
--   * `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
--   * `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
--   * `S4.Def_RP_Kummer_Lev`: S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`
--   * `S4.Def_RP_EtCompact_PushStk`: S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`
--   * `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_CP4a_BdryInf`: S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`
--   * `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
--   * `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
--   * `S4.Def_RP_JacComplete_SecA`: The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)
--   * `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
--   * `S4.Def_RP_JacFrob_Sig`: S4-JacFrob, part Sig: `F-bar` as the union of the levels `F_{lev j}`, and the arithmetic Frobenius `σ`
--   * `S4.Def_RP_DegPoly_Data`: Degree polynomiality, part 2: (D2) in `DegreeData` form (unit S4-DegPoly, L37)
--   * `S4.Def_RP_JacDivisors_B`: S4-JacDivisors B (O3b, O5): change of rings and Serre's easy direction
--   * `S4.Def_RP_JacDivisors_G`: S4-JacDivisors G (O9: Auslander-Buchsbaum, regular local rings are UFDs)
--   * `S4.Def_RP_IntersectB_Pen6`: S4-IntersectB, file Pen6: transport along isomorphisms (L34, B4)
--   * `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
--   * `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
--   * `S4.Def_RP_Cone_ResBdry`: S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level
--   * `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
--   * `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
--   * `S4.Def_RP_CupDuality_Cover`: Curve duality (unit S4-CurveDuality), finite covers of function fields: contraction of places
--   * `S4.Def_RP_GOS_B_Gal`: S4-GOS-B, part Gal: the charts of a Galois extension of function fields
--   * `S4.Def_RP_Swan_GlobAS2`: S4-Swan (K2), part 23: Artin-Schreier covers at `∞`
--   * `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
--   * `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_PerfectCx`: S4-PD umbrella: the perfect complex and the cone in the S3 chart
--   * `S4.Def_RP_Lefschetz_ZFin2`: S4-Lefschetz, L6z (2): `Z¹(π₁^geo, ℤ/N)` is finite (full constant field)
--   * `S4.Def_RP_GOS_B_Cnt`: S4-GOS-B, part Cnt: the twisted Frobenius traces of the perfect complex are `l`-independent point counts
--   * `S4.Def_RP_GOS_B_TowH`: S4-GOS-B, part TowH: the tower identity for a subgroup
--   * `S4.Def_RP_EtPi1Geo_SwB`: S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`
--   * `S4.Def_RP_Swan_GlobASF1`: S4-Swan (K2), part 25: the Artin-Schreier character of a cover and `Sw_∞(L_ψ(f)) = N` (cover level)
--   * `S4.Def_RP_EtOrth_AsDat`: S4-EtOrth, part 11 (COUNT, C1-C2): the Galois data of `L_ψ(f)` over `𝔽_q(T)`
--   * `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_GOS_B_GPt`: S4-GOS-B, part GPt: Lefschetz count on the concrete cover `M ⊇ M^H` (O6c, per point)
--   * `S4.Def_RP_EtOrth_FovLine`: S4-EtOrth, part 10: FOV-LINE
--   * `S4.Def_RP_EtOrth_LineBC`: S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_86.hex_68.Def_RPLib_FX_Lisse2D_023
import Definitions.hex_56.hex_73.Def_RPLib_FX_Lisse2D_024

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 030

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
* `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
* `S4.Def_RP_PicDescent_B3`: S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`
* `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
* `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
* `S4.Def_RP_Kummer_Lev`: S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`
* `S4.Def_RP_EtCompact_PushStk`: S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`
* `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_CP4a_BdryInf`: S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`
* `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
* `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
* `S4.Def_RP_JacComplete_SecA`: The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)
* `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
* `S4.Def_RP_JacFrob_Sig`: S4-JacFrob, part Sig: `F-bar` as the union of the levels `F_{lev j}`, and the arithmetic Frobenius `σ`
* `S4.Def_RP_DegPoly_Data`: Degree polynomiality, part 2: (D2) in `DegreeData` form (unit S4-DegPoly, L37)
* `S4.Def_RP_JacDivisors_B`: S4-JacDivisors B (O3b, O5): change of rings and Serre's easy direction
* `S4.Def_RP_JacDivisors_G`: S4-JacDivisors G (O9: Auslander-Buchsbaum, regular local rings are UFDs)
* `S4.Def_RP_IntersectB_Pen6`: S4-IntersectB, file Pen6: transport along isomorphisms (L34, B4)
* `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
* `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
* `S4.Def_RP_Cone_ResBdry`: S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level
* `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
* `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
* `S4.Def_RP_CupDuality_Cover`: Curve duality (unit S4-CurveDuality), finite covers of function fields: contraction of places
* `S4.Def_RP_GOS_B_Gal`: S4-GOS-B, part Gal: the charts of a Galois extension of function fields
* `S4.Def_RP_Swan_GlobAS2`: S4-Swan (K2), part 23: Artin-Schreier covers at `∞`
* `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
* `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_PerfectCx`: S4-PD umbrella: the perfect complex and the cone in the S3 chart
* `S4.Def_RP_Lefschetz_ZFin2`: S4-Lefschetz, L6z (2): `Z¹(π₁^geo, ℤ/N)` is finite (full constant field)
* `S4.Def_RP_GOS_B_Cnt`: S4-GOS-B, part Cnt: the twisted Frobenius traces of the perfect complex are `l`-independent point counts
* `S4.Def_RP_GOS_B_TowH`: S4-GOS-B, part TowH: the tower identity for a subgroup
* `S4.Def_RP_EtPi1Geo_SwB`: S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`
* `S4.Def_RP_Swan_GlobASF1`: S4-Swan (K2), part 25: the Artin-Schreier character of a cover and `Sw_∞(L_ψ(f)) = N` (cover level)
* `S4.Def_RP_EtOrth_AsDat`: S4-EtOrth, part 11 (COUNT, C1-C2): the Galois data of `L_ψ(f)` over `𝔽_q(T)`
* `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_GOS_B_GPt`: S4-GOS-B, part GPt: Lefschetz count on the concrete cover `M ⊇ M^H` (O6c, per point)
* `S4.Def_RP_EtOrth_FovLine`: S4-EtOrth, part 10: FOV-LINE
* `S4.Def_RP_EtOrth_LineBC`: S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Kummer_Const =====
section

/-!
# S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory

`K` of characteristic `p`, `q = p ^ e` (`e > 0`), `A` any ring with `K = Frac`-like algebra `A → K` (no hypothesis on
`A` is needed: constant extensions are unramified over every `A`).

* `constLevel K p k = K(roots of X^(p^k) - X)` is a finite Galois subextension of `K̄/K` with trivial inertia at every
  prime of the integral closure of `A` (`constLevel_mem_unramSet`): an inertia element `σ` moves a root `s` to a root,
  `σ s - s` is again a root (Frobenius is additive), hence `0` or a unit, and it lies in the prime;
* `mem_maxUnram_of_isConst`: every constant of `K̄` lies in `K_U = maxUnram A K`;
* `exists_zeta`: for `N` prime to `p` there is a primitive `N`-th root of unity `ζ ∈ K_U` which is a constant;
  `zeta_fixed`: `π₁^geo` fixes it; `frobLift_zeta`: an arithmetic Frobenius lift sends `ζ ↦ ζ ^ q`;
* `curveKummerEquiv`: `H¹(U ⊗ 𝔽̄, ZMod N) ≃ rad / (π₁^geo-fixed units)`, and `geomFrobH1_kclass`:
  `F [kchar α] = q • [kchar (φ⁻¹ α)]` for the GEOMETRIC Frobenius of `Def_RP_CurveCoh_Curve` (review R4).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh Polynomial

noncomputable section

section Level

end Level

section Zeta

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
  {e : ℕ} (he : 0 < e) (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0)

include he hN in
/-- `K_U` contains a primitive `N`-th root of unity which is a constant. -/
theorem exists_zeta : ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ N ∧ IsConst (p ^ e) ζ := by
  have : NeZero (N : AlgebraicClosure K) :=
    ⟨by rw [← map_natCast (algebraMap K (AlgebraicClosure K))]; exact (_root_.map_ne_zero _).2 hN⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic N (AlgebraicClosure K))
    (degree_cyclotomic_pos N (AlgebraicClosure K) (NeZero.pos N)).ne'
  have hzp : IsPrimitiveRoot z N := isRoot_cyclotomic_iff.1 hz
  have hpow : z ^ ((p ^ e) ^ Nat.totient N) = z := by
    have h := Nat.ModEq.pow_totient (coprime_q K p N hN (e := e))
    unfold Nat.ModEq at h
    rw [← pow_mod_N hzp, h, pow_mod_N hzp, pow_one]
  have htot : 0 < Nat.totient N := Nat.totient_pos.2 (NeZero.pos N)
  have hmem : z ∈ maxUnram A K := mem_maxUnram_of_isConst A he ⟨_, htot, hpow⟩
  refine ⟨⟨z, hmem⟩, ?_, ⟨_, htot, Subtype.ext hpow⟩⟩
  exact (IsPrimitiveRoot.map_iff_of_injective (ζ := (⟨z, hmem⟩ : maxUnram A K)) (f := (maxUnram A K).val)
    Subtype.val_injective).1 hzp

end Zeta

section Curve

end Curve

end

end Kummer
end RamanujanPetersson


end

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

/-- The ring of functions regular away from `x = ∞` (finite places). -/
abbrev Rfin : Type _ := FunctionField.ringOfIntegers Fq F

/-! ### Norm bridge -/

end FunctionFieldSetup

/-! ## 5. Places, divisors, principal divisors -/

section Divisors

end Divisors

/-! ## 6. The full constant field -/

section ConstantField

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

-- ===== S3.SB_Transport =====
section

/-!
# Transport of places along automorphisms of a function field (obligation O1)

`σ : F ≃ₐ[RatFunc Fq] F` restricts to ring automorphisms of `Rfin` and `Rinf`, hence permutes the
places (`placeMap σ`), preserving degrees and valuations: `v_{σ P} (σ f) = v_P f`. These are the
hypotheses `hτ`, `hπ` of `twisted_stepanov` (SB_Core) for `τ = σ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

open RR

section Generic

end Generic

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- `σ` restricted to the finite integral closure `Rfin`. -/
noncomputable def finEquiv (σ : F ≃ₐ[RatFunc Fq] F) : Places.Rfin Fq F ≃+* Places.Rfin Fq F :=
  ((σ.restrictScalars Fq[X]).mapIntegralClosure :
    integralClosure Fq[X] F ≃ₐ[Fq[X]] integralClosure Fq[X] F).toRingEquiv

@[simp] theorem coe_finEquiv (σ : F ≃ₐ[RatFunc Fq] F) (r : Places.Rfin Fq F) :
    ((finEquiv σ r : Places.Rfin Fq F) : F) = σ r := rfl

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_GalA =====
section

/-!
# S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound

For a function field `E` over `Fq` that is Galois over `K = RatFunc Fq` with group `G`:
* `G` acts on `Rfin Fq E` (`galActRfin`), invariantly over `Fq[X]` (`isInvariant_poly`);
* an `L`-valued point `y` with `y ∘ g = Frob^m ∘ y` has a kernel `P` on which `g f ≡ f ^ (q ^ m)`
  (`valuation_twist_lt`), so twisted Stepanov bounds the number of such points
  (`card_twisted_le`): `N(g) ≤ ℓ0 (q ^ m + (2 g_E + 1) q ^ (m/2))`;
* if `ℓ0 ∣ m`, `N(g) = 0` unless `g` fixes the constant field (`fix_const_of_twist`).
-/

set_option autoImplicit false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

open RR

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

noncomputable instance galActRfin : MulSemiringAction (E ≃ₐ[RatFunc Fq] E) (Places.Rfin Fq E) :=
  inferInstanceAs (MulSemiringAction (E ≃ₐ[RatFunc Fq] E) (integralClosure Fq[X] E))

instance smulCommClass_gal_poly_Rfin : SMulCommClass (E ≃ₐ[RatFunc Fq] E) Fq[X] (Places.Rfin Fq E) :=
  inferInstanceAs (SMulCommClass (E ≃ₐ[RatFunc Fq] E) Fq[X] (integralClosure Fq[X] E))

theorem coe_gal_smul (g : E ≃ₐ[RatFunc Fq] E) (b : Places.Rfin Fq E) :
    ((g • b : Places.Rfin Fq E) : E) = g (b : E) := rfl

theorem gal_algebraMap_Fq (g : E ≃ₐ[RatFunc Fq] E) (c : Fq) : g (algebraMap Fq E c) = algebraMap Fq E c := by
  rw [IsScalarTower.algebraMap_apply Fq (RatFunc Fq) E, AlgEquiv.commutes]

instance smulCommClass_gal_Fq_Rfin : SMulCommClass (E ≃ₐ[RatFunc Fq] E) Fq (Places.Rfin Fq E) where
  smul_comm g c b := by
    apply Subtype.ext
    change g ((c • b : Places.Rfin Fq E) : E) = ((c • (g • b) : Places.Rfin Fq E) : E)
    rw [Subalgebra.coe_smul, Subalgebra.coe_smul, coe_gal_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
      gal_algebraMap_Fq]

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_PicDescent_B3 =====
section

/-!
# S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`

In the setting of part B2 (`hk : constField Fq F = ⊥`, `hdim : [F' : F] = [L : Fq]`, same `x`):
* `isIntegral_Rfin_poly`, `isIntegral_Rinf_Oinf`: `L[x]` and `O_∞(L)` are integral over the rings `Rfin`,
  `Rinf` of `F` inside `F'`;
* `fin_iff`, `inf_iff`: an element `Σ f_j c_j` is integral over `L[x]` (resp. `O_∞(L)`) iff every `f_j` is
  integral over `Fq[x]` (resp. `O_∞(Fq)`) (trace-dual coordinates, `Algebra.isIntegral_trace`);
* `isConstExt`: hence `RR.IsConstExt Fq F L F' pb.basis`; `genusF_eq`, `constField_eq_bot`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places Polynomial RR

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']

theorem isIntegral_Rfin_L (a : L) : IsIntegral (Rfin Fq F) (algebraMap L F' a) :=
  isIntegral_L ((algebraMap Fq[X] (Rfin Fq F)).comp (algebraMap Fq Fq[X]))
    (fun r => (IsScalarTower.algebraMap_apply Fq[X] (Rfin Fq F) F _).symm.trans
      (IsScalarTower.algebraMap_apply Fq Fq[X] F r).symm) a

theorem isIntegral_Rfin_poly (hx : algebraMap F F' (xF Fq F) = xF L F') (p : L[X]) :
    IsIntegral (Rfin Fq F) (algebraMap L[X] F' p) := by
  have hX : IsIntegral (Rfin Fq F) (algebraMap L[X] F' X) := by
    change IsIntegral _ (xF L F')
    rw [← hx]
    have hm : xF Fq F ∈ integralClosure Fq[X] F := isIntegral_algebraMap
    exact isIntegral_algebraMap (R := Rfin Fq F) (A := F') (x := ⟨xF Fq F, hm⟩)
  rw [p.as_sum_range_C_mul_X_pow, map_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  have e : algebraMap L[X] F' (C (p.coeff i)) = algebraMap L F' (p.coeff i) :=
    (IsScalarTower.algebraMap_apply L L[X] F' _).symm
  rw [map_mul, map_pow, e]
  exact (isIntegral_Rfin_L _).mul (hX.pow _)

end Generic

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_B4 =====
section

/-!
# S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field

`Ω` any field over the finite field `Fq` (`q = #Fq`).
* `frobPow Fq Ω n`: the `n`-th power of the arithmetic (`q`-power) Frobenius, `x ↦ x ^ q ^ n`.
* `Lc Fq Ω n`: its fixed field `{x | x ^ q ^ n = x}`; finite for `n ≠ 0`; when `Ω` is algebraically closed it has
  `q ^ n` elements and `[L_n : Fq] = n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Polynomial

section Frob

variable (Fq : Type*) [Field Fq] [Fintype Fq] (Ω : Type*) [Field Ω] [Algebra Fq Ω]

instance finite_Lc (n : ℕ) [NeZero n] : Finite (Lc Fq Ω n) := by
  have : (Lc Fq Ω n : Set Ω) ⊆ (galPoly Fq n).rootSet Ω := fun x hx =>
    (mem_Lc_iff_rootSet Fq Ω (NeZero.ne n)).1 hx
  exact (((galPoly Fq n).rootSet_finite Ω).subset this).to_subtype

noncomputable instance fintype_Lc (n : ℕ) [NeZero n] : Fintype (Lc Fq Ω n) := Fintype.ofFinite _

theorem card_Lc [IsAlgClosed Ω] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (Lc Fq Ω n) = Fintype.card Fq ^ n := by
  classical
  have e : (Lc Fq Ω n : Set Ω) = (galPoly Fq n).rootSet Ω :=
    Set.ext fun x => mem_Lc_iff_rootSet Fq Ω hn
  have hc := card_rootSet_eq_natDegree (K := Ω) (galPoly_separable Fq hn) (IsAlgClosed.splits _)
  rw [natDegree_galPoly Fq hn] at hc
  rw [← hc, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.setCongr e)

variable {Fq Ω} in
theorem isSeparable_of_mem_Lc {n : ℕ} [NeZero n] {x : Ω} (hx : x ∈ Lc Fq Ω n) : IsSeparable Fq x := by
  have hr := (mem_Lc_iff_rootSet Fq Ω (NeZero.ne n)).1 hx
  rw [mem_rootSet] at hr
  exact (galPoly_separable Fq (NeZero.ne n)).of_dvd (minpoly.dvd Fq x hr.2)

/-- A power basis of `L_n` over `Fq`. -/
noncomputable def pbL (n : ℕ) [NeZero n] : PowerBasis Fq (Lc Fq Ω n) :=
  Field.powerBasisOfFiniteOfSeparable Fq (Lc Fq Ω n)

end Frob

section Ext

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]

/-- `F_n = F · L_n` inside `Ω`: the constant field extension of degree `n`. -/
noncomputable def Fc (n : ℕ) : IntermediateField F Ω := IntermediateField.adjoin F (Lc Fq Ω n : Set Ω)

variable {Fq F Ω} in
theorem mem_Fc_of_mem_Lc {n : ℕ} {x : Ω} (hx : x ∈ Lc Fq Ω n) : x ∈ Fc Fq F Ω n :=
  IntermediateField.subset_adjoin F _ hx

section FF

end FF

end Ext

end RamanujanPetersson.PicDescent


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

variable (x0 G)

variable {x0 G} {b : (geomPtAt x0).point.fiber.obj V} {m : stalk Λ G x0}

theorem orbFun_val (hst : ∀ σ : Gal x0, (galAct x0 σ).app V b = b → galRep Λ G x0 σ m = m) (σ : Gal x0) :
    orbFun x0 G b m ((galAct x0 σ).app V b) = galRep Λ G x0 σ m := by
  have h : ∃ τ : Gal x0, (galAct x0 τ).app V b = (galAct x0 σ).app V b := ⟨σ, rfl⟩
  unfold orbFun
  rw [dif_pos h]
  have hτ := Classical.choose_spec h
  have hfix : (galAct x0 (σ⁻¹ * Classical.choose h)).app V b = b := by
    rw [galAct_mul, hτ, ← galAct_mul, inv_mul_cancel, galAct_one]
  rw [← mul_inv_cancel_left σ (Classical.choose h), galRep_mul_apply, hst _ hfix]

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_SpInj =====
section

/-!
# S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective

`j : U ⟶ Spec A` an open immersion (`U` nonempty), `G` a locally constant sheaf on `U`.

* `openPtIso j u0 : (geomPtAt (j u0)).point ≅ comapPt j (geomPtAt u0)` (residue fields agree along `j`).
* **`push_eq_zero`**: a section of `j_* G` over `W` whose germs at all lifts of `geomPtAt (j u0)` vanish is zero
  (`u0` generic in `U`): through `pushFib` these are germs of `G` at lifts of `geomPtAt u0`, then
  `GenUniq.eq_zero_of_germ`.
* `exists_gen_open`: the generic point of `Spec A` is `j u0` for a generic point `u0` of `U`.
* `exists_chart_lift` (chart with one generic prime + lifted fibre point), `spEta_nat` (naturality of `spEta` on
  fibre points), `germ_spEta_restr`, `restr_zero_of_uniq`, `exists_restr_zero`.
* **`spEta_injective`**: a germ `y` at `(W, a)` with zero specialized germ: shrink `W` to a chart with one generic
  point (`Chart.exists_chart`); all lifts of `η̄` through it are one `Gal(η)`-orbit (`exists_galAct_eq_of_pt`), so all
  generic germs vanish (`Trans.galRep_germ`), so `y = 0` there (`push_eq_zero`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GPtIso

section Push

end Push

section Orbit

end Orbit

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A] {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

/-- On a chart with one generic prime, a section of `j_* G` with one vanishing generic germ is zero. -/
theorem restr_zero_of_uniq [Nonempty U] {Λ : Type} [CommRing Λ] {G : EtSh Λ U} (hG : IsLocConst Λ G)
    {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap A B) = ⊥ →
      P₂.asIdeal.comap (algebraMap A B) = ⊥ → P₁ = P₂)
    (b₀ : (geomPtAt (GenBr.genPt A)).point.fiber.obj (LT.specEt A B))
    (z : ((push j Λ).obj G).obj.obj (op (LT.specEt A B)))
    (hz : ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber (LT.specEt A B) b₀ ((push j Λ).obj G).obj).hom z = 0) :
    z = 0 := by
  obtain ⟨u0, hu0, hgen⟩ := exists_gen_open A j
  have key : ∀ x : Spec (CommRingCat.of A), x = GenBr.genPt A →
      ∀ b : (geomPtAt x).point.fiber.obj (LT.specEt A B),
        ((geomPtAt x).point.toPresheafFiber (LT.specEt A B) b ((push j Λ).obj G).obj).hom z = 0 := by
    rintro x rfl b
    exact germs_zero_of_uniq A ((push j Λ).obj G) huniq b₀ z hz b
  exact push_eq_zero j u0 hgen hG (LT.specEt A B) z (key _ hu0)

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_StkEq =====
section

/-!
# S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`

`k = k̄`, `A` a normal noetherian domain of finite type over `k`, `t` a closed point of `Spec A`, `j : U ⟶ Spec A` a
nonempty open, `G` lisse on `U`, `M = (j_* G)_η̄` the generic stalk with its `Gal(η)`-action, `II A t` the inertia
group at `t` (SpInv).

* `invII A t F`: the `II A t`-invariants of the generic stalk of `F`.
* `spInv`: the specialization map `F_t̄ → F_η̄` into the invariants (C2: `galRep_spEta`).
* **`stalkEquiv`** (b2): for `F = j_* G` it is a linear equivalence (C3 `spEta_injective`, C4 `fixed_mem_range`).
* `stalkEquiv_germ` (C5): on germs of sections it is the generic germ (`spEta_germ`); for a section over `Spec A`
  (i.e. `y ∈ H⁰(U, G)`) this is the inclusion `M^{π₁} ⊆ M^{II}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) {Λ : Type} [CommRing Λ]

theorem mem_invII (F : EtSh Λ (Spec (CommRingCat.of A))) (m : stalk Λ F (GenBr.genPt A)) :
    m ∈ invII A t F ↔ ∀ σ ∈ II A t, galRep Λ F (GenBr.genPt A) σ m = m :=
  Iff.rfl

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_GenTr =====
section

/-!
# S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point

* `galTrEquiv g y : Gal (g y) ≃* Gal y`: the Galois transport `GalTr.galTr` along an open immersion is bijective;
* `chainIso j' i Λ G η : (j'_* i^* G)_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and `η : U'`,
  with **`chainIso_stalkAut`** (Galois equivariance);
* `exists_gen`: for open immersions of a nonempty `U'` into spectra of domains there is `η` mapping to both generic
  points; `genIso`, `genGal` and **`genIso_galRep`**: the generic stalks are equivariantly isomorphic;
* `invH ρ H` (invariants under a subgroup), `invEquiv` (transport along an equivariant isomorphism) and
  **`stalkEquivGen j G hG s hs`**: for `j : Spec A ⟶ P¹` an open immersion and `s` a closed point,
  `(j_* G)_s̄ ≃ (G_η̄)^{θ(II)}` with `II` the inertia subgroup of `Gal(η̄_{A¹})` at the point `p1Pt k s` of the chart.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

end Equiv

section Chain

end Chain

section Gen

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

omit [IsAlgClosed k] in
theorem invII_eq (s : P1 k) (F : EtSh Λ (A1 k)) :
    invII (Polynomial k) (p1Pt k s) F = invH (galRep Λ F (GenBr.genPt (Polynomial k))) (II (Polynomial k) (p1Pt k s)) :=
  rfl

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_PicDescent_D4b =====
section

/-!
# S4-PicDescent, part D4b: contraction of places for a constant field extension

For `h : RR.IsConstExt Fq F L F' c`: the ring pairs `Rfin(F) → Rfin(F')`, `Rinf(F) → Rinf(F')` (`algFin`, `algInf`,
towers), `contract : Place L F' → Place Fq F`, `ord_contract` (orders agree), the finite fibres `fibre h P`
(`mem_fibre`), `sum_deg_fibre` (`Σ_{P' | P} deg_L P' = deg P`), `exists_contract_eq`,
the Galois action on places `plE h τ` with `contract_plE`, `ord_plE`, `exists_plE_of_contract_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places

section ConstPlaces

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

variable (Fq F) in
theorem injFin : Function.Injective (algebraMap (Rfin Fq F) F) := Subtype.val_injective

end ConstPlaces

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_Kummer_Lev =====
section

/-!
# S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`

`A = Rfin(F)`, `K = F`, `F_m = Fc Fq F K̄ m ⊆ K̄ = AlgebraicClosure F`.

* `valuation_comap`: valuations are transported along a ring isomorphism of Dedekind domains that commutes with the maps to
  a common fraction field.
* `isIntegral_iff_mem_Rfin` (constant field extension `F'/F`): `x ∈ F'` is integral over `Rfin(F)` iff `x ∈ Rfin(F')`.
* `Fc_eq_constLevel`: `F_m = constLevel F p (e m)` when `#Fq = p ^ e`; `Fc_mem_unramSet`.
* `perfect_Rfin`: residue fields of `Rfin(F)` at maximal ideals are perfect (finite).
* `forall_dvd_ord_iff`: for `a ∈ F_m^×` and `N` invertible: `N ∣ ord_v a` at every finite place `v` of `F_m` iff every
  `N`-th root of `a` lies in `K_U = maxUnram (Rfin F) F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain
open scoped Polynomial

namespace RamanujanPetersson
namespace Kummer

noncomputable section

section Transport

end Transport

section Generic

open PicDescent Places

end Generic

section GenericLev

end GenericLev

section Lev

open PicDescent Places

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F} {p e : ℕ} [Fact p.Prime] [CharP F p]

/-- The constant level `F_m` is `constLevel F p (e m)` (with `#Fq = p ^ e`). -/
theorem Fc_eq_constLevel (hq : Fintype.card Fq = p ^ e) {m : ℕ} (hm : 0 < e * m) :
    Fc Fq F (AlgebraicClosure F) m = constLevel F p (e * m) := by
  have hS : ((Lc Fq (AlgebraicClosure F) m : IntermediateField Fq (AlgebraicClosure F)) : Set (AlgebraicClosure F)) =
      ((Polynomial.X : F[X]) ^ (p ^ (e * m)) - Polynomial.X).rootSet (AlgebraicClosure F) := by
    ext x
    rw [SetLike.mem_coe, mem_Lc, Polynomial.mem_rootSet, hq, ← pow_mul]
    simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
    constructor
    · intro h
      exact ⟨FiniteField.X_pow_card_sub_X_ne_zero F (one_lt_pow_p (p := p) hm), h⟩
    · intro h
      exact h.2
  rw [Fc, constLevel, hS]

end Lev

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_PushStk =====
section

/-!
# S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`

* **`pushStkIso j u F : (j_* F)_{j u} ≅ F_u`** for an open immersion `j` (`resTrIso⁻¹` and the counit iso),
  `pushStkIso_hom`, **`pushStkIso_natural`**;
* `isClosed_of_not_mem_range`: for a nonempty open `j : Spec A ⟶ P¹`, every point off the image is closed.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.PushStk

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.SpPr

section Gen

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u : U)

/-- **Naturality of `pushStkIso`.** -/
theorem pushStkIso_natural {F F' : EtSh Λ U} (φ : F ⟶ F') :
    ((geomPtAt (j u)).stalkF Λ).map ((push j Λ).map φ) ≫ (pushStkIso j u F').hom =
      (pushStkIso j u F).hom ≫ ((geomPtAt u).stalkF Λ).map φ := by
  have n1 := resTrIso_inv_natural j u ((push j Λ).map φ)
  have n2 : ((geomPtAt u).stalkF Λ).map ((res j Λ).map ((push j Λ).map φ)) ≫
      ((geomPtAt u).stalkF Λ).map ((resAdj j Λ).counit.app F') =
      ((geomPtAt u).stalkF Λ).map ((resAdj j Λ).counit.app F) ≫ ((geomPtAt u).stalkF Λ).map φ := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ ((resAdj j Λ).counit.naturality φ)
  rw [pushStkIso_hom, pushStkIso_hom]
  exact paste2 n1 n2

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.PushStk

end

end

-- ===== S4.Def_RP_Kummer_PicMap =====
section

/-!
# S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`

Session 10 (compiled). `Psi hk N α = [div(α ^ N) / N]`; parabolic radicals have `N ∣ ord` everywhere
(`dvd_ord_of_par`: finite places by Lev, infinite places by InfMain); `Psi_mul`, `Psi_congr` (depends only on the class),
`Psi_mem`, `mem_fixUnits_of_Psi_eq_zero` (kernel), `exists_Psi_eq` (surjective), `exists_kummerPicEquiv`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial PicDescent Places

noncomputable section

section Generic

end Generic

section Curve

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem kFc_ne_zero {m : ℕ} {a : Fc Fq F (AlgebraicClosure F) m} {x : AlgebraicClosure F}
    (h : (a : AlgebraicClosure F) = x) (hx : x ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hx (h.symm.trans (ZeroMemClass.coe_zero _))

section PsiMap

end PsiMap

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CP4a_BdryInf =====
section

/-!
# S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`

For the chart `Rinf` at infinity of a function field `F/𝔽_q`, with `𝔽_{q^m} ⊆ K_U` for all `m` (`hζc`):
* `good_inf`: residue rings of boundary primes are finite of `q`-power order.
* `card_fix_inf`: `#{s | τ^m s = s} = #Hom_{𝔽_q}(Rinf, 𝔽_{q^m})` for the true boundary permutation `τ` of `φ⁻¹`.
* `numPoints_eq_add_fix`: `N_m = #U(𝔽_{q^m}) + #{s | τ^m s = s}`, `#U(L) := #Hom_{𝔽_q}(Rfin, L)`, `[L : 𝔽_q] = m`.
* `lefschetz_count`: `Tr(F^m | H²_c) - Tr(F^m | H¹_c) = #U(𝔽_{q^m})` in `ℤ/l^n` (Core B as a hypothesis).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover

noncomputable section

section BdryInf

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e)
variable {N : ℕ} [NeZero N]
variable (hζc : ∀ a, 0 < a → ∃ z : maxUnram (Rfin Fq F) F, IsPrimitiveRoot z ((p ^ e) ^ a - 1))

include hq hζc in
theorem exists_prim_level (m : ℕ) (hm : 0 < m) :
    ∃ z : maxUnram (Rfin Fq F) F, IsPrimitiveRoot z (Fintype.card Fq ^ m - 1) := by
  rw [hq]
  exact hζc m hm

end BdryInf

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_FrobLift =====
section

/-!
# S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist

For a function field `F/𝔽_q` (`q = p ^ e`) with `constField = 𝔽_q`:
* `cast_ne_zero_of_not_dvd`, `isUnit_cast_Rfin`, `isUnit_cast_Rinf`: `N = l ^ n` with `l ∤ q` is a unit;
* `exists_zeta_geo`: a primitive `N`-th root of unity `ζ ∈ K_U` fixed by `π₁^geo`;
* `exists_zeta_level`: primitive `(q ^ a - 1)`-th roots of unity in `K_U`;
* `exists_frobLift`: there is `φ ∈ π₁(U)` with `φ x = x ^ q` on all constants (a compactness argument over the
  closed sets `T_m = {σ | σ x = x ^ q whenever x ^ (q ^ m) = x}`, each nonempty by lifting `frobF` on `F_m`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places PicDescent CurveCoh Kummer GalCover

noncomputable section

section FrobSet

end FrobSet

section Exist

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p]

theorem isUnit_cast_Rfin {N : ℕ} (hN : (N : F) ≠ 0) : IsUnit (N : Rfin Fq F) := by
  have h : (N : Fq) ≠ 0 := by
    intro h0
    apply hN
    rw [← map_natCast (algebraMap Fq F), h0, map_zero]
  have h1 := (Ne.isUnit h).map (algebraMap Fq (Rfin Fq F))
  rwa [map_natCast] at h1

end Exist

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacComplete_Sep2 =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)

* `fp K F p`: the field of `p`-th powers of `F`, as an intermediate field over the perfect field `K`;
* `adjoin_fp_eq_top`, `finrank_fp_le`: `F = F^p⟮x⟯` and `[F : F^p] ≤ p` when `F / K⟮x⟯` is separable;
* `exists_sum_pow`: every `y` is `Σ_{r<p} h^r c_r^p` when a valuation has `v h = exp (-1)`;
* `mem_range_of_sum_pow`, `isSeparable_of_sum_pow`: then `F` is separable over `K⟮h⟯`;
* **`isSeparable_adjoin_of_val`**: `F / K⟮h⟯` is separable for every `h` of valuation `exp (-1)` (any
  characteristic, `K` perfect, `F` finite separable over `K⟮x⟯`, `h` transcendental).
-/

set_option autoImplicit false

open IntermediateField Polynomial Module
open scoped WithZero

universe u

namespace RamanujanPetersson.JacComplete

section Fp

variable (K : Type*) (F : Type u) [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime]
  [CharP K p] [PerfectRing K p] [CharP F p]

theorem finrank_fp_eq (x : F) [Algebra.IsSeparable K⟮x⟯ F] :
    finrank (fp K F p) F = (minpoly (fp K F p) x).natDegree := by
  rw [← IntermediateField.adjoin.finrank (isIntegral_fp K F p x), adjoin_fp_eq_top K F p x,
    IntermediateField.finrank_top']

end Fp

section Pinsep

end Pinsep

section Main

end Main

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_SecA =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)

* `ord_add_eq_of_lt'`: strict ultrametric equality for `Place.ord`.
* `cnt_eq_ord`: `cnt` at `ptP φ` is the order of `incB`.
* `exists_cnt_eq_one`: a uniformizer at a closed point; `finite_zero`: finitely many zeros.
* `exists_avoid`: prime avoidance: an element vanishing at `φ0` but at no point of a finite `S ∌ φ0`.
* **`exists_simple`**: for every closed point `φ0` of `Rfin` there is `g ≠ 0` with `φ0 g = 0` and only simple
  zeros (`g = t + μ (t·t + w·w·w)`, `t` a uniformizer at `φ0`, `w` vanishing at `φ0` but not at the other zeros of `t`,
  `μ` generic for the fibres of `(t·t + w·w·w)/t`, which has a simple zero at `φ0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Rfin)
open RamanujanPetersson.JacLaw

section SecA

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable [IsAlgClosed K]

theorem exists_avoid (φ0 : Rfin K F →ₐ[K] K) (S : Finset (Rfin K F →ₐ[K] K)) (hS : φ0 ∉ S) :
    ∃ w : Rfin K F, φ0 w = 0 ∧ ∀ φ ∈ S, φ w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : ((RingHom.ker φ0 : Ideal (Rfin K F)) : Set (Rfin K F)) ⊆
      ⋃ φ ∈ (↑S : Set (Rfin K F →ₐ[K] K)), ((RingHom.ker φ : Ideal (Rfin K F)) : Set (Rfin K F)) := by
    intro w hw
    obtain ⟨φ, hφ, hφw⟩ := hcon w (RingHom.mem_ker.1 hw)
    exact Set.mem_iUnion₂.2 ⟨φ, hφ, RingHom.mem_ker.2 hφw⟩
  obtain ⟨φ, hφ, hle⟩ := (Ideal.subset_union_prime (s := S)
    (f := fun φ : Rfin K F →ₐ[K] K => RingHom.ker φ) φ0 φ0
    (fun i _ _ _ => RingHom.ker_isPrime i)).1 hsub
  apply hS
  have e : φ = φ0 := by
    refine AlgHom.ext fun b => ?_
    have hb : b - algebraMap K (Rfin K F) (φ0 b) ∈ RingHom.ker φ0 := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have h1 : φ (b - algebraMap K (Rfin K F) (φ0 b)) = 0 := RingHom.mem_ker.1 (hle hb)
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h1
    exact h1
  rw [← e]
  exact hφ

end SecA

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_SecB =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)

* `card_of_cnt_le_one`: converse of `div_of_card`: if all zeros of `s` are simple, `#Z = deg Hn`.
* `exactPoleH_of_nonpos`: no zeros at infinity gives `ExactPoleH s (poleDiv s)`.
* `ord_inr_prod`: `q(x) = ∏_{c ∈ Λ} (x - c)` has a pole of order `≥ #Λ` at every infinite place.
* `secOf g Λ := g · q_Λ(x)`; **`exists_secOf`**: for `g ≠ 0` with simple zeros, for all large generic `Λ`,
  `secOf g Λ` has exact poles, only simple zeros, and zero set `Z(g) ∪ {x ∈ Λ}`.
* **`exists_secP`**: through every closed point there is such a family of sections.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Rfin)
open RamanujanPetersson.JacLaw

section SecB

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- `g · ∏_{c ∈ Λ} (x - c)`. -/
noncomputable def secOf (g : Rfin K F) (Λ : Finset K) : Rfin K F :=
  g * algebraMap K[X] (Rfin K F) (∏ c ∈ Λ, (X - C c))

end SecB

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJConv =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`

`F' = SynF K F c0` has coordinate `x' = 1/(x - c0)`. Every `w ∈ Rfin K F` has `x'^n w ∈ Rfin K F'`
(`exists_uc_pow_mul_chartRing`), so a `K`-point `e'` of `Rfin K F'` with `e'(x') ≠ 0` gives the `K`-point
`tpH e' : w ↦ e'(x'^n w)/e'(x')^n` of `Rfin K F` (`tp_eq`: independent of `n`), with the same place
(`synPlace_tpH`). `convSym`: a map `Sym^n(Rfin F') → R` with `N(x')` a unit becomes `Sym^n(Rfin F) → R`
(`liftPts`), with `divMap_Zdiv_convSym` for the divisors of its points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Rfin)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym

universe u

section AJConv

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

variable (K F) in
/-- The coordinate `x'` of the chart synonym, as an element of its ring of `x'`-integers. -/
noncomputable abbrev xS : Rfin K (SynF K F c0) := algebraMap K[X] (Rfin K (SynF K F c0)) X

theorem coe_xS : ((xS K F c0 : Rfin K (SynF K F c0)) : SynF K F c0) =
    synEquiv K F c0 (uc (algebraMap K[X] F X) c0) :=
  synAlg_X K F c0

variable [IsAlgClosed K]

theorem sub_eq_algebraMap : algebraMap K[X] F X - algebraMap K F c0 =
    algebraMap (Rfin K F) F (algebraMap K[X] (Rfin K F) (X - C c0)) := by
  show _ = algebraMap K[X] F (X - C c0)
  rw [map_sub, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

section ConvSym

end ConvSym

end AJConv

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJGen =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`

* `exists_pool`: arbitrarily large finite sets of points off the roots of `b(x)`.
* `PtY K F c0` (points of `B' = Rfin F'` off `x = ∞`), `tpY` (their `F`-points, injective).
* `goodY_ext`: nonspecial `b`-generic sets of such points extend off any finite set.
* `symPt_convPt_eq`: the converted point depends only on the support.
* **`exists_piece_through`**: every closed point `Q0` of `B'` lies on some piece `Spec LocR c0 D c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Rfin)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section AJGen

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K)

variable (K F) in
/-- Points of `B' = Rfin F'` off `x = ∞`. -/
abbrev PtY : Type u := {e : Rfin K (SynF K F c0) →ₐ[K] K // e (xS K F c0) ≠ 0}

end AJGen

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacFrob_Sig =====
section

/-!
# S4-JacFrob, part Sig: `F-bar` as the union of the levels `F_{lev j}`, and the arithmetic Frobenius `σ`

* `Lc_le_kbar`, `Fc_le_Fbar`, `exists_lev_of_mem_kbar`, `exists_lev_of_mem_Fbar`: `k-bar = ⋃ L_{lev j}` and
  `F-bar = ⋃ F_{lev j}`; `Kc j` (the level `F_{lev j}` as an `F`-subalgebra of `Ω`) is directed, and
  `Kc i ≤ Kc j → i ≤ j` (degrees).
* `sig : F-bar ≃ₐ[F] F-bar`, glued from the level Frobenii `frobF` (`Subalgebra.iSupLift`):
  `coe_sig_of_mem` (on `F_{lev j}` it is `frobF` of that level) and `sig_algebraMap_kbar` (`c ↦ c ^ q` on `k-bar`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial RamanujanPetersson.PicDescent Places

section Lev

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]

theorem Lc_le_kbar (n : ℕ) [NeZero n] : Lc Fq Ω n ≤ kbar Fq Ω := fun _ hx =>
  mem_algebraicClosure_iff'.2 (isSeparable_of_mem_Lc hx).isIntegral

/-- The level `F_{lev j}` as an `F`-subalgebra of `Ω`. -/
noncomputable abbrev Kc (j : ℕ) : Subalgebra F Ω := (Fc Fq F Ω (lev j)).toSubalgebra

end Lev

section Sig

end Sig

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_DegPoly_Data =====
section

/-!
# Degree polynomiality, part 2: (D2) in `DegreeData` form (unit S4-DegPoly, L37)

For `R = ℤ[X]` (where `c F` is the class of `F(π_J)^* D` and `deg F` the degree of `F(π_J)`), the quadratic-relation
data of `Def_RP_DegPoly` gives the fields `deg_one`, `deg_natCast` and `deg_poly` of `JacAlg.DegreeData`.
`degreeDataOfQuad` assembles a `DegreeData` from that data together with (D1) multiplicativity and (D3).
-/

set_option autoImplicit false

namespace RamanujanPetersson.DegPoly

open Polynomial RamanujanPetersson.JacAlg

variable {A : Type*} [AddCommGroup A] {M : Type*} [AddCommGroup M] {g : ℕ}

theorem degreeDataOfQuad_deg (π : Module.End ℤ A) (g p : ℕ) (I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ)
    (c : ℤ[X] → M) (deg : ℤ[X] → ℕ) (hD : I (fun _ => c 1) ≠ 0)
    (hproj : ∀ F, I (fun _ => c F) = deg F * I (fun _ => c 1))
    (hquad : ∀ F G : ℤ[X], ∃ e : M, ∀ n : ℤ,
      c (n * F + G) - (n ^ 2 • c F + n • e + c G) ∈ numKer I)
    (hzero : c 0 ∈ numKer I)
    (deg_mul : ∀ F G : ℤ[X], deg (F * G) = deg F * deg G)
    (deg_eq_zero_iff : ∀ F : ℤ[X], deg F = 0 ↔ (LinearMap.ker (aeval π F) : Set A).Infinite)
    (deg_eq_card_ker : ∀ F : ℤ[X], ¬ (p : ℤ) ∣ F.coeff 0 →
      deg F = Nat.card (LinearMap.ker (aeval π F))) :
    (degreeDataOfQuad π g p I c deg hD hproj hquad hzero deg_mul deg_eq_zero_iff deg_eq_card_ker).deg = deg :=
  rfl

end RamanujanPetersson.DegPoly


end

-- ===== S4.Def_RP_JacDivisors_B =====
section

/-!
# S4-JacDivisors B (O3b, O5): change of rings and Serre's easy direction
* `hasPDLT_restrict`: if `x` is `R`-regular and `E` is an `R ⧸ (x)`-module with `pd < n + 1`, then
  `pd_R E < n + 2`.
* `exists_hasPDLT_of_isRegularLocalRing`: over a regular local ring every finite module has finite
  projective dimension.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal
open scoped Pointwise

universe u

variable {R : Type u} [CommRing R]

/-- O5: every finite module over a regular local ring has finite projective dimension. -/
theorem exists_hasPDLT_of_isRegularLocalRing [IsRegularLocalRing R] (M : ModuleCat.{u} R)
    [Module.Finite R M] : ∃ n : ℕ, HasProjectiveDimensionLT M n :=
  exists_hasPDLT_of_spanFinrank _ R rfl M inferInstance

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_G =====
section

/-!
# S4-JacDivisors G (O9: Auslander-Buchsbaum, regular local rings are UFDs)
* `invertible_of_forall_isMaximal`: a nonzero ideal of a domain that is principal near every
  maximal ideal is an invertible module.
* `exists_dvd_of_ufd_localization`: a height-one prime `p` is principal near `Q` when `R_Q` is a UFD.
* `uniqueFactorizationMonoid_of_isRegularLocalRing` (O9).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal

universe u

variable {R : Type u} [CommRing R]

/-- O9 core: for `x ∈ m \ m²` and a height-one prime `p ∌ x`, `p R_x` is principal, provided every
`R_Q` with `Q ≠ m` is a UFD. -/
theorem isPrincipal_map_away [IsRegularLocalRing R] {x : R} (hx0 : x ≠ 0)
    (hxm : x ∈ maximalIdeal R) (p : Ideal R) [p.IsPrime] (hp : p.height = 1)
    (hQ : ∀ (Q : Ideal R) [Q.IsPrime], x ∉ Q →
      UniqueFactorizationMonoid (Localization.AtPrime Q)) :
    (p.map (algebraMap R (Localization.Away x))).IsPrincipal := by
  have : IsDomain (Localization.Away x) := IsLocalization.Away.isDomain _ hx0
  have hinjA := IsLocalization.injective (Localization.Away x)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)
  have hInv : Module.Invertible (Localization.Away x)
      (p.map (algebraMap R (Localization.Away x))) := by
    refine invertible_of_forall_isMaximal _ fun M hM => ?_
    have hxQ : x ∉ M.comap (algebraMap R (Localization.Away x)) := fun h =>
      hM.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit x))
    have := hQ _ hxQ
    obtain ⟨a, ha, ha0, s, hs, hdiv⟩ :=
      exists_dvd_of_ufd_localization p hp (M.comap (algebraMap R (Localization.Away x)))
    refine ⟨algebraMap R _ a, Ideal.mem_map_of_mem _ ha, (map_ne_zero_iff _ hinjA).mpr ha0,
      algebraMap R _ s, hs, fun y hy => ?_⟩
    refine Submodule.span_induction (fun g hg => ?_) ?_ (fun u v _ _ hu hv => ?_)
      (fun c u _ hu => ?_) hy
    · obtain ⟨h, hh, rfl⟩ := hg
      rw [← map_mul]
      exact map_dvd _ (hdiv h hh)
    · simp
    · rw [mul_add]
      exact dvd_add hu hv
    · rw [smul_eq_mul, mul_left_comm]
      exact Dvd.dvd.mul_left hu c
  obtain ⟨n, hn⟩ := exists_hasPDLT_of_isRegularLocalRing (ModuleCat.of R p)
  have hn' : HasProjectiveDimensionLT (ModuleCat.of R p) (n + 1) :=
    hasProjectiveDimensionLT_of_ge _ n (n + 1) (by omega)
  have h1 : HasFFR R n p := hasFFR_of_hasPDLT n (ModuleCat.of R p) inferInstance hn'
  have h2 := hasFFR_of_isLocalizedModule (Submonoid.powers x) (Localization.Away x) n p h1 _
    (p.toLocalized' (Localization.Away x) (Submonoid.powers x)
      (Algebra.linearMap R (Localization.Away x)))
  have h3 : HasFFR (Localization.Away x) n (p.map (algebraMap R (Localization.Away x))) :=
    h2.of_equiv (LinearEquiv.ofEq _ _
      (Ideal.localized'_eq_map (Localization.Away x) (Submonoid.powers x) p))
  have : Module.IsStablyFree (Localization.Away x)
      (p.map (algebraMap R (Localization.Away x))) := isStablyFree_of_hasFFR n _ h3
  have := Module.free_of_isStablyFree_of_invertible (Localization.Away x)
    (p.map (algebraMap R (Localization.Away x)))
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp this
  refine ⟨⟨(e.symm 1 : Localization.Away x), le_antisymm (fun y hy => ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (e.symm 1).2)⟩⟩
  rw [Submodule.mem_span_singleton]
  refine ⟨e ⟨y, hy⟩, ?_⟩
  have he : e.symm (e ⟨y, hy⟩) = e ⟨y, hy⟩ • e.symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [e.symm_apply_apply] at he
  exact (congrArg Subtype.val he).symm

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_IntersectB_Pen6 =====
section

/-!
# S4-IntersectB, file Pen6: transport along isomorphisms (L34, B4)

* `flat_isFinite_len`: a closed subscheme with finite support inside an affine open is finite
  and flat over `k`.
* `len_comap_iso`, `len_comap_iso'`: the length is unchanged by pulling back along an
  automorphism over `Spec k`.
* `assSet_comap_iso`: associated points move with an isomorphism.
(Pullback of ideal sheaves preserves `⊔` for every morphism: Mathlib's
`Scheme.IdealSheafData.comap_sup`.)
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Len

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

/-- (T2) The length is unchanged by pulling back along an automorphism over `Spec k`. -/
theorem len_comap_iso [LocallyOfFiniteType A.hom] (J : A.left.IdealSheafData)
    (V : A.left.affineOpens) (hV : (J.support : Set A.left) ⊆ V)
    (hfin : (J.support : Set A.left).Finite) (e : A.left ⟶ A.left) [IsIso e]
    (he : e ≫ A.hom = A.hom) : len A (J.comap e) = len A J := by
  obtain ⟨h1, h2⟩ := flat_isFinite_len A J V hV hfin
  have hc : (J.comap e).subschemeι ≫ A.hom =
      ((J.comapIso e).hom ≫ pullback.snd e J.subschemeι) ≫ J.subschemeι ≫ A.hom := by
    rw [← Scheme.IdealSheafData.comapIso_hom_fst J e]
    simp only [Category.assoc]
    rw [← pullback.condition_assoc, he]
  show Scheme.Hom.finrank _ (pt0 k) = Scheme.Hom.finrank _ (pt0 k)
  rw [hc, Scheme.Hom.finrank_comp_left_of_isIso]

/-- (T2') The same on a group scheme over an algebraically closed field (no chart needed). -/
theorem len_comap_iso' [GrpObj A] [IsAlgClosed k] [LocallyOfFiniteType A.hom]
    [IrreducibleSpace A.left] (J : A.left.IdealSheafData)
    (hfin : (J.support : Set A.left).Finite) (e : A.left ⟶ A.left) [IsIso e]
    (he : e ≫ A.hom = A.hom) : len A (J.comap e) = len A J := by
  obtain ⟨V, hV⟩ := exists_affine_mem A hfin.toFinset
  exact len_comap_iso A J V (fun x hx => hV x (hfin.mem_toFinset.mpr hx)) hfin e he

end Len

section AssIso

end AssIso

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_ThetaSquare_PlusC =====
section

/-!
# Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`

The plus-curve is placed on `R1 c0 := B_{c0} ⊔ Rfin ⊆ F`, which is both the localization of the chart ring
`B_{c0}` at `x' = 1/(x - c0)` (`isLocalization_bc_R1`) and the localization of `Rfin` at `x - c0`
(`isLocalization_rfin_R1`); both inclusions are open immersions on spectra. Also `Sym¹ B ≃ B` (`sym1Equiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial AlgebraicGeometry

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Rfin)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete

universe u

section Sym1

end Sym1

section PlusC

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

theorem rfin_mem_R1 (w : Rfin K F) : (w : F) ∈ R1 F c0 :=
  (le_sup_right : (FunctionField.ringOfIntegers K F).restrictScalars K ≤ R1 F c0) w.2

/-- `Rfin → R1`. -/
noncomputable def inclR : Rfin K F →ₐ[K] R1 F c0 :=
  (IsScalarTower.toAlgHom K (Rfin K F) F).codRestrict (R1 F c0) (rfin_mem_R1 c0)

noncomputable instance algRR1 : Algebra (Rfin K F) (R1 F c0) := (inclR c0).toRingHom.toAlgebra

variable (F) in
/-- `x' = 1/(x - c0)` in `B_{c0}`. -/
noncomputable def uc0 : Bc F c0 :=
  ⟨uc (algebraMap K[X] F X) c0, polyA_le_chartRing _ _ (uc_mem_polyA _ (Finset.mem_singleton_self c0))⟩

variable (F) in
/-- `x - c0` in `Rfin`. -/
noncomputable def xcR : Rfin K F := algebraMap K[X] (Rfin K F) (X - C c0)

theorem coe_xcR : ((xcR F c0 : Rfin K F) : F) = algebraMap K[X] F X - algebraMap K F c0 := by
  change algebraMap K[X] F (X - C c0) = _
  rw [map_sub, IsScalarTower.algebraMap_apply K K[X] F c0, Polynomial.algebraMap_eq]

theorem uc_mem_bc : uc (algebraMap K[X] F X) c0 ∈ Bc F c0 := (uc0 F c0).2

end PlusC

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_Cone_LevProd =====
section

/-!
# S4-PD (4), E4B part 1: the product formula at a finite level

For a function field `F / Fq` (S3 setting) and a finite separable level `M / F` inside `F̄`, the places of `M` are
the primes of `B_M = integralClosure (Rfin Fq F) M` (finite) and `B∞_M = integralClosure (Rinf Fq F) M` (over `∞`).
* `valuation_equiv'`, `card_equiv'`: valuations and residue cardinalities are transported along a ring isomorphism of
  Dedekind domains with the same fraction field.
* `finEquivM`, `infEquivM`: `Rfin Fq M ≃+* B_M` and `Rinf Fq M ≃+* B∞_M` (same carrier in `M`).
* `dvd_sum_bdry` (residue sum at a level): if `N ∣ v_y(f)` at every finite place, every finite residue field has
  cardinality `(q^m)^k` and every boundary residue field has cardinality `q^m`, then `N ∣ Σ_w v_w(f)` over the
  boundary places. From the S3 product formula `degS_fin_add_degS_inf` for `M`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Residue

noncomputable section

section Transport

end Transport

section Level

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (M : IntermediateField F (AlgebraicClosure F))

instance towerFinM : IsScalarTower Fq[X] (Places.Rfin Fq F) M :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply Fq[X] F M, IsScalarTower.algebraMap_apply (Places.Rfin Fq F) F M]
    rfl

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResBdry =====
section

/-!
# S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level

S3 setting: a function field `F / 𝔽_q`, the chart `(Rfin, F, Rinf)` and a finite level `L ≤ K_U`.
* `hasFiniteQuotients_of_finiteQuot`: the S3 finiteness class gives Mathlib's `Ring.HasFiniteQuotients`.
* `finite_card_quot_sup`: `card_quot_sup_le` together with finiteness of the residue field.
* `exists_bdry_pow`: one `m0 > 0` with `y ^ (q ^ (m0 j)) ≡ y` modulo every boundary prime of `L`.
* `exists_prim_sup`: a level containing `K(𝔽_{p^(e m)})` contains a primitive `(q^m - 1)`-th root of unity.
* (`card_bdry_sup`, exact boundary degrees, is in `Def_RP_Cone_ResBdry2`.)
* `card_fin_level`: every finite residue field of a level containing `𝔽_{q^m}` has `q^(m k)` elements.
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

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq}

variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable (hζc : ∀ a, 0 < a → ∃ z : maxUnram (Places.Rfin Fq F) F, IsPrimitiveRoot z ((p ^ e) ^ a - 1))

include hq he hζc in
/-- A level containing `K(𝔽_{p^(e m)})` contains a primitive `(q^m - 1)`-th root of unity. -/
theorem exists_prim_sup {m : ℕ} (hm : 0 < m) {M : IntermediateField F (AlgebraicClosure F)}
    (hM : constLevel F p (e * m) ≤ M) : ∃ ζ : M, IsPrimitiveRoot ζ (Fintype.card Fq ^ m - 1) := by
  obtain ⟨z, hz⟩ := hζc m hm
  have hz' : IsPrimitiveRoot ((maxUnram (Places.Rfin Fq F) F).val z) ((p ^ e) ^ m - 1) :=
    hz.map_of_injective (maxUnram (Places.Rfin Fq F) F).val.injective
  have hpos : 1 ≤ (p ^ e) ^ m :=
    Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have h1 : ((maxUnram (Places.Rfin Fq F) F).val z) ^ (p ^ (e * m)) = (maxUnram (Places.Rfin Fq F) F).val z := by
    rw [pow_mul, ← Nat.sub_add_cancel hpos, pow_succ, hz'.pow_eq_one, one_mul]
  have hmem := hM (mem_constLevel (Nat.mul_pos he hm) h1)
  refine ⟨⟨_, hmem⟩, ?_⟩
  rw [hq]
  exact IsPrimitiveRoot.of_map_of_injective (f := M.val) hz' M.val.injective

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResCos =====
section

/-!
# S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)

`π : G →* Gf`, `Γ ≤ G`, subgroups `I s`. The cover points are `CosT = Σ s, π(Γ) ⧸ π(Γ ∩ I s)` (left cosets), with lifts
`cosX t ∈ Γ` of the coset representatives (`cosX = 1` on the trivial coset).

* `cos_rep`: every `p ∈ π(Γ)` lies in exactly one coset `π(x_t) π(Γ ∩ I s)` over `s` (the `hrep` field of `ResDat`).
* `cos_cover`, `cos_disj`: for an action of `G` with `I s ≤ Stab(P s)`, every `γ • P s` (`γ ∈ Γ`) is `g • (x_t • P s)` with
  `g ∈ Γ ∩ ker π`, and such a `t` is unique when `Γ`-conjugate base points coincide and `Γ`-stabilisers lie in `I s`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

noncomputable section

section Cos

variable {G Gf : Type} [Group G] [Group Gf] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

variable {π Γ I}

/-- **Coset partition** (`hrep`). -/
theorem cos_rep (s : S) (p : Gf) (hp : p ∈ Γ.map π) :
    ∃! t : CosT π Γ I, t.1 = s ∧ (π (cosX π Γ I t))⁻¹ * p ∈ (Γ ⊓ I s).map π := by
  refine ⟨⟨s, ((⟨p, hp⟩ : Γ.map π) : (Γ.map π) ⧸ cosD π Γ I s)⟩, ⟨rfl, ?_⟩, ?_⟩
  · have h := cosX_mk (π := π) (Γ := Γ) (I := I) ⟨s, ((⟨p, hp⟩ : Γ.map π) : (Γ.map π) ⧸ cosD π Γ I s)⟩
    exact (mem_cosD_iff (s := s) _ ⟨p, hp⟩).1 h
  · rintro ⟨s', q'⟩ ⟨h1, h2⟩
    dsimp only at h1
    subst h1
    have h := cosX_mk (π := π) (Γ := Γ) (I := I) ⟨_, q'⟩
    have h3 := (mem_cosD_iff ⟨π (cosX π Γ I ⟨_, q'⟩), cosX_map_mem _⟩ ⟨p, hp⟩).2 h2
    dsimp only at h
    rw [h] at h3
    rw [h3]

end Cos

section Act

end Act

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

end CosA

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p]

/-- `π σ = 1` iff `σ` fixes `M` (from `ker π = Gal(K_U/M)`). -/
theorem eq_one_iff_fixM {M : IntermediateField F (AlgebraicClosure F)} (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    {Gf : Type} [Group Gf] {π : Pi1 (Places.Rfin Fq F) F →* Gf}
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup) (σ : Pi1 (Places.Rfin Fq F) F) :
    π σ = 1 ↔ ∀ y : maxUnram (Places.Rfin Fq F) F, (y : AlgebraicClosure F) ∈ M → σ y = y :=
  (hπM σ).trans ⟨fun h y hy => (IntermediateField.mem_fixingSubgroup_iff _ _).1 h y
      ((IntermediateField.mem_restrict hMU y).2 hy),
    fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy =>
      h y ((IntermediateField.mem_restrict hMU y).1 hy)⟩

set_option maxHeartbeats 400000 in
/-- `Γ_H = π₁^geo ∩ ker π` in the shape of `exists_norm_tau_sum`. -/
theorem memΓH_S3 {M : IntermediateField F (AlgebraicClosure F)} (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    {Gf : Type} [Group Gf] {π : Pi1 (Places.Rfin Fq F) F →* Gf}
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup) (σ : Pi1 (Places.Rfin Fq F) F) :
    σ ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ π.ker ↔
      σ ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ∧ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup :=
  Subgroup.mem_inf.trans (and_congr Iff.rfl (MonoidHom.mem_ker.trans (hπM σ)))

end S3

end

end Residue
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

omit [IsAlgClosed k] in
theorem bd_closed (b : Bd j) : IsClosed ({b.1} : Set (P1 k)) := PushStk.isClosed_of_not_mem_range j b.1 b.2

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

omit [IsAlgClosed k] [IsDomain A] in
theorem pib_injective (b : Bd j) :
    Function.Injective (((geomPtAt b.1).stalkF Λ).map (cokernel.π (Injective.ι (bdSC j G).X₁))).hom :=
  stalk_g_injective (injPres_shortExact (bdSC j G).X₁) b.1
    (lsh_stalk_isZero j Λ (geomPtAt b.1) (by rw [center_geomPtAt]; exact b.2) _)

section Add

end Add

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_CupDuality_Cover =====
section

/-!
# Curve duality (unit S4-CurveDuality), finite covers of function fields: contraction of places

For a finite extension `Y / F` of function fields over `K` (both carrying the `K[X] ⊆ RatFunc K` package, with
`F → Y` compatible):
* generic Dedekind pairs: `eUnder A w` (ramification index of `w` over `w.under A`), `valuation_under`, `ord_under`;
* the ring maps `Rfin K F → Rfin K Y`, `Rinf K F → Rinf K Y` (integral, torsion free);
* `contr : Place K Y → Place K F`, `eQ F Q`, **`placeVal_contr`** (`v_Q` on `F` is `v_(contr Q) ^ eQ`), `ord_contr`,
  `evU_contr`;
* `placeVal_eq_of_ord`, `eq_of_ord_mul` (two places with `e' ord' = e ord` coincide) and **`contr_placeEquiv`**
  (contraction is invariant under `F`-automorphisms of `Y`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain
open scoped WithZero

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.Places (Rfin Oinf)

section Generic

end Generic

section Package

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]
variable {Y : Type*} [Field Y] [Algebra K Y] [Algebra K[X] Y] [Algebra (RatFunc K) Y]
  [IsScalarTower K[X] (RatFunc K) Y] [IsScalarTower K K[X] Y] [FunctionField K Y]
  [Algebra.IsSeparable (RatFunc K) Y]
variable [Algebra F Y] [IsScalarTower K F Y] [IsScalarTower K[X] F Y] [IsScalarTower (RatFunc K) F Y]

/-- The ring map `Rfin K F → Rfin K Y`. -/
noncomputable instance algRfin : Algebra (Rfin K F) (Rfin K Y) :=
  ((IsScalarTower.toAlgHom K[X] F Y).mapIntegralClosure).toRingHom.toAlgebra

end Package

end RamanujanPetersson.CupDuality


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

open RamanujanPetersson.Places (Rfin Oinf)
open RamanujanPetersson.CupDuality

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

/-- The action of `G` on the finite chart of `L`. -/
@[instance_reducible] def actRfin : MulSemiringAction G (Rfin Fq L) :=
  haveI := smulCommClass_poly_gal Fq K L G
  inferInstanceAs (MulSemiringAction G (integralClosure Fq[X] L))

theorem actRfin_smul (g : G) (x : Rfin Fq L) :
    letI := actRfin Fq K L G
    ((g • x : Rfin Fq L) : L) = g • (x : L) := rfl

theorem smulDistribClass_rfin :
    letI := actRfin Fq K L G
    SMulDistribClass G (Rfin Fq L) L :=
  letI := actRfin Fq K L G
  ⟨fun g b x => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    rfl⟩

end Gal

end RamanujanPetersson.GOS

end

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

section ASVal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)
variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra A (RatFunc Fq)]
  [IsFractionRing A (RatFunc Fq)]
variable (L : Type) [Field L] [Algebra C.B L] [IsFractionRing C.B L] [Algebra (RatFunc Fq) L]
  [Algebra A L] [IsScalarTower A (RatFunc Fq) L] [IsScalarTower A C.B L] [MulSemiringAction C.G L]
  [SMulDistribClass C.G C.B L]
variable [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L] [Fintype Fq]

variable {C Fq L}

/-- `σ ↦ σ y - y` is injective when `y` generates, so `|G| ≤ q`. -/
theorem card_le_of_as {y : L} {f : RatFunc Fq}
    (hy : y ^ Fintype.card Fq = y - algebraMap (RatFunc Fq) L f)
    (hgen : ∀ σ : C.G, σ • y = y → σ = 1) : Nat.card C.G ≤ Fintype.card Fq := by
  choose c hc using exists_smul_sub (C := C) hy
  have hinj : Function.Injective c := by
    intro σ τ h
    have h1 : σ • y = τ • y := by rw [hc σ, hc τ, h]
    have h2 : (τ⁻¹ * σ) • y = y := by rw [mul_smul, h1, inv_smul_smul]
    exact (inv_mul_eq_one.1 (hgen _ h2)).symm
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective c hinj

end ASVal

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Lefschetz_PtPro =====
section

/-!
# S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)

* `finite_setOf_pow_eq`, `finite_quot_ker`: points with values in a finite set have finite residue rings.
* `resPt`, `jPt`: restriction `π₁(U) → Gal(L/K)` and the inclusion `O_L → O_{K_U}` (the pro-chart over `A`) for a
  finite unramified Galois level `L`, with `resPt_surjective`, `jPt_smul`.
* `exists_frob_pro`: for a point `w` of the pro-chart with `Fr ∘ w = w` on `A` (finite image), some `F ∈ π₁(U)` has
  `w ∘ F = Fr ∘ w` (finite levels by `hom_smul_trans`, then compactness of `π₁(U)`).
* `IsFrobPt Fr u F` and `exists_isFrobPt`: every point `u` of `A` has a Frobenius element.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section PtProGen

end PtProGen

section PtPro

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

theorem resPt_apply {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L]
    (σ : Pi1 A K) (y : L) : ((resPt A K hLU σ y : L) : AlgebraicClosure K) =
      ((σ (IntermediateField.inclusion hLU y) : maxUnram A K) : AlgebraicClosure K) := by
  letI : Algebra L (maxUnram A K) := (IntermediateField.inclusion hLU).toAlgebra
  haveI : IsScalarTower K L (maxUnram A K) := IsScalarTower.of_algHom (IntermediateField.inclusion hLU)
  exact congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ L y)

theorem resPt_surjective {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L] :
    Function.Surjective (resPt A K hLU) := by
  letI : Algebra L (maxUnram A K) := (IntermediateField.inclusion hLU).toAlgebra
  haveI : IsScalarTower K L (maxUnram A K) := IsScalarTower.of_algHom (IntermediateField.inclusion hLU)
  exact AlgEquiv.restrictNormalHom_surjective (maxUnram A K)

end PtPro

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtCov =====
section

/-!
# S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points

* `exists_unramSet_fix`: a finite unramified Galois level `L` containing a finite set of `K_U`, whose fixer in
  `π₁(U)` lies in a given open subgroup; `fix_of_resPt_eq_one`, `pi_eq_of_resPt_eq`, `piBar` (`π` through
  `Gal(L/K)`), `piBar_resPt`.
* `isConj_of_isFrobPt`: two Frobenius elements at the same point are conjugate modulo an open normal subgroup.
* `kStar hq n`: the constants `x ∈ K_U` with `x ^ (q ^ n) = x` (a finite field with an `Fq`-algebra structure),
  `incStar` into the pro-chart.
* `exists_normFrob`: at every point `u` (with `Fr ∘ u = u`, finite image) there are a point `w` of the pro-chart over
  `u` and a Frobenius element `F` (`w ∘ F = Fr ∘ w`) with `w = ιS` on `kStar` (normalization by `φ ^ j`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section PtCovLevel

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

variable {A K}

theorem fix_of_resPt_eq_one {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L]
    {σ : Pi1 A K} (hσ : resPt A K hLU σ = 1) (y : maxUnram A K) (hy : (y : AlgebraicClosure K) ∈ L) :
    σ y = y := by
  have h1 := resPt_apply A K hLU σ ⟨(y : AlgebraicClosure K), hy⟩
  rw [hσ, AlgEquiv.one_apply] at h1
  have h2 : IntermediateField.inclusion hLU ⟨(y : AlgebraicClosure K), hy⟩ = y := Subtype.ext rfl
  rw [h2] at h1
  exact Subtype.ext h1.symm

theorem pi_eq_of_resPt_eq {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L]
    {Gf : Type} [Group Gf] (π : Pi1 A K →* Gf) (hker : ∀ σ, resPt A K hLU σ = 1 → π σ = 1) {x y : Pi1 A K}
    (h : resPt A K hLU x = resPt A K hLU y) : π x = π y := by
  have h1 := hker (x⁻¹ * y) (by rw [map_mul, map_inv, h, inv_mul_cancel])
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1

end PtCovLevel

section KStar

end KStar

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtE =====
section

/-!
# S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count

* `mem_range_thetaE_iff_fix`: `range thetaE` = the automorphisms of `K_U` fixing `E` pointwise;
* `resPt_mem_fix_iff`: `resPt x ∈ Gal(L/E) ↔ x` fixes `E`;
* `rfixE`: the `Gal(L/E)`-invariants of the integral closure of `R_fin` in `L`; `rfixEquiv : R_E ≃+* rfixE`;
* `kcInc`, `toStar`, `kappaE`: the constants of `E` in `K_U`, in `kStar`, in `rfixE`;
* `frob_apply_kStar`: a normalized Frobenius acts on `kStar` as `x ↦ x^Q`;
* `hGH_ptE`, `hcond_ptE`, `hRpG_ptE`, `hRpD_ptE`: the hypotheses of `card_fixed_blk_lift`;
* `card_pt_blk`: the `k_E`-points of `R_E` over a point `u` of `U` = `#{p ∈ π(Γ) | (p a)⁻¹ π(F_u) (p a) = γ}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section PtE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

theorem le_maxUnram_rfin_ptE {E : IntermediateField K (AlgebraicClosure K)} (hE : E ≤ maxUnram Fq[X] K) :
    E ≤ maxUnram (Rfin Fq K) K := fun x hx => by
  rw [maxUnram_rfin Fq K]
  exact hE hx

variable {K}

section RFix

variable {E L : IntermediateField K (AlgebraicClosure K)} (hEL : E ≤ L)

/-- The `Gal(L/E)`-invariants of the integral closure of `R_fin` in `L`. Built through `fixSubG` so that its
type carries the instance paths of `CommRing`s (then `CommRing`, quotients and `IsGaloisGroup` are found). -/
abbrev rfixE := fixSubG (Rfin Fq K) (integralClosure (Rfin Fq K) L) (galLE hEL)

/-- (Instance search does not find it through `Subalgebra.toCommRing`: the ambient instances need unfolding.) -/
instance commRing_rfixE : CommRing (rfixE Fq hEL) :=
  @Subalgebra.toCommRing (Rfin Fq K) (integralClosure (Rfin Fq K) L) _ _ _ (rfixE Fq hEL)

end RFix

section Hyp

end Hyp

end PtE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx =====
section

/-!
# S4-PD umbrella: the perfect complex and the cone in the S3 chart

Items (1)-(3) are `Def_RP_Tsen`, `Def_RP_TameInertia`, `Def_RP_CdOne`; item (5) (the perfect `Λ[Γ]`-complex, mod `l^m`)
is `Def_RP_PerfectCx_RedPC` and its imports. This file closes item (4) in the S3 chart (`U = Spec Rfin`, boundary over `∞`):
* `h2Equiv_S3`: for `ρ = τ ∘ π` (`π` cut out by a finite unramified `M`), the cone's `H²` is `H²_c = V_Γ`, and the
  cone Frobenius of `φ⁻¹` (`φ` a Frobenius lift, true boundary permutation) is `q • ρ(φ⁻¹)` (`= V_Γ(-1)`).
* **`h2Equiv_lisse`**: the same for every lisse `ρ` (finite `V`, open kernel).
* `cone_h3_eq_zero`: the cone's `H³ = Π_s H²(Γ ⊓ I_s, -)` vanishes.
Explicit hypotheses: `PicDivU` (`cd_l ≤ 1`) and `PicDivX` (residue surjectivity), as in `CdOne` / `Cone_Exist`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh Kummer CP4a Residue
open scoped Pointwise Polynomial

attribute [local instance] GalCover.grp GalCover.fG

section Gen

end Gen

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p]

omit [DecidableEq (RatFunc Fq)] in
/-- `ker (π₁ ↠ Gal(L/K))` is the fixing group of `L`. -/
theorem resL_eq_one_iff (L : IntermediateField F (AlgebraicClosure F)) (hL : L ∈ unramSet (Places.Rfin Fq F) F)
    (σ : Pi1 (Places.Rfin Fq F) F) :
    EtSheaves.TorSec.resL (Places.Rfin Fq F) F L hL σ = 1 ↔
      σ ∈ (IntermediateField.restrict (EtSheaves.TorSec.le_maxUnram (Places.Rfin Fq F) F L hL)).fixingSubgroup := by
  constructor
  · intro h
    refine (IntermediateField.mem_fixingSubgroup_iff _ σ).mpr fun x hx => ?_
    have hx' : (x : AlgebraicClosure F) ∈ L := (IntermediateField.mem_restrict _ _).1 hx
    have ex : x = IntermediateField.inclusion (EtSheaves.TorSec.le_maxUnram (Places.Rfin Fq F) F L hL) ⟨x, hx'⟩ :=
      Subtype.ext rfl
    rw [ex]
    exact EtSheaves.TorSec.fix_of_resL_eq_one (Places.Rfin Fq F) F L hL σ h _
  · intro h
    exact EtSheaves.TorSec.resL_eq_one_of_fix (Places.Rfin Fq F) F L hL σ fun y =>
      (IntermediateField.mem_fixingSubgroup_iff _ σ).mp h _ ((IntermediateField.mem_restrict _ _).2 y.2)

end S3

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ZFin2 =====
section

/-!
# S4-Lefschetz, L6z (2): `Z¹(π₁^geo, ℤ/N)` is finite (full constant field)

* `finite_homLC_of_gen`: locally constant homomorphisms `J → ℤ/N` determined by their value at `τ` form a finite set.
* `finite_Z1_triv_of_eq`, `finite_homLC_of_Z1`: `Z¹(Δ, Λ)` (trivial action) and `Hom_lc(Δ, Λ)` are the same set.
* `finite_Z1_geo`: for a curve `U/𝔽_q` with full constant field, `Z¹(π₁^geo, ℤ/l^n)` is finite: `H¹_c` is finite
  (`free_curveH1c`) and each inertia group has a tame generator (`exists_norm_tau_fin` with `π = 1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places CurveCoh Kummer GalCover CP4a Residue PerfectCx

section Gen

end Gen

section Base

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p]

/-- The trivial quotient `π = 1` is cut out by the base field. -/
theorem one_iff_fix_bot' (g : Pi1 (Rfin Fq F) F) :
    (1 : Pi1 (Rfin Fq F) F →* PUnit.{1}) g = 1 ↔
      g ∈ (IntermediateField.restrict
        (bot_le : (⊥ : IntermediateField F (AlgebraicClosure F)) ≤ maxUnram (Rfin Fq F) F)).fixingSubgroup := by
  refine iff_of_true rfl ((IntermediateField.mem_fixingSubgroup_iff _ g).2 fun x hx => ?_)
  rw [IntermediateField.mem_restrict, IntermediateField.mem_bot] at hx
  obtain ⟨r, hr⟩ := hx
  have hx : x = algebraMap F (maxUnram (Rfin Fq F) F) r := Subtype.ext hr.symm
  rw [hx, AlgEquiv.commutes]

end Base

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Cnt =====
section

/-!
# S4-GOS-B, part Cnt: the twisted Frobenius traces of the perfect complex are `l`-independent point counts

* `exists_ptData_alg`: the point data of `exists_ptData` for `Ω = K̄`, `Fr = z ↦ z ^ (q ^ m)`, `ιS` the inclusion.
* **`ptSeq`**: `ptSeq g m = |C(g)| · #{u ∈ U(𝔽_{q^m}) : π(F_u) ~ g}` (an integer, `0` at `m = 0`), independent of `l`.
* **`pcSeq_eq_ptSeq`**: for `l ∤ q`, `n > 0`, `m > 0`: `pcSeq (ℤ/l^n) … g m = ptSeq g m`
  (`lefschetz_trace_inv_comp` + `lefschetz_count_main`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Cnt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e)

/-- The inclusion `kStar ⊆ K_U ⊆ K̄`. -/
def ιK (r : ℕ) : kStar (Rfin Fq K) K hq r →+* AlgebraicClosure K :=
  (maxUnram (Rfin Fq K) K).val.toRingHom.comp (kStar (Rfin Fq K) K hq r).subtype

end Cnt

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_TowH =====
section

/-!
# S4-GOS-B, part TowH: the tower identity for a subgroup

For `IsGaloisGroup G Fq(X) L` and `H ≤ G`, with `L^H = fixF Fq L G H`:
**`Σ_{h ∈ H} Φ(h) = |H| χ_c(L^H)`** (`sum_Phi_subgroup`), where `Φ = Phi Fq (RatFunc Fq) L G` is the global
character of `G` (`Phi_subgroup`: the character of `H` on `L / L^H` is its restriction).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Rfin Oinf)

section TowH

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]

variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G (RatFunc Fq) L]
variable (H : Subgroup G)

theorem hfin_subgroup (hfin : letI := actRfin Fq (RatFunc Fq) L G;
      ∀ Q : HeightOneSpectrum (Rfin Fq L), Q.asIdeal.inertia G = ⊥) :
    letI := actRfin Fq (fixF Fq L G H) L H
    ∀ Q : HeightOneSpectrum (Rfin Fq L), Q.asIdeal.inertia H = ⊥ := by
  letI := actRfin Fq (fixF Fq L G H) L H
  intro Q
  refine (Subgroup.eq_bot_iff_forall _).2 fun h hh => Subtype.ext ?_
  have hG : (h : G) ∈ (letI := actRfin Fq (RatFunc Fq) L G; Q.asIdeal.inertia G) := hh
  rw [hfin Q] at hG
  exact Subgroup.mem_bot.1 hG

end TowH

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_EtPi1Geo_SwB =====
section

/-!
# S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`

S4-GOS-C states K4 with `swanQ` (S4-Swan's ramification function of the inertia local data on the `Rinf` chart,
base ring `Rinf Fq Fq(X)`), S4-Swan's `swanInf_Lpsi` is about `GalCover.swanInf` (inertia local data on
`infChart`, base ring `O_∞`). Both charts are `integralClosure O_∞ Mf`, the valuations and the chosen uniformizers
agree, and the two inertia groups agree; **`swanQ_eq_swanInf`** is the bridge for `coverOf Rfin Fq(X) Mf hM`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.EtPi1Geo

open Places GalCover GOS

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {Mf : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) Mf]
  [IsGalois (RatFunc Fq) Mf] (hM : Mf ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

/-- The Galois cover of `Rfin Fq(X) = Fq[X]` given by `Mf`. -/
abbrev covM : GalCover (Rfin Fq (RatFunc Fq)) := coverOf (Rfin Fq (RatFunc Fq)) (RatFunc Fq) Mf hM

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_Swan_GlobASF1 =====
section

/-!
# S4-Swan (K2), part 25: the Artin-Schreier character of a cover and `Sw_∞(L_ψ(f)) = N` (cover level)

For Artin-Schreier generator data `h : C.IsASGen Fq L y f N` every `σ` of the cover group moves `y` by a
constant: `σ y = y + h.val σ` with `h.val σ ∈ Fq`. The map `h.val` is an injective additive character
(`h.char : C.G →* Multiplicative Fq`), bijective because `|G| = q`. For an additive character `ψ : Fq → k`
the rank-one character `h.lpsi ψ : σ ↦ ψ(σ y - y)` is the cover-level `L_ψ(f)`; for `ψ` nontrivial it has
`Sw_∞ = N` (`swanInf_lpsi`), and Katz's K4 holds for `ρ ⊗ L_ψ(f)` when `Sw_∞(ρ) < N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section ASChar

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}
variable {Fq : Type} [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra A (RatFunc Fq)]
  [IsFractionRing A (RatFunc Fq)]
variable {L : Type} [Field L] [Algebra C.B L] [IsFractionRing C.B L] [Algebra (RatFunc Fq) L]
  [Algebra A L] [IsScalarTower A (RatFunc Fq) L] [IsScalarTower A C.B L] [MulSemiringAction C.G L]
  [SMulDistribClass C.G C.B L]
variable [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L] [Fintype Fq]
variable {y : L} {f : RatFunc Fq} {N : ℕ}

/-- The Artin-Schreier value `σ y - y ∈ Fq` of an element of the cover group. -/
def IsASGen.val (h : C.IsASGen Fq L y f N) (σ : C.G) : Fq :=
  (exists_smul_sub (C := C) h.eq σ).choose

end ASChar

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_EtOrth_AsDat =====
section

/-!
# S4-EtOrth, part 11 (COUNT, C1-C2): the Galois data of `L_ψ(f)` over `𝔽_q(T)`

For `f ∈ R_fin = 𝔽_q[T]` (`Rfin Fq (RatFunc Fq)`): the Artin-Schreier field **`asMf Fq f`** (`asField`, the splitting
field of `Y^q - Y + f`, finite Galois, unramified over `R_fin`, inside `K_U`), its Galois group with the restriction
**`asPi Fq f : π₁ ⟶ Gal(M_f/K)`** (surjective, open kernel, kernel = fixing group), the root **`asY Fq f`** in `M_f`, and
**`isASGen`**: `y` is an Artin-Schreier generator of the cover `covM` of degree `N` when `deg f = N ≥ 1`, `(N, q) = 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

/-- The Artin-Schreier field of `f` (splitting field of `Y^q - Y + f`). -/
abbrev asMf : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) :=
  asField Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f

/-- The chosen root of `Y^q - Y + f` in `M_f`. -/
def asY : asMf Fq f :=
  ⟨asRoot Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f,
    IntermediateField.subset_adjoin _ _ (asRoot_mem Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f)⟩

end RamanujanPetersson.EtOrth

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.Lefschetz Polynomial CurveCoh Places

section Asm1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

omit [DecidableEq (RatFunc Fq)] in
/-- `K_U(𝔽_q[X]) = K_U(R_fin)`. -/
theorem hU : maxUnram Fq[X] (RatFunc Fq) = maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq) :=
  (maxUnram_rfin Fq (RatFunc Fq)).symm

end Asm1

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Asm2 =====
section

/-!
# S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`

**`cmpR : π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`** (`cmpA1` and `geoCongr`), `phiG = subtype ∘ cmpR`
(`= rA1`), `eTop : ⊤ ≃ₜ* π₁^geo(R_fin)`, the boundary bijection **`bdA1 : Bd (chartA1 k) ≃ BdryS`** (one point
`∞` on each side), the inertia matching **`hI_A1`** (`inertP1 FK (chartA1 k) ∞` against `I(primeA1)` along
`phiG`) and the conjugation data **`gamInf`**, **`hJ_A1`** from `I(primeA1)` to the inertia family of `bdryInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Lefschetz RamanujanPetersson.CP4a Polynomial CurveCoh Places

section GenConj

end GenConj

section Asm2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

omit [IsAlgClosed k] in
theorem bd_eq_inf (b : Bd (chartA1 k)) : b.1 = P1.infPt k := by
  by_contra h
  exact b.2 ((P1.mem_range_chartA1_iff k b.1).2 h)

end Asm2

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_GOS_B_GPt =====
section

/-!
# S4-GOS-B, part GPt: Lefschetz count on the concrete cover `M ⊇ M^H` (O6c, per point)

`K = RatFunc 𝔽_q`, `M ⊆ K_U` finite Galois and unramified over `R_fin(K)`, `G = Gal(M/K)`, `H ≤ G`,
`E' = M^H` (`fixF`). For a point `u : R_fin(K) → K̄` with finite image and a lift `w` of `u` to the pro-chart on
which `F ∈ π_1` acts as `Fr`:
**`card_conj_mem_eq`**: `#{x ∈ G | x⁻¹ F|_M x ∈ H} = #{v : R_fin(E') → K̄ over u | Fr ∘ v = v} · |H|`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh Lefschetz CupDuality

section GPt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {M : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) M]
  [IsGalois (RatFunc Fq) M]

set_option synthInstance.maxHeartbeats 400000 in
theorem isScalarTower_rfin_fixF (H : Subgroup (M ≃ₐ[RatFunc Fq] M)) :
    IsScalarTower (Rfin Fq (RatFunc Fq)) (Rfin Fq (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H)) (Rfin Fq M) :=
  IsScalarTower.of_algebraMap_eq fun a =>
    Subtype.ext (IsScalarTower.algebraMap_apply (RatFunc Fq) (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H) M (a : RatFunc Fq))

end GPt

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_EtOrth_FovLine =====
section

/-!
# S4-EtOrth, part 10: FOV-LINE

On `A^1_T × A^1_s` (`pullback (A1.toSpecK K) (A1.toSpecK K)`, first factor `T`, second `s`), for `P l ∈ K[T]` and
`M` lisse on `A^1_T` with free closed stalks of positive finite rank,
`lineSh P l M := swap^* (L_psi(P(T) + s·l(T)) ⊗ pr_T^* M)` (the FOV-REL sheaf `fovSh` over `S = A^1_T`, transported by
the swap of the product compactification). Given `LpsiLin` (COUNT, `N = 1`):
* `isZero_rshriek_zero_line`: `R^0 pr_s! lineSh = 0` (fibrewise S4-EtPD2-A `H^0_c` of a lisse sheaf on `A^1`);
* `subsingleton_hc_line`: `H^n_c(A^1 × A^1, lineSh) = 0` for `n < 2` (FOV-REL + swap);
* **`fovLine`**: `H^0_c(A^1_s, R^1 pr_s! lineSh) = 0` (LOW1).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtLeray Polynomial

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime]

instance nonempty_bd_chartA1 : Nonempty (EtCompact.RelDat.Bd (chartA1 K)) :=
  ⟨⟨P1.infPt K, P1.infPt_not_mem_range K⟩⟩

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_LineBC =====
section

/-!
# S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`

* `bcbcIso`: the iterated base change `(c ×_B S) ×_S Y` and `c ×_B Y` are isomorphic compactification data;
* **`lineBcIso`**: for a family `F` on `A¹_T × S` and a line `g : A¹_s ⟶ S` over `K`,
  `g^* R^q pr_! F ≅ R^q pr_! ((1 × g)^* F)` (S4-EtPBC-C3 `bcIsoBC` + `cptTr` along `bcbcIso`);
* `hcIsoOfIso`: `H^n_c` along an isomorphism of sheaves;
* **`fovLine_bc`**: `H⁰_c(A¹_s, g^* R¹ pr_! F) = 0` whenever `(1 × g)^* F ≅ L_ψ(P(T) + s·l(T)) ⊗ pr_T^* M`
  (FOV-LINE for `lineSh`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3

universe u

section BcBc

variable {X B S Y : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : S ⟶ B) (φ : Y ⟶ S) {h : Y ⟶ B}
  (hφ : φ ≫ g = h)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem bcbcIso_eX_fst :
    (bcbcIso c g φ hφ).eX.hom ≫ pullback.fst f h = pullback.fst (pullback.snd f g) φ ≫ pullback.fst f g := by
  simp [bcbcIso, pullback.congrHom_hom]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem bcbcIso_eX_snd :
    (bcbcIso c g φ hφ).eX.hom ≫ pullback.snd f h = pullback.snd (pullback.snd f g) φ := by
  simp [bcbcIso, pullback.congrHom_hom]

end BcBc

section Line

end Line

end RamanujanPetersson.EtOrth

end

end


