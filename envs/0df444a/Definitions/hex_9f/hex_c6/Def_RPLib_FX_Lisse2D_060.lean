-- Prove2me | Definitions.hex_9f.hex_c6.Def_RPLib_FX_Lisse2D_060
-- name    : RPLib_FX_Lisse2D_060
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:24:19.898587+00:00
-- url     : https://prove2.me/theorems/9fc6a145-bbfd-5250-8843-f2184ca4389f
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 060
-- statement:
--   File 060 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
--   * `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
--   * `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
--   * `S4.Def_RP_JacChunkA_Pt`: Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`
--   * `S4.Def_RP_IsogDegB_SepFF`: S4-IsogDegB, file SepFF: an injective differential makes the isogeny separable (Sep-4b)
--   * `S4.Def_RP_IntersectC_Pit2`: S4-IntersectC, file Pit2: Krull at translated intersections; many `k`-points (L36, O8)
--   * `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
--   * `S4.Def_RP_ArtinSchreier`: S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)
--   * `S4.Def_RP_EtPBC_B_ProjB`: S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`
--   * `S4.Def_RP_EtPBC_C2_EFree`: S4-EtPBC-C2, part 12: `e_of_freeStalk` (row ADAPT)
--   * `S4.Def_RP_PerfectCx_CxH`: S4-PD (5), E3: the cohomology of the cone complex
--   * `S4.Def_RP_PerfectCx_FrobIso`: S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula
--   * `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
--   * `S4.Def_RP_EtLpsi_BrPt`: S4-EtLpsi, part 13: the bridge `fibRep (L_ψ(f)) ≅ lpsi f` at the generic point
--   * `S4.Def_RP_EtLpsi_BrH1c`: S4-EtLpsi, part 14: `fibRep (L_ψ(f)) ≅ lpsi f` and `H¹_c(U, L_ψ(f)) ≃ₗ H1c(lpsi f)` on `CurveHn.P1.cptOf j`
--   * `S4.Def_RP_Lefschetz_H2Block`: S4-Lefschetz, L3e2c1: block projections on `H²(K) = coker d¹`
--   * `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
--   * `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
--   * `S4.Def_RP_Lefschetz_FrobSpec`: S4-Lefschetz, L4h part 3: Frobenius data at the boundary
--   * `S4.Def_RP_EtOrth_AsGeo`: S4-EtOrth, part 12 (COUNT, C5 core): `L_ψ(f)` is geometrically full over `k[X]`
--   * `S4.Def_RP_EtPi1Geo_Ker`: S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`
--   * `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
--   * `S4.Def_RP_EtOrth_Surj`: S4-EtOrth, part 20 (COUNT, freeness): right exactness of `H¹_c` and the order formula
--   * `S4.Def_RP_EtOrth_FibT`: S4-EtOrth, part 5: dimension bound and projection formula for `A^1_S ⟶ S`
--   * `S4.Def_RP_EtOrth_FovRel`: S4-EtOrth, part 8: FOV-REL in degrees `≤ 1`
--   * `S4.Def_RP_EtPi1Geo_LpsiTr`: S4-EtPi1Geo, G11 (LpsiTr): LPSI-CMP (ii), Artin-Schreier over `k' ⊇ 𝔽_q` is the trace
--   * `S4.Def_RP_EtOrth_FovLine`: S4-EtOrth, part 10: FOV-LINE
--   * `S4.Def_RP_Lisse2D_Wrap`: S4-Lisse2D, part 0: small-type wrappers for `Λ`-linear cohomology isomorphisms
--   * `S4.Def_RP_Lisse2D_Fam`: S4-Lisse2D, part 2: the family sheaf `L_ψ(Fn) ⊗ pr_T^* M` on `A^1_T × S`, fibrewise
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_8d.hex_3a.Def_RPLib_FX_Lisse2D_045
import Definitions.hex_3b.hex_1e.Def_RPLib_FX_Lisse2D_046
import Definitions.hex_17.hex_d6.Def_RPLib_FX_Lisse2D_047
import Definitions.hex_8d.hex_c4.Def_RPLib_FX_Lisse2D_048
import Definitions.hex_6f.hex_4f.Def_RPLib_FX_Lisse2D_049
import Definitions.hex_a1.hex_72.Def_RPLib_FX_Lisse2D_050
import Definitions.hex_6a.hex_6a.Def_RPLib_FX_Lisse2D_051
import Definitions.hex_98.hex_5c.Def_RPLib_FX_Lisse2D_052
import Definitions.hex_00.hex_5e.Def_RPLib_FX_Lisse2D_053
import Definitions.hex_77.hex_03.Def_RPLib_FX_Lisse2D_054
import Definitions.hex_95.hex_39.Def_RPLib_FX_Lisse2D_055
import Definitions.hex_a2.hex_42.Def_RPLib_FX_Lisse2D_056

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 060

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
* `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
* `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
* `S4.Def_RP_JacChunkA_Pt`: Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`
* `S4.Def_RP_IsogDegB_SepFF`: S4-IsogDegB, file SepFF: an injective differential makes the isogeny separable (Sep-4b)
* `S4.Def_RP_IntersectC_Pit2`: S4-IntersectC, file Pit2: Krull at translated intersections; many `k`-points (L36, O8)
* `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
* `S4.Def_RP_ArtinSchreier`: S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)
* `S4.Def_RP_EtPBC_B_ProjB`: S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`
* `S4.Def_RP_EtPBC_C2_EFree`: S4-EtPBC-C2, part 12: `e_of_freeStalk` (row ADAPT)
* `S4.Def_RP_PerfectCx_CxH`: S4-PD (5), E3: the cohomology of the cone complex
* `S4.Def_RP_PerfectCx_FrobIso`: S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula
* `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
* `S4.Def_RP_EtLpsi_BrPt`: S4-EtLpsi, part 13: the bridge `fibRep (L_ψ(f)) ≅ lpsi f` at the generic point
* `S4.Def_RP_EtLpsi_BrH1c`: S4-EtLpsi, part 14: `fibRep (L_ψ(f)) ≅ lpsi f` and `H¹_c(U, L_ψ(f)) ≃ₗ H1c(lpsi f)` on `CurveHn.P1.cptOf j`
* `S4.Def_RP_Lefschetz_H2Block`: S4-Lefschetz, L3e2c1: block projections on `H²(K) = coker d¹`
* `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
* `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
* `S4.Def_RP_Lefschetz_FrobSpec`: S4-Lefschetz, L4h part 3: Frobenius data at the boundary
* `S4.Def_RP_EtOrth_AsGeo`: S4-EtOrth, part 12 (COUNT, C5 core): `L_ψ(f)` is geometrically full over `k[X]`
* `S4.Def_RP_EtPi1Geo_Ker`: S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`
* `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
* `S4.Def_RP_EtOrth_Surj`: S4-EtOrth, part 20 (COUNT, freeness): right exactness of `H¹_c` and the order formula
* `S4.Def_RP_EtOrth_FibT`: S4-EtOrth, part 5: dimension bound and projection formula for `A^1_S ⟶ S`
* `S4.Def_RP_EtOrth_FovRel`: S4-EtOrth, part 8: FOV-REL in degrees `≤ 1`
* `S4.Def_RP_EtPi1Geo_LpsiTr`: S4-EtPi1Geo, G11 (LpsiTr): LPSI-CMP (ii), Artin-Schreier over `k' ⊇ 𝔽_q` is the trace
* `S4.Def_RP_EtOrth_FovLine`: S4-EtOrth, part 10: FOV-LINE
* `S4.Def_RP_Lisse2D_Wrap`: S4-Lisse2D, part 0: small-type wrappers for `Λ`-linear cohomology isomorphisms
* `S4.Def_RP_Lisse2D_Fam`: S4-Lisse2D, part 2: the family sheaf `L_ψ(Fn) ⊗ pr_T^* M` on `A^1_T × S`, fibrewise
-/

set_option autoImplicit false

-- ===== S3.SB_Upper =====
section

/-!
# S3-ZetaSB, D1: the Galois-twist upper bound

For `F ⊆ E` with `E / K` Galois (`K = RatFunc Fq`) and `F` with full constant field `Fq`:
* `exists_lift_tower` (U1): Frobenius-fixed points of `R` lift to `S` for a tower `R0 → R → S` with `S` free of
  finite rank over `R0`;
* `piInfR_mem`, `Cinf` (U2): every place over `x = ∞` contains `1/x`, so these places are finite in number;
  `Cinf` is the sum of their degrees;
* `numPoints_le_fixed_add` (U3): `N_m(F) ≤ #{w : Rfin F → L, Frob^m-fixed} + Cinf`;
* `card_Hs_eq` (U4): `|Gal(E/F)| = ℓ0 · |Gal(E/F) ⊓ ker constRes|`;
* `sum_twisted_H_eq` (U5): `Σ_{h ∈ Gal(E/F)} N(h) = |Gal(E/F)| · #{w fixed}`;
* `upper_bound_core` (U6): `N_m(F) ≤ q ^ m + (2 g_E + 1) q ^ (m/2) + Cinf`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section Generic

end Generic

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- (U2) Every place over `x = ∞` contains `1/x`. -/
theorem piInfR_mem (P : HeightOneSpectrum (Places.Rinf Fq F)) : piInfR Fq F ∈ P.asIdeal := by
  haveI := P.isMaximal
  have h1 : (P.asIdeal.comap (algebraMap (Places.Oinf Fq) (Places.Rinf Fq F))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P.asIdeal
  have h2 := IsLocalRing.eq_maximalIdeal h1
  have h3 := IsLocalRing.eq_maximalIdeal (Places.span_piInf_isMaximal Fq)
  have h4 : Places.piInf Fq ∈ P.asIdeal.comap (algebraMap (Places.Oinf Fq) (Places.Rinf Fq F)) := by
    rw [h2, ← h3]; exact Ideal.mem_span_singleton_self _
  exact h4

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_JacRRFam_B =====
section

/-!
# Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)

Port of the second half of `RR_B` (S3-RR) from a finite `Fq` to an arbitrary field `K`, using the
`ℕ∞`-valued codimension `cd` and `Data.AxiomsK` of part A.  The definitions (`gamma`, `iota`,
`genus`, `Omega`, `wsmul`, `IsCanonical`) and the `General` lemmas of `RR_B` are reused unchanged.
Main results: `cd_adelesK` (`dim A/(A(D)+F) = iota D`), `finrank_OmegaK`, `exists_eq_wsmulK`,
`exists_isCanonicalK`, `riemannRochK` (`ℓ D - ℓ (W - D) = deg D + ℓ 0 - g`), `degD_canonicalK`,
`ell_eq_of_large_degDK` (`ℓ D = deg D + ℓ 0 - g` once `deg D > 2g - 2ℓ 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

namespace Data

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] {d : Data K F ι}

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

/-- **Riemann-Roch**: `ℓ D - ℓ (W - D) = deg D + ℓ 0 - g` (`ℓ 0 = 1` for constant field `K`). -/
theorem riemannRochK (hd : d.AxiomsK) {W : ι →₀ ℤ} (hW : d.IsCanonical W) (D : ι →₀ ℤ) :
    (d.ell D : ℤ) - d.ell (W - D) = d.degD D + d.ell 0 - d.genus := by
  have h1 := iota_eq_ellK hd hW D
  have h2 := iota_eqK hd D
  have h3 := genus_eqK hd
  rw [h1] at h2
  linarith

end Data

end RamanujanPetersson.RR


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

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

/-- `Sym^g X → Sym^g X'` induced by `f : B → B'` (on coordinate rings, `Sym^g X' ← ...` contravariantly). -/
noncomputable def symMap (f : B →ₐ[k] B') : SymRing k B g →ₐ[k] SymRing k B' g :=
  ((xMap f).comp (SymRing k B g).val).codRestrict (SymRing k B' g) (fun x => by
    rw [mem_symRing]
    intro σ
    rw [AlgHom.comp_apply, ← xMap_smul]
    exact congrArg _ (smul_symRing σ x))

end Map

section Section

end Section

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacChunkA_Pt =====
section

/-!
# Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`

For a strict chunk `C` with `H := C.H` and `G := G C.H`:
* `ι_eq_iff_mul`: for closed `x y`, `ι σ x = ι τ y ↔ σ λ_x = τ λ_y`;
* `Pt C : {g : G // IsClosed {g}} → C.H`, `ι σ x ↦ σ λ_x` (`Pt_ι`), equivariant for the left action (`Pt_L`);
* `PtEquiv C : {g : G // IsClosed {g}} ≃ C.H`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

section Charts

end Charts

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

lemma isClosed_chX (g : G C.H) (hg : IsClosed {g}) : IsClosed {C.chX g} :=
  isClosed_of_ι C.H _ _ (by rw [C.ch_spec]; exact hg)

/-- The element of `H` named by a closed point of `G`: `ι σ x ↦ σ λ_x`. -/
noncomputable def Pt (g : {g : G C.H // IsClosed {g}}) : C.H :=
  ⟨(C.chS g.1 : Bir k X) * C.lamB (C.chX g.1) (C.isClosed_chX g.1 g.2),
    mul_mem (C.chS g.1).2 (C.lamB_mem_H _ _)⟩

lemma Pt_ι (σ : C.H) (x : X) (hx : IsClosed {x}) :
    (C.Pt ⟨ι C.H σ x, isClosed_ι C.H σ x hx⟩ : Bir k X) = (σ : Bir k X) * C.lamB x hx :=
  (C.ι_eq_iff_mul _ _ _ (C.isClosed_chX _ (isClosed_ι C.H σ x hx)) x hx).1 (C.ch_spec _)

lemma Pt_injective : Function.Injective C.Pt := by
  intro g g' h
  apply Subtype.ext
  rw [← C.ch_spec g.1, ← C.ch_spec g'.1]
  exact (C.ι_eq_iff_mul _ _ _ (C.isClosed_chX g.1 g.2) _ (C.isClosed_chX g'.1 g'.2)).2
    (congrArg Subtype.val h)

lemma Pt_surjective : Function.Surjective C.Pt := by
  intro h
  obtain ⟨x, hx⟩ := exists_closedPoint k (X := X)
  let σ : C.H := ⟨(h : Bir k X) * (C.lamB x hx)⁻¹, mul_mem h.2 (inv_mem (C.lamB_mem_H x hx))⟩
  refine ⟨⟨ι C.H σ x, isClosed_ι C.H σ x hx⟩, Subtype.ext ?_⟩
  rw [C.Pt_ι σ x hx]
  exact inv_mul_cancel_right _ _

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_IsogDegB_SepFF =====
section

/-!
# S4-IsogDegB, file SepFF: an injective differential makes the isogeny separable (Sep-4b)

`φ♯ : 𝒪_{A,φ e} → 𝒪_{A,e}` is formally unramified (file Sep). Composing with the localization
`𝒪_{A,e} → K(A)` and restricting scalars to `φ^* K(A)` makes `K(A) / φ^* K(A)` formally unramified,
hence separable. So `deg φ = [K(A) : φ^* K(A)]_s = #Ker φ(k)` (IsogDegA, L24 + L26).
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Abstract

end Abstract

section Variety

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

/-- **Sep-4b.** An injective differential makes `K(A) / φ^* K(A)` separable. -/
theorem isSeparable_of_injective (φ : A ⟶ A) [IsMonHom φ] [IsAlgClosed k] [IsProper A.hom]
    [IsIntegral A.left] [IsDominant φ.left] (hinj : Function.Injective (dφ φ)) :
    @Algebra.IsSeparable A.left.functionField A.left.functionField _ _ (ffAlgebra φ.left) := by
  let _ : Algebra (A.left.presheaf.stalk (φ.left (pt A 1))) (A.left.presheaf.stalk (pt A 1)) :=
    (φ.left.stalkMap (pt A 1)).hom.toAlgebra
  have := formallyUnramified_of_injective φ hinj
  exact isSeparable_of_square (hKL := ffAlgebra φ.left) (hfin := ffMap_finite A φ)
    (A.left.presheaf.stalkSpecializes
      ((genericPoint_spec A.left).specializes (Set.mem_univ (φ.left (pt A 1))))).hom
    (congrArg CommRingCat.Hom.hom (stalkSpec_ffMap φ.left (pt A 1))).symm

end Variety

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IntersectC_Pit2 =====
section

/-!
# S4-IntersectC, file Pit2: Krull at translated intersections; many `k`-points (L36, O8)

* `infinite_pts`: a closed set containing a proper specialization `z ⤳ y` has infinitely many
  `k`-points (Jacobson).
* `locPrin_effI`: the ideal sheaf of an effective Weil divisor is locally principal.
* `pit_transl`: a point of codimension `> i` in the intersection of `i` translates of `effI D` has a
  proper generalization in that intersection.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory
  TopologicalSpace

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB

section Pts

end Pts

section Transl

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- **Krull at translates**: a point of codimension `> i` in the intersection of `i` translates of
`effI D` has a proper generalization in that intersection. -/
theorem pit_transl [IsIntegral A.left] [IsLocallyNoetherian A.left]
    (hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x))
    {D : AlgebraicCycle A.left ℤ} (hD : D ∈ weilDivisors A.left)
    (hfin : (Function.support D).Finite) {i : ℕ}
    (a : Fin i → (𝟙_ (Over (Spec (.of k))) ⟶ A)) {y : A.left}
    (hy : y ∈ ((Zid A (fun _ => effI D) a).support : Set A.left))
    (hi : (i : ℕ∞) < Order.coheight y) :
    ∃ z ∈ ((Zid A (fun _ => effI D) a).support : Set A.left), z ≠ y ∧ z ⤳ y := by
  have hI : ∀ (j : Fin i) (x : A.left), ∃ W : A.left.affineOpens, x ∈ (W : A.left.Opens) ∧
      ∃ u, ((effI D).comap (transl A (a j)).left).ideal W = Ideal.span {u} := fun j x => by
    have := isIso_translL A (a j)
    exact locPrin_comap_iso _ _ (locPrin_effI hufd hD hfin) x
  obtain ⟨W, hyW, v, hv⟩ := exists_span_of_iSup _ hI y
  exact exists_gen_of_span (Zid A (fun _ => effI D) a) W hyW v hv hy hi

end Transl

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_JacAlg_Multiset =====
section

/-!
# Core B algebra, part 3: the multiset lemma with RH (A6, L7)

If `∏_{a ∈ A} (1 - a^m) = ∏_{b ∈ B} (1 - b^m)` for every `m ≥ 1`, the `a` are nonzero and every `b`
has `‖b‖ = r > 1`, then `A = B` (`multiset_eq_of_prod_one_sub_pow`; RH enters as `‖b‖ = r`).

Method (group rings, no analysis): put `onePoly Y = ∏_{y ∈ Y} (1 - [y])` in `ℤ[H]`.
1. `onePoly_eq_of_prod_eq`: the identity for all `m ≥ 1` gives `onePoly A = onePoly B` in `ℤ[ℂˣ]`
   (S3-ExpSum's exponential-polynomial uniqueness).
2. Push to `ℤ[Multiplicative ℝ]` along `z ↦ log ‖z‖` (a domain): `eq_replicate_of_onePoly_eq` shows
   `∏ (1 - [y]) = (1 - [c])^n` with `c > 0` forces `Y = {c, ..., c}` (lowest-term arguments
   `onePoly_coeff_inf`, `onePoly_coeff_of_lt`, then cancel one factor and induct).
3. So `‖a‖ = r` for all `a`, and the coefficients at `‖t‖ = r` are `-count t A = -count t B`.
Without RH this fails: `{2, 3, 5, 1/30}` and `{1/2, 1/3, 1/5, 30}`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open MonoidAlgebra

section Graded

end Graded

/-! ### Step 2: in `ℤ[Multiplicative ℝ]`, `∏ (1 - [y]) = (1 - [c])^n` forces `Y = {c, ..., c}` -/

section Real

end Real

/-! ### Steps 1 and 3: from `ℂ` to the group rings and back -/

section Complex

/-- The same with `‖b‖ = √q`, `q > 1` (the RH shape of S3-ZetaSB). -/
theorem multiset_eq_of_prod_one_sub_pow_sqrt (A B : Multiset ℂ) {q : ℝ} (hq : 1 < q)
    (hA : (0 : ℂ) ∉ A) (hB : ∀ b ∈ B, ‖b‖ = Real.sqrt q)
    (h : ∀ m : ℕ, 1 ≤ m → (A.map fun a => 1 - a ^ m).prod = (B.map fun b => 1 - b ^ m).prod) :
    A = B := by
  refine multiset_eq_of_prod_one_sub_pow A B ?_ hA hB h
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one hq

end Complex

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_ArtinSchreier =====
section

/-!
# S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)

For `f ∈ A` the roots `y` of `X^q - X + f` (`y - y^q = f`) lie in `K_U` (part 1), and `σ ↦ σ y - y ∈ F_q`
is a continuous character `asChar : π₁(U) → F_q`. At an arithmetic Frobenius of a closed point `P` its value is
`-Tr_{k(P)/F_q}(f mod P)`; at the geometric Frobenius it is `+Tr` (Katz's `ψ(Tr f(x))`).
`L_ψ(f)` is the rank-one lisse sheaf `σ ↦ ψ(asVal σ)`; its eigenvalues are `q`-th roots of unity,
so it is pure of weight `0`. Coefficients: any commutative ring, e.g. `Z_l[ζ_p]` with `ψ_q = ψ ∘ Tr_{F_q/F_p}`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace ArtinSchreier

section Char

variable (Fq : Type) [Field Fq] [Fintype Fq]
variable (A K : Type) [CommRing A] [Field K] [Algebra A K] [Algebra Fq A] [Algebra Fq K]
  [IsScalarTower Fq A K]

theorem asVal_mul (f : A) (σ τ : Pi1 A K) :
    asVal Fq A K f (σ * τ) = asVal Fq A K f σ + asVal Fq A K f τ := by
  have h := smul_asRootU Fq A K f (σ * τ)
  rw [AlgEquiv.mul_apply, smul_asRootU Fq A K f τ, map_add, map_cU, smul_asRootU Fq A K f σ, add_assoc,
    ← cU_add] at h
  exact (cU_injective Fq A K (add_left_cancel h)).symm

/-- The Artin-Schreier character `π₁(U) → (F_q, +)`. -/
noncomputable def asChar (f : A) : Pi1 A K →* Multiplicative Fq :=
  MonoidHom.mk' (fun σ => Multiplicative.ofAdd (asVal Fq A K f σ)) fun σ τ => by
    show Multiplicative.ofAdd (asVal Fq A K f (σ * τ)) =
      Multiplicative.ofAdd (asVal Fq A K f σ) * Multiplicative.ofAdd (asVal Fq A K f τ)
    rw [asVal_mul, ofAdd_add]

theorem asChar_apply (f : A) (σ : Pi1 A K) :
    asChar Fq A K f σ = Multiplicative.ofAdd (asVal Fq A K f σ) := rfl

theorem asVal_one (f : A) : asVal Fq A K f 1 = 0 := by
  have h := map_one (asChar Fq A K f)
  rwa [asChar_apply, ofAdd_eq_one] at h

theorem asVal_inv (f : A) (σ : Pi1 A K) : asVal Fq A K f σ⁻¹ = - asVal Fq A K f σ := by
  have h := map_inv (asChar Fq A K f) σ
  rw [asChar_apply, asChar_apply, ← ofAdd_neg] at h
  exact Multiplicative.ofAdd.injective h

end Char

section Trace

end Trace

section Sheaf

variable (Fq : Type) [Field Fq] [Fintype Fq]
variable (A K : Type) [CommRing A] [Field K] [Algebra A K] [Algebra Fq A] [Algebra Fq K]
  [IsScalarTower Fq A K]
variable {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)

/-- The character `σ ↦ ψ(asVal σ)` of `π₁(U)`. -/
noncomputable def lpsiChar (f : A) : Pi1 A K →* Λ := ψ.toMonoidHom.comp (asChar Fq A K f)

theorem lpsiChar_apply (f : A) (σ : Pi1 A K) : lpsiChar Fq A K ψ f σ = ψ (asVal Fq A K f σ) := rfl

/-- The Artin-Schreier sheaf `L_ψ(f)`: the rank-one representation `σ ↦ ψ(asVal σ)` of `π₁(U)` on `Λ`. -/
noncomputable def lpsi (f : A) : Representation Λ (Pi1 A K) Λ :=
  (Algebra.lmul Λ Λ).toRingHom.toMonoidHom.comp (lpsiChar Fq A K ψ f)

theorem lpsi_apply (f : A) (σ : Pi1 A K) (x : Λ) :
    lpsi Fq A K ψ f σ x = ψ (asVal Fq A K f σ) * x := rfl

end Sheaf

section Zeta

end Zeta

end ArtinSchreier
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPBC_B_ProjB =====
section

/-!
# S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`

* `addBiprodIso F A B : F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B` for an additive functor `F`;
* `hcBiprod`: `H^q_c(G ⊞ G') ≃+ H^q_c(G) × H^q_c(G')`;
* `unitPow Λ Y r = Λ ⊞ (Λ ⊞ ... )` (`r + 1` copies), `hcTensUnitPow`: `H^q_c(G ⊗ f'^* Λ^{r+1}) ≃+ H^q_c(G)^{r+1}`;
* `fibTensIsoGen`: `ι_X^*(F ⊗ f^* K) ≅ ι_X^* F ⊗ f_s^* K'` for `s^* K ≅ K'`;
* **`proj_stalk`**: for `s^* K ≅ Λ^{r+1}`: `(R^q f_!(F ⊗ f^* K))_s ≃+ ((R^q f_! F)_s)^{r+1}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

universe u

section Gen

end Gen

section HcAdd

end HcAdd

section Proj

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B) (Λ : Type u) [CommRing Λ]

/-- **Projection formula on stalks** (`P7`, `K` free of rank `r + 1` at `s`):
`(R^q f_!(F ⊗ f^* K))_s ≃+ ((R^q f_! F)_s)^{r+1}`. -/
theorem proj_stalk (hg : PBCGood Λ c.fbar s) (F : EtSh Λ X) (K : EtSh Λ B) (r : ℕ)
    (e : (pull s.pt Λ).obj K ≅ unitPow Λ (Spec (CommRingCat.of s.Ω)) r) (q : ℕ) :
    Nonempty (ToType ((s.stalkF Λ).obj ((c.Rshriek Λ q).obj (F ⊗ (pull f Λ).obj K))) ≃+
      (Fin (r + 1) → ToType ((s.stalkF Λ).obj ((c.Rshriek Λ q).obj F)))) := by
  obtain ⟨e1⟩ := rshriek_stalk c s Λ hg (F ⊗ (pull f Λ).obj K) q
  obtain ⟨e2⟩ := rshriek_stalk c s Λ hg F q
  exact ⟨e1.trans ((hcIso Λ (fibCpt c s) (fibTensIsoGen c s Λ F K e) q).trans
    ((hcTensUnitPow Λ (fibCpt c s) _ q r).trans (AddEquiv.piCongrRight fun _ => e2.symm)))⟩

end Proj

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtPBC_C2_EFree =====
section

/-!
# S4-EtPBC-C2, part 12: `e_of_freeStalk` (row ADAPT)

For a geometric point `s` of `B` and an étale sheaf `K` on `B` whose stalk `K_s` is free of rank `r + 1`,
`s^*K ≅ Λ^{r+1}` on `Spec Ω` (**`e_of_freeStalk`**), so `S4-EtPBC-B`'s `proj_stalk` applies
(**`proj_stalk_free`**). No lisse hypothesis: on `Spec Ω` (`Ω` separably closed) the stalk functor at the
unique point is fully faithful (**`ffSpec`**, from `specField_homEquiv` with trivial Galois group), and the
stalk of `s^*K` there is `K_s` (**`stalkPullIso`**: `pullStalkIso` and the point isomorphism induced by the
isomorphism `Spec Ω̄ ≅ Spec Ω` of the geometric point at `⊥`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC

universe u

variable (Λ : Type u) [CommRing Λ]

section Spec

end Spec

section Pt

end Pt

variable {B : Scheme.{u}} (s : GeomPt B)

/-- **`proj_stalk` for free stalks**: `(R^q f_!(F ⊗ f^*K))_s ≃+ ((R^q f_! F)_s)^{r+1}` when `K_s` is free of
rank `r + 1` and `PBCGood` holds at `s`. -/
theorem proj_stalk_free {X : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (hg : PBCGood Λ c.fbar s) (F : EtSh Λ X)
    (K : EtSh Λ B) (r : ℕ) (b : Module.Basis (Fin (r + 1)) Λ ((s.stalkF Λ).obj K)) (q : ℕ) :
    Nonempty (ToType ((s.stalkF Λ).obj ((c.Rshriek Λ q).obj (F ⊗ (pull f Λ).obj K))) ≃+
      (Fin (r + 1) → ToType ((s.stalkF Λ).obj ((c.Rshriek Λ q).obj F)))) :=
  proj_stalk c s Λ hg F K r (e_of_freeStalk Λ s K r b) q

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_PerfectCx_CxH =====
section

/-!
# S4-PD (5), E3: the cohomology of the cone complex

For the cone complex `K(M) : M → Z¹(Γ; M) × M^S → Π_s Z¹(Γ ⊓ I s; M)` (`cx0`, `cx1`):
* `H⁰(K) = 0` when `S` is nonempty (`cx0_injective`, `ker_cx0`);
* `ker d¹ ≃ Z1c` (`kerEquivZ1c`), carrying `im d⁰` onto `B1c` (`map_range_cx0`), hence
  `im d⁰ = B1c` inside `Z1c` (`cx0c`, `range_cx0c`), so `H¹(K) ≃ H1c ρ Γ I` (`h1Equiv`), the compactly supported `H¹` of S4-CurveCoh;
* `H²(K) := coker d¹` (`H2K`), identified with the cone `H²` in E4.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh

noncomputable section

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

/-- `H²(K(M)) = coker d¹`. -/
abbrev H2K : Type := ((s : S) → Z1 ρ (Γ ⊓ I s)) ⧸ LinearMap.range (cx1 ρ Γ I hρ)

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_FrobIso =====
section

/-!
# S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula

The cone Frobenius (`frob1`, `frob2` of `Def_RP_PerfectCx_Frob`) preserves `ker d¹` (`frobKer`), where it is the
`twistc` operator of `CurveCoh_Pair` (`kerEquivZ1c_frobKer`), so it induces `frobH1c` on `H¹_c` (`frobH1c_kerEquiv`);
it also induces `frobH2K` on `H²(K) = coker d¹`. On the perfect complex `PC` the Frobenius `frobPC` is
`Gf`-equivariant (`frobPC_equiv`) and the identifications `(PC i ⊗ M)_{Gf} ≅ K^i(M)` carry `frobPC i ⊗ id` to the
cone Frobenius with coefficients `τ ∘ π` (`pcIso0_frob`, `pcIso1_frob`, `pcIso2_frob`). Hence (`lefschetz_frob`)
`Tr(F | M) - Tr(F | K¹(M)) + Tr(F | K²(M)) = Σ_c L(frobPC)[c] · Tr(τ(c)⁻¹ | M)` (SGA 4½, *Rapport*).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings Representation TensorProduct

noncomputable section

section H

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) [Γ.Normal] {S : Type}
  (I : S → Subgroup G) (ψ : G) (t : S → S) (h : S → Γ) (hρ : IsOpen (ρ.ker : Set G))

/-- The Frobenius on `H²(K) = coker d¹`. -/
def frobH2K (hI : BdryCompat Γ I ψ t h) : H2K ρ Γ I hρ →ₗ[k] H2K ρ Γ I hρ :=
  Submodule.mapQ _ _ (frob2 ρ Γ I ψ t h hI) fun x hx => by
    obtain ⟨p, rfl⟩ := LinearMap.mem_range.1 hx
    exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨frob1 ρ Γ ψ t h p,
      LinearMap.congr_fun (cx1_frob (ρ := ρ) (Γ := Γ) (I := I) (ψ := ψ) (t := t) (h := h) (hρ := hρ) (hI := hI)) p⟩)

theorem frobH2K_mk (hI : BdryCompat Γ I ψ t h) (e : (s : S) → Z1 ρ (Γ ⊓ I s)) :
    frobH2K ρ Γ I ψ t h hρ hI (Submodule.Quotient.mk e) = Submodule.Quotient.mk (frob2 ρ Γ I ψ t h hI e) :=
  rfl

end H

section Model

end Model

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Top =====
section

/-!
# S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact

* `cokRep f`, `cokMk f`: the representation on `coker f` for an intertwining map `f`, and `W → coker f`.
* `coinvCokEquiv`: `((W ⊗ M)_G) / im (V ⊗ M)_G ≃ (coker f ⊗ M)_G` (right exactness of `(· ⊗ M)_G`).
* `topEquiv`: for the perfect complex, `H²(K(M)) = coker d¹_K ≃ (C ⊗ M)_{Gf}` with `C := coker d¹` on `P`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra Representation TensorProduct

noncomputable section

section RExact

end RExact

section Top

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)
  (hπ : IsOpen (π.ker : Set G)) {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)
  [Finite Λ] [Finite Gf] [Finite M] {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0)
  (hall : H2All Λ G Γ l N) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N)

include hall in
/-- **Top degree of the perfect complex**: `H²(K(M)) ≃ (C ⊗ M)_{Gf}`, `C = coker (d¹ : P¹ → P²)`. -/
def topEquiv [Fintype S] [DecidableEq S] :
    H2K (τ.comp π) Γ I (isOpen_comp_ker π τ hπ) ≃ₗ[Λ] Coinvariants ((cokRep (d1I Λ π Γ I hπ)).tprod τ) :=
  (Submodule.Quotient.equiv _ _ (iso2 π Γ I hπ τ hΛ hallI) (map_iso2_range_d1 π Γ I hπ τ hΛ hall hallI)).symm ≪≫ₗ
    coinvCokEquiv (d1I Λ π Γ I hπ) τ

include hall in
theorem topEquiv_mk [Fintype S] [DecidableEq S] (e : (s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) (m : M) :
    topEquiv π Γ I hπ τ hΛ hall hallI (Submodule.Quotient.mk (iso2 π Γ I hπ τ hΛ hallI (Coinvariants.mk _ (e ⊗ₜ m)))) =
      Coinvariants.mk _ (Submodule.Quotient.mk e ⊗ₜ m) := by
  simp only [topEquiv, LinearEquiv.trans_apply, Submodule.Quotient.equiv_symm, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

end Top

end

end PerfectCx
end RamanujanPetersson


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

end Top

section Gen

variable (Fq : Type) [Field Fq] [Fintype Fq] (A : Type) [CommRing A] [IsDomain A] [Algebra Fq A]

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra Fq K] [IsScalarTower Fq A K]

/-- **`σ` moves the root by `-asVal`**: the deck element of `σ` at the lift through `y` is `-asVal (genToPi1 σ) f`. -/
theorem actOfL_gen (f : A) (σ : Gal (genPt A)) :
    actOfL ((etaA A).map (cls Fq (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f)))
      (liftAt Fq ((etaA A).pt ≫ cls Fq (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f)) (yGen Fq A K f))
      (liftAt_map Fq (etaA A) _ (yGen_root Fq A K f)) (galSpec (genPt A) σ)
      (map_aut _ (etaA A) (galSpec_comp (genPt A) σ)) =
    Multiplicative.ofAdd (-asVal Fq A K f (genToPi1 A K σ)) := by
  refine (actOfL_liftAt_iff Fq ((etaA A).map (cls Fq (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f)))
    (yGen_root Fq A K f) _ _ _).2 ?_
  have e2 : ptι Fq ((etaA A).pt ≫ cls Fq (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f))
      (-asVal Fq A K f (genToPi1 A K σ)) = genEmb A K (cU Fq A K (-asVal Fq A K f (genToPi1 A K σ))) := by
    rw [ptι_cls, RingHom.comp_apply, topHom_ιA Fq A K]
  have e3 : σ (genEmb A K (-asRootU Fq A K f)) =
      genEmb A K (-asRootU Fq A K f) + genEmb A K (cU Fq A K (-asVal Fq A K f (genToPi1 A K σ))) := by
    rw [← genEmb_genToPi1, map_neg, smul_asRootU, neg_add, map_add]
    congr 2
    simp only [cU, map_neg]
  exact (autHom_galSpec A σ _).trans (e3.trans (congrArg (yGen Fq A K f + ·) e2.symm))

variable (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- **The bridge at the generic point** (morphism form): `σ ∈ Gal(Ω/κ(η))` acts on `L_ψ(f)_η̄ ≅ Λ` by
`lpsiChar f (genToPi1 σ) = ψ(asVal (genToPi1 σ) f)`. -/
theorem bridgeStalk_aut (f : A) (σ : Gal (genPt A)) :
    ((geomPtAt (genPt A)).stalkAut Λ (galSpec (genPt A) σ) (galSpec_comp (genPt A) σ)).app
        ((pull (cls Fq (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f)) Λ).obj (Lu Fq Λ ψ)) ≫
          (bridgeStalk Fq A K Λ ψ f).hom =
      (bridgeStalk Fq A K Λ ψ f).hom ≫ smulHom Λ (lpsiChar Fq A K ψ f (genToPi1 A K σ)) := by
  refine (stalkL_stalkAut_hom Fq Λ ψ (etaA A) (cls Fq (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f))
    (liftAt Fq ((etaA A).pt ≫ cls Fq (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f)) (yGen Fq A K f))
    (liftAt_map Fq (etaA A) _ (yGen_root Fq A K f)) (galSpec_comp (genPt A) σ)).trans ?_
  refine (congrArg (fun c => (bridgeStalk Fq A K Λ ψ f).hom ≫ smulHom Λ (ψ (-deckVal Fq c)))
    (actOfL_gen Fq A K f σ)).trans ?_
  show (bridgeStalk Fq A K Λ ψ f).hom ≫ smulHom Λ (ψ (-(-asVal Fq A K f (genToPi1 A K σ)))) = _
  rw [neg_neg, lpsiChar_apply]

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

variable (Fq : Type) [Field Fq] [Fintype Fq] (A : Type) [CommRing A] [IsDomain A] [Algebra Fq A]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra Fq K] [IsScalarTower Fq A K]
  [IsIntegrallyClosed A] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- **The bridge**: `bridgeEquiv` turns the fibre representation of `L_ψ(f)` into S4-ArtinSchreier's `lpsi f`
(stated with `pull (cls ..)`; `Lpsi` is this sheaf by definition). -/
theorem isEquivariant_bridge (f : A)
    (hF : IsLisse Λ ((pull (cls Fq (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f)) Λ).obj (Lu Fq Λ ψ))) :
    CurveCoh.IsEquivariant (EssSurj.fibRep A K _ hF) (lpsi Fq A K ψ f) (bridgeEquiv Fq A K Λ ψ f).toLinearMap :=
  isEquivariant_of_aut A K Λ hF (bridgeStalk Fq A K Λ ψ f) (lpsiChar Fq A K ψ f) (bridgeStalk_aut Fq A K Λ ψ f)

end Bridge

section H1c

end H1c

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_Lefschetz_H2Block =====
section

/-!
# S4-Lefschetz, L3e2c1: block projections on `H²(K) = coker d¹`

* `h2Map`: the map on `H2K` induced by degree-1/2 maps commuting with `d¹`, with its composition and
  intertwining laws (`h2Map_comp_eq`, `h2Map_comp_eq_id`, `h2Map_comm`) and `frobH2K_eq_h2Map`;
* for the total cone `PC` (coefficients `Λ[Gf]`): `h2Op γ ψ` (from `ρPC γ⁻¹ ∘ frobPC`) and the block projection
  `h2PB ω` (from `PB ω`);
* for a fixed block `ω = π(Γ) a`: `h2Q`/`h2J` (from `QB`/`JB`) with `h2Q ∘ h2J = id`, `h2PB ω = h2J ∘ h2Q`,
  `h2Q ∘ h2Op = frobH2K ∘ h2Q`, and the headline `trace_h2_block`:
  `Tr(h2PB ω ∘ h2Op | H²K(PC)) = Tr(frobH2K | H²K(KN))`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section H2Map

variable {k : Type} [CommRing k] {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N]
  (ρ : Representation k A M) (σ : Representation k B N) (Γ : Subgroup A) (Γ' : Subgroup B) {S : Type}
  (I : S → Subgroup A) (I' : S → Subgroup B) (hρ : IsOpen (ρ.ker : Set A)) (hσ : IsOpen (σ.ker : Set B))

/-- The map on `H²(K) = coker d¹` induced by degree-1/2 maps commuting with `d¹`. -/
def h2Map (f1 : Z1 ρ Γ × (S → M) →ₗ[k] Z1 σ Γ' × (S → N))
    (f2 : ((s : S) → Z1 ρ (Γ ⊓ I s)) →ₗ[k] ((s : S) → Z1 σ (Γ' ⊓ I' s)))
    (hf : ∀ p, cx1 σ Γ' I' hσ (f1 p) = f2 (cx1 ρ Γ I hρ p)) : H2K ρ Γ I hρ →ₗ[k] H2K σ Γ' I' hσ :=
  Submodule.mapQ _ _ f2 fun x hx => by
    obtain ⟨p, rfl⟩ := LinearMap.mem_range.1 hx
    exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨f1 p, hf p⟩)

theorem h2Map_mk (f1 : Z1 ρ Γ × (S → M) →ₗ[k] Z1 σ Γ' × (S → N))
    (f2 : ((s : S) → Z1 ρ (Γ ⊓ I s)) →ₗ[k] ((s : S) → Z1 σ (Γ' ⊓ I' s)))
    (hf : ∀ p, cx1 σ Γ' I' hσ (f1 p) = f2 (cx1 ρ Γ I hρ p)) (e : (s : S) → Z1 ρ (Γ ⊓ I s)) :
    h2Map ρ σ Γ Γ' I I' hρ hσ f1 f2 hf (Submodule.Quotient.mk e) = Submodule.Quotient.mk (f2 e) :=
  rfl

variable {ρ σ Γ Γ' I I' hρ hσ}

/-- Round trip `ρ → σ → ρ`: determined by the degree-2 composite. -/
theorem h2Map_comp_eq {f1 : Z1 ρ Γ × (S → M) →ₗ[k] Z1 σ Γ' × (S → N)}
    {f2 : ((s : S) → Z1 ρ (Γ ⊓ I s)) →ₗ[k] ((s : S) → Z1 σ (Γ' ⊓ I' s))}
    {hf : ∀ p, cx1 σ Γ' I' hσ (f1 p) = f2 (cx1 ρ Γ I hρ p)}
    {g1 : Z1 σ Γ' × (S → N) →ₗ[k] Z1 ρ Γ × (S → M)}
    {g2 : ((s : S) → Z1 σ (Γ' ⊓ I' s)) →ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s))}
    {hg : ∀ p, cx1 ρ Γ I hρ (g1 p) = g2 (cx1 σ Γ' I' hσ p)}
    {k1 : Z1 ρ Γ × (S → M) →ₗ[k] Z1 ρ Γ × (S → M)}
    {k2 : ((s : S) → Z1 ρ (Γ ⊓ I s)) →ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s))}
    {hk : ∀ p, cx1 ρ Γ I hρ (k1 p) = k2 (cx1 ρ Γ I hρ p)} (e : ∀ x, k2 x = g2 (f2 x)) :
    h2Map ρ ρ Γ Γ I I hρ hρ k1 k2 hk =
      h2Map σ ρ Γ' Γ I' I hσ hρ g1 g2 hg ∘ₗ h2Map ρ σ Γ Γ' I I' hρ hσ f1 f2 hf :=
  Submodule.linearMap_qext _ (LinearMap.ext fun x =>
    congrArg (Submodule.Quotient.mk (p := LinearMap.range (cx1 ρ Γ I hρ))) (e x))

/-- Round trip `ρ → σ → ρ` equal to the identity in degree 2. -/
theorem h2Map_comp_eq_id {f1 : Z1 ρ Γ × (S → M) →ₗ[k] Z1 σ Γ' × (S → N)}
    {f2 : ((s : S) → Z1 ρ (Γ ⊓ I s)) →ₗ[k] ((s : S) → Z1 σ (Γ' ⊓ I' s))}
    {hf : ∀ p, cx1 σ Γ' I' hσ (f1 p) = f2 (cx1 ρ Γ I hρ p)}
    {g1 : Z1 σ Γ' × (S → N) →ₗ[k] Z1 ρ Γ × (S → M)}
    {g2 : ((s : S) → Z1 σ (Γ' ⊓ I' s)) →ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s))}
    {hg : ∀ p, cx1 ρ Γ I hρ (g1 p) = g2 (cx1 σ Γ' I' hσ p)} (e : ∀ x, g2 (f2 x) = x) :
    h2Map σ ρ Γ' Γ I' I hσ hρ g1 g2 hg ∘ₗ h2Map ρ σ Γ Γ' I I' hρ hσ f1 f2 hf = LinearMap.id :=
  Submodule.linearMap_qext _ (LinearMap.ext fun x =>
    congrArg (Submodule.Quotient.mk (p := LinearMap.range (cx1 ρ Γ I hρ))) (e x))

/-- Intertwining: `f ∘ o = r ∘ f` in degree 2 gives the same on `H²`. -/
theorem h2Map_comm {f1 : Z1 ρ Γ × (S → M) →ₗ[k] Z1 σ Γ' × (S → N)}
    {f2 : ((s : S) → Z1 ρ (Γ ⊓ I s)) →ₗ[k] ((s : S) → Z1 σ (Γ' ⊓ I' s))}
    {hf : ∀ p, cx1 σ Γ' I' hσ (f1 p) = f2 (cx1 ρ Γ I hρ p)}
    {o1 : Z1 ρ Γ × (S → M) →ₗ[k] Z1 ρ Γ × (S → M)}
    {o2 : ((s : S) → Z1 ρ (Γ ⊓ I s)) →ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s))}
    {ho : ∀ p, cx1 ρ Γ I hρ (o1 p) = o2 (cx1 ρ Γ I hρ p)}
    {r1 : Z1 σ Γ' × (S → N) →ₗ[k] Z1 σ Γ' × (S → N)}
    {r2 : ((s : S) → Z1 σ (Γ' ⊓ I' s)) →ₗ[k] ((s : S) → Z1 σ (Γ' ⊓ I' s))}
    {hr : ∀ p, cx1 σ Γ' I' hσ (r1 p) = r2 (cx1 σ Γ' I' hσ p)} (e : ∀ x, f2 (o2 x) = r2 (f2 x)) :
    h2Map ρ σ Γ Γ' I I' hρ hσ f1 f2 hf ∘ₗ h2Map ρ ρ Γ Γ I I hρ hρ o1 o2 ho =
      h2Map σ σ Γ' Γ' I' I' hσ hσ r1 r2 hr ∘ₗ h2Map ρ σ Γ Γ' I I' hρ hσ f1 f2 hf :=
  Submodule.linearMap_qext _ (LinearMap.ext fun x =>
    congrArg (Submodule.Quotient.mk (p := LinearMap.range (cx1 σ Γ' I' hσ))) (e x))

variable (ρ Γ I hρ) in
theorem frobH2K_eq_h2Map [Γ.Normal] (ψ : A) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h) :
    frobH2K ρ Γ I ψ t h hρ hI = h2Map ρ ρ Γ Γ I I hρ hρ (frob1 ρ Γ ψ t h) (frob2 ρ Γ I ψ t h hI)
      (fun p => LinearMap.congr_fun (cx1_frob (ρ := ρ) (Γ := Γ) (I := I) (ψ := ψ) (t := t) (h := h)
        (hρ := hρ) (hI := hI)) p) :=
  rfl

end H2Map

section Total

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)
  (hπ : IsOpen (π.ker : Set G))

variable (Λ) in
/-- The twisted Frobenius `ρPC γ⁻¹ ∘ frobPC ψ` on `H²K` of the total cone. -/
def h2Op [Γ.Normal] (γ : Gf) (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h) :
    Module.End Λ (H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ)) :=
  h2Map (regRep Λ π) (regRep Λ π) Γ Γ I I (isOpen_regRep_ker π hπ) (isOpen_regRep_ker π hπ)
    (ρPC Λ π Γ I 1 γ⁻¹ ∘ₗ frobPC Λ π Γ I ψ t h hI 1) (ρPC Λ π Γ I 2 γ⁻¹ ∘ₗ frobPC Λ π Γ I ψ t h hI 2)
    (op_cx1 π Γ I hπ γ ψ t h hI)

variable [Finite Gf]

variable (Λ) in
/-- The block projection `PB ω` on `H²K` of the total cone. -/
def h2PB (ω : Blk (Γ.map π)) : Module.End Λ (H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ)) :=
  h2Map (regRep Λ π) (regRep Λ π) Γ Γ I I (isOpen_regRep_ker π hπ) (isOpen_regRep_ker π hπ)
    (PB Λ π Γ I ω 1) (PB Λ π Γ I ω 2) fun p => LinearMap.congr_fun
      (cx1_pull (ρ := regRep Λ π) (σ := regRep Λ π) (I := I) (I' := I) (φ := MonoidHom.id Γ)
        (hφ := continuous_id) (φs := fun s => MonoidHom.id ↥(Γ ⊓ I s)) (hφs := fun _ => continuous_id)
        (q := eB (Γ.map π) ω) (hq := fun x m => eB_regRep π Γ ω x.2 m)
        (hqs := fun _ x m => eB_regRep π Γ ω (Subgroup.mem_inf.1 x.2).1 m)
        (hρ := isOpen_regRep_ker π hπ) (hσ := isOpen_regRep_ker π hπ) (hφsc := fun _ _ => rfl)) p

end Total

section Block

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G) {H G' : Subgroup G}
  (σH : Representation Λ (H.subgroupOf G') Λ) (hπ : IsOpen (π.ker : Set G))
  (hσB : IsOpen ((σB σH).ker : Set G'))
  (hΓ : Γ ≤ G') (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
  (hσ : ∀ h, σH h = 1) (a : Gf)

/-- `QB` on `H²K`: total cone → `G'`-cone. -/
def h2Q : H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ) →ₗ[Λ]
    H2K (σB σH) (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') hσB :=
  h2Map (regRep Λ π) (σB σH) Γ (Γ.subgroupOf G') I (fun s => (I s).subgroupOf G') (isOpen_regRep_ker π hπ) hσB
    (QB π Γ I σH hHΓ hcov hσ a 1) (QB π Γ I σH hHΓ hcov hσ a 2) fun p => LinearMap.congr_fun
      (cx1_pull (ρ := regRep Λ π) (σ := σB σH) (I := I) (I' := fun s => (I s).subgroupOf G')
        (φ := downΓh Γ G') (hφ := downΓh_cont Γ G') (φs := downIs Γ I G') (hφs := downIs_cont Γ I G')
        (q := qB π σH hHΓ hcov hσ a)
        (hq := fun x m => qB_left π σH hHΓ hcov hσ a (x : G') (Subgroup.mem_subgroupOf.1 x.2) m)
        (hqs := fun _ x m => qB_left π σH hHΓ hcov hσ a (x : G')
          (Subgroup.mem_subgroupOf.1 (Subgroup.mem_inf.1 x.2).1) m)
        (hρ := isOpen_regRep_ker π hπ) (hσ := hσB) (hφsc := fun _ _ => rfl)) p

/-- `JB` on `H²K`: `G'`-cone → total cone. -/
def h2J : H2K (σB σH) (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') hσB →ₗ[Λ]
    H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ) :=
  h2Map (σB σH) (regRep Λ π) (Γ.subgroupOf G') Γ (fun s => (I s).subgroupOf G') I hσB (isOpen_regRep_ker π hπ)
    (JB π Γ I σH hΓ hHΓ hσ a 1) (JB π Γ I σH hΓ hHΓ hσ a 2) fun p => LinearMap.congr_fun
      (cx1_pull (ρ := σB σH) (σ := regRep Λ π) (I := fun s => (I s).subgroupOf G') (I' := I)
        (φ := liftΓh hΓ) (hφ := liftΓh_cont hΓ) (φs := liftIs I hΓ) (hφs := liftIs_cont I hΓ)
        (q := jB π σH hΓ a)
        (hq := fun x n => jB_left π σH hHΓ hσ hΓ a (liftΓh hΓ x : G') x.2 n)
        (hqs := fun s x n => jB_left π σH hHΓ hσ hΓ a (liftIs I hΓ s x : G') (Subgroup.mem_inf.1 x.2).1 n)
        (hρ := hσB) (hσ := isOpen_regRep_ker π hπ) (hφsc := fun _ _ => rfl)) p

theorem h2Q_h2J : h2Q π Γ I σH hπ hσB hHΓ hcov hσ a ∘ₗ h2J π Γ I σH hπ hσB hΓ hHΓ hσ a = LinearMap.id :=
  h2Map_comp_eq_id fun x => LinearMap.congr_fun (QB_JB π Γ I σH hΓ hHΓ hcov hσ a 2) x

theorem h2PB_eq_h2J_h2Q :
    h2PB Λ π Γ I hπ (blk (Γ.map π) a) = h2J π Γ I σH hπ hσB hΓ hHΓ hσ a ∘ₗ h2Q π Γ I σH hπ hσB hHΓ hcov hσ a :=
  h2Map_comp_eq fun x => LinearMap.congr_fun (PB_eq_JB_QB π Γ I σH hΓ hHΓ hcov hσ a 2) x

variable [Γ.Normal]

theorem h2Q_op (ψ' : G') (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I (ψ' : G) t h)
    (hI' : BdryCompat (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') ψ' t (fun s => liftΓh hΓ (h s)))
    {γ : Gf} {c0 g : G} (hc0 : c0 ∈ Γ) (hg : g ∈ H) (hψ : (ψ' : G) = c0 * g) (hπg : π g = a * γ⁻¹ * a⁻¹) :
    h2Q π Γ I σH hπ hσB hHΓ hcov hσ a ∘ₗ h2Op Λ π Γ I hπ γ (ψ' : G) t h hI =
      frobH2K (σB σH) (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') ψ' t (fun s => liftΓh hΓ (h s)) hσB hI' ∘ₗ
        h2Q π Γ I σH hπ hσB hHΓ hcov hσ a := by
  rw [frobH2K_eq_h2Map]
  exact h2Map_comm fun x => LinearMap.congr_fun (QB_op π Γ I σH hΓ hHΓ hcov hσ a ψ' t h hI hI' hc0 hg hψ hπg 2) x

include hHΓ hcov hσ in
/-- **Trace of a fixed block on `H²`**: `Tr(h2PB ω ∘ h2Op | H²K(PC)) = Tr(Frob_{ψ'} | H²K(KN))` for `ω = π(Γ) a`,
`ψ' = c0 g`, `c0 ∈ Γ`, `g ∈ H`, `π(g) = a γ⁻¹ a⁻¹`. -/
theorem trace_h2_block [Module.Free Λ (H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ))]
    [Module.Finite Λ (H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ))]
    [Module.Free Λ (H2K (σB σH) (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') hσB)]
    [Module.Finite Λ (H2K (σB σH) (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') hσB)]
    (ψ' : G') (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I (ψ' : G) t h)
    (hI' : BdryCompat (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') ψ' t (fun s => liftΓh hΓ (h s)))
    {γ : Gf} {c0 g : G} (hc0 : c0 ∈ Γ) (hg : g ∈ H) (hψ : (ψ' : G) = c0 * g) (hπg : π g = a * γ⁻¹ * a⁻¹) :
    LinearMap.trace Λ _ (h2PB Λ π Γ I hπ (blk (Γ.map π) a) * h2Op Λ π Γ I hπ γ (ψ' : G) t h hI) =
      LinearMap.trace Λ _
        (frobH2K (σB σH) (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') ψ' t (fun s => liftΓh hΓ (h s)) hσB hI') :=
  trace_block_transfer _ (h2Q π Γ I σH hπ hσB hHΓ hcov hσ a) (h2J π Γ I σH hπ hσB hΓ hHΓ hσ a)
    (h2PB_eq_h2J_h2Q π Γ I σH hπ hσB hΓ hHΓ hcov hσ a) (h2Q_h2J π Γ I σH hπ hσB hΓ hHΓ hcov hσ a) _ _
    (h2Q_op π Γ I σH hπ hσB hΓ hHΓ hcov hσ a ψ' t h hI hI' hc0 hg hψ hπg)

end Block

end

end Lefschetz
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

section Op

variable (γ : Gf) (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

variable (Λ π Γ I) in
/-- `ρPC γ⁻¹` on `H²K` of the total cone. -/
def h2R : Module.End Λ (H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ)) :=
  h2Map (regRep Λ π) (regRep Λ π) Γ Γ I I (isOpen_regRep_ker π hπ) (isOpen_regRep_ker π hπ)
    (ρPC Λ π Γ I 1 γ⁻¹) (ρPC Λ π Γ I 2 γ⁻¹) fun p => LinearMap.congr_fun (d1_equiv π Γ I hπ γ⁻¹) p

theorem h2Op_eq :
    h2Op Λ π Γ I hπ γ ψ t h hI = h2R Λ π Γ I hπ γ ∘ₗ frobH2K (regRep Λ π) Γ I ψ t h (isOpen_regRep_ker π hπ) hI :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

theorem frobH2K_pow (m : ℕ) :
    frobH2K (regRep Λ π) Γ I ψ t h (isOpen_regRep_ker π hπ) hI ^ m =
      frobH2K (regRep Λ π) Γ I (ψ ^ m) t^[m] (hpow Γ ψ t h m) (isOpen_regRep_ker π hπ) (bdryCompat_pow Γ I hI m) := by
  unfold frobH2K
  rw [← Submodule.mapQ_pow]
  exact Submodule.linearMap_qext _ (LinearMap.ext fun e =>
    congrArg (Submodule.Quotient.mk (p := LinearMap.range (cx1 (regRep Λ π) Γ I (isOpen_regRep_ker π hπ))))
      (LinearMap.congr_fun (frob2_pow (Λ := Λ) (π := π) ψ t h hI m) e))

end Op

end Tot

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_AGTrace =====
section

/-!
# S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`

* `qΓ ω : A_Γ → Λ`, `[F] ↦ Σ_{x ∈ ω} F_x` and `jΓ a : Λ → A_Γ`, `r ↦ r [a]`: `qΓ ω ∘ jΓ a = id` and
  `eBΓ ω = jΓ a ∘ qΓ ω` for `a ∈ ω` (`[x] = [a]` in `A_Γ` for `x, a` in one block: `mk_single_eq`).
* `aΓEquiv : A_Γ ≃ (Blk (π Γ) → Λ)`, so `A_Γ` is free and finite; `H²K` of the total cone is free and finite
  (`cokE`), and so is the retract `H²K` of the `G'`-cone (`h2Q ∘ h2J = id`, free over a local ring).
* `trace_aΓ_blk`: for `π(ψ^m) a γ a⁻¹ ∈ π(Γ)`, `Tr(eBΓ [a] ∘ rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m | A_Γ) = c^m`;
  with `trace_h2_tot`: `trace_h2_tot_blk`, `Tr(h2PB [a] ∘ h2Op γ ψ^m | H²K) = c^m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section TotC

end TotC

section Blocks

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] [Fintype (Γ.map π)]

instance aΓ_free : Module.Free Λ (AΓ (Λ := Λ) π Γ) := Module.Free.of_equiv (aΓEquiv Λ π Γ).symm

instance aΓ_finite : Module.Finite Λ (AΓ (Λ := Λ) π Γ) := Module.Finite.equiv (aΓEquiv Λ π Γ).symm

end Blocks

section Trace

end Trace

section TotH2

end TotH2

section KN

end KN

end

end Lefschetz
end RamanujanPetersson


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

theorem frobSpec_true (ψ : Pi1 A K) : FrobSpec D ψ (trueTau D ψ) (trueH D ψ) := trueTau_spec D ψ

end Spec

section Match

end Match

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtOrth_AsGeo =====
section

/-!
# S4-EtOrth, part 12 (COUNT, C5 core): `L_ψ(f)` is geometrically full over `k[X]`

For any field `k ⊇ 𝔽_q` of characteristic `p` and `f ∈ k[X]` of degree `N ≥ 1` with `p ∤ N`, the Artin-Schreier
value `asVal f : π₁(k[X]) → 𝔽_q` is **surjective** (`asVal_surjective`). Proof (trace trick): if the range `H` is
proper, some `a ≠ 0` has `Tr(a·H) = 0` (`exists_trace_vanish`); then `w = Σ_{i<n} (a y)^{p^i}` is fixed by `π₁`, so
`w ∈ FK`, integral over `k[X]`, hence `w ∈ k[X]` with `w^p - w = -a f`, impossible for degree reasons
(`not_as_poly`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtOrth

open ArtinSchreier

section Dual

end Dual

section Deg

end Deg

section Geo

variable (Fq : Type) [Field Fq] [Fintype Fq] (p : ℕ) [Fact p.Prime] [CharP Fq p]
  (k : Type) [Field k] [Algebra Fq k]
  (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK] [Algebra Fq FK] [IsScalarTower Fq k[X] FK]

/-- The range of `asVal f` as an additive subgroup of `𝔽_q`. -/
def asRange (f : k[X]) : AddSubgroup Fq where
  carrier := Set.range (asVal Fq k[X] FK f)
  add_mem' := by
    rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
    exact ⟨σ * τ, asVal_mul Fq k[X] FK f σ τ⟩
  zero_mem' := ⟨1, asVal_one Fq k[X] FK f⟩
  neg_mem' := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨σ⁻¹, asVal_inv Fq k[X] FK f σ⟩

theorem wT_fixed [Algebra (ZMod p) Fq] (a : Fq) (f : k[X])
    (htr : ∀ σ : Pi1 k[X] FK, Algebra.trace (ZMod p) Fq (a * asVal Fq k[X] FK f σ) = 0) (σ : Pi1 k[X] FK) :
    σ (wT Fq p k FK (Module.finrank (ZMod p) Fq) a f) = wT Fq p k FK (Module.finrank (ZMod p) Fq) a f := by
  haveI := charP_U Fq p k FK
  have hσz : σ (cU Fq k[X] FK a * asRootU Fq k[X] FK f) =
      cU Fq k[X] FK a * asRootU Fq k[X] FK f + cUHom Fq k FK (a * asVal Fq k[X] FK f σ) := by
    rw [map_mul, map_cU, smul_asRootU, mul_add, map_mul, ← cU_eq, ← cU_eq]
  have htr' : ∑ i ∈ Finset.range (Module.finrank (ZMod p) Fq), (a * asVal Fq k[X] FK f σ) ^ (p ^ i) = 0 := by
    have h := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) Fq (a * asVal Fq k[X] FK f σ)
    rw [htr σ, map_zero, Nat.card_zmod] at h
    exact h.symm
  calc σ (wT Fq p k FK (Module.finrank (ZMod p) Fq) a f)
      = ∑ i ∈ Finset.range (Module.finrank (ZMod p) Fq),
          (σ (cU Fq k[X] FK a * asRootU Fq k[X] FK f)) ^ (p ^ i) := by
        rw [wT, map_sum σ]
        exact Finset.sum_congr rfl fun i _ => map_pow σ _ _
    _ = ∑ i ∈ Finset.range (Module.finrank (ZMod p) Fq),
          ((cU Fq k[X] FK a * asRootU Fq k[X] FK f) ^ (p ^ i) +
            cUHom Fq k FK ((a * asVal Fq k[X] FK f σ) ^ (p ^ i))) := by
        rw [hσz]
        exact Finset.sum_congr rfl fun i _ => by rw [add_pow_char_pow, map_pow]
    _ = wT Fq p k FK (Module.finrank (ZMod p) Fq) a f := by
        rw [Finset.sum_add_distrib, ← map_sum, htr', map_zero, add_zero]

theorem wT_as [Algebra (ZMod p) Fq] (a : Fq) (f : k[X]) :
    wT Fq p k FK (Module.finrank (ZMod p) Fq) a f ^ p - wT Fq p k FK (Module.finrank (ZMod p) Fq) a f =
      -(algebraMap k[X] (maxUnram k[X] FK) (algebraMap Fq k[X] a * f)) := by
  haveI := charP_U Fq p k FK
  set z := cU Fq k[X] FK a * asRootU Fq k[X] FK f
  have h1 : wT Fq p k FK (Module.finrank (ZMod p) Fq) a f ^ p =
      ∑ i ∈ Finset.range (Module.finrank (ZMod p) Fq), z ^ (p ^ (i + 1)) := by
    rw [wT, sum_pow_char]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul, pow_succ]
  have hq : p ^ Module.finrank (ZMod p) Fq = Fintype.card Fq := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := Fq), ZMod.card]
  have hz : z ^ Fintype.card Fq = z - cU Fq k[X] FK a * algebraMap k[X] (maxUnram k[X] FK) f := by
    rw [mul_pow, cU_eq, ← map_pow, FiniteField.pow_card, ← cU_eq]
    have hy : asRootU Fq k[X] FK f ^ Fintype.card Fq =
        asRootU Fq k[X] FK f - algebraMap k[X] (maxUnram k[X] FK) f := by
      apply Subtype.ext
      push_cast
      rw [coe_asRootU, root_pow_card Fq k[X] FK (asRoot_mem Fq k[X] FK f)]
      rfl
    rw [hy, mul_sub]
  rw [h1, wT, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => z ^ (p ^ i)), hq, hz, pow_zero, pow_one,
    sub_sub_cancel_left, map_mul]
  congr 2
  rw [cU, IsScalarTower.algebraMap_apply Fq k[X] FK, ← IsScalarTower.algebraMap_apply k[X] FK]

/-- **Geometric fullness**: `asVal f` is surjective when `deg f ≥ 1` and `p ∤ deg f`. -/
theorem asVal_surjective (f : k[X]) (hN : 1 ≤ f.natDegree) (hpN : ¬ p ∣ f.natDegree) :
    Function.Surjective (asVal Fq k[X] FK f) := by
  intro c
  by_contra hc
  letI : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  have hcH : c ∉ asRange Fq k FK f := hc
  obtain ⟨a, ha, htr⟩ := exists_trace_vanish p (asRange Fq k FK f) hcH
  have hfix := wT_fixed Fq p k FK a f (fun σ => htr _ ⟨σ, rfl⟩)
  have hbot : wT Fq p k FK (Module.finrank (ZMod p) Fq) a f ∈ (⊥ : IntermediateField FK (maxUnram k[X] FK)) :=
    (InfiniteGalois.mem_bot_iff_fixed _).2 hfix
  obtain ⟨w0, hw0⟩ := IntermediateField.mem_bot.1 hbot
  have hint : IsIntegral k[X] w0 := by
    have h := wT_isIntegral Fq p k FK (Module.finrank (ZMod p) Fq) a f
    rw [← hw0] at h
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom k[X] FK (maxUnram k[X] FK))
      (algebraMap FK (maxUnram k[X] FK)).injective).1 h
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hinj : Function.Injective (algebraMap k[X] (maxUnram k[X] FK)) := by
    rw [IsScalarTower.algebraMap_eq k[X] FK (maxUnram k[X] FK)]
    exact (algebraMap FK (maxUnram k[X] FK)).injective.comp (IsFractionRing.injective k[X] FK)
  have hwP : wT Fq p k FK (Module.finrank (ZMod p) Fq) a f = algebraMap k[X] (maxUnram k[X] FK) P := by
    rw [← hw0, ← hP, ← IsScalarTower.algebraMap_apply]
  have h := wT_as Fq p k FK a f
  rw [hwP, ← map_pow, ← map_sub, ← map_neg] at h
  have h2 := hinj h
  rw [Polynomial.algebraMap_apply, ← neg_mul] at h2
  have hb : algebraMap Fq k a ≠ 0 := fun h0 => ha ((algebraMap Fq k).injective (h0.trans (map_zero _).symm))
  exact not_as_poly (Nat.Prime.two_le Fact.out) hb (by rw [h2, neg_mul]) hN hpN

end Geo

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtPi1Geo_Ker =====
section

/-!
# S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`

* `chi_eq_zero_iff`: the ring map `chi t : R → Ω_t` of the geometric point at `t` has kernel `t`.
* `algebraMap_mem_chartPrime`: `a ∈ p1Pt s ⟹ a ∈ P_s` (`Inert.chartPrime`, the prime of the pro-chart).
* `algebraMap_notMem_chartPrime_inf`: at `s = ∞`, a polynomial with `P(0) ≠ 0` is not in `P_∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.Inert RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.InGal Polynomial

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

section Rho

end Rho

section Chart

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)

/-- At `∞`, `P(0) ≠ 0` keeps `P` out of the chart prime. -/
theorem algebraMap_notMem_chartPrime_inf
    (hΦ : ∀ a : Polynomial k, phiP1 j (P1.infPt k) (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
      algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a) (P : Polynomial k) (hP : P.coeff 0 ≠ 0) :
    algebraMap (Polynomial k) (CurveCoh.proChart A K (Polynomial k)) P ∉ chartPrime K j (P1.infPt k) hΦ := by
  intro h
  have hX := algebraMap_mem_chartPrime K j (P1.infPt k) hΦ X (X_mem_p1Pt_infPt k)
  obtain ⟨Q, hQ⟩ : X ∣ P - C (P.coeff 0) := X_dvd_sub_C
  have hC : algebraMap (Polynomial k) (CurveCoh.proChart A K (Polynomial k)) (C (P.coeff 0)) ∈
      chartPrime K j (P1.infPt k) hΦ := by
    have e : C (P.coeff 0) = P - X * Q := by rw [← hQ]; ring
    rw [e, map_sub, map_mul]
    exact Ideal.sub_mem _ h (Ideal.mul_mem_right _ _ hX)
  have hu : IsUnit (algebraMap (Polynomial k) (CurveCoh.proChart A K (Polynomial k)) (C (P.coeff 0))) :=
    (Polynomial.isUnit_C.2 (Ne.isUnit hP)).map _
  exact (chartPrime_isPrime K j (P1.infPt k) hΦ).ne_top (Ideal.eq_top_of_isUnit_mem _ hC hu)

end Chart

end RamanujanPetersson.EtPi1Geo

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

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)] [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))] [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))] [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))] (hΦ : ∀ a : Polynomial k, phiP1 j (P1.infPt k) (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) = algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a) (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra Fq k] (ι : maxUnram A K ≃+* MF Fq)

include hΦ in
theorem hS_inf : ∀ s ∈ SmInf K, s ∉ chartPrime K j (P1.infPt k) hΦ := by
  rintro _ ⟨P, hP, rfl⟩
  exact algebraMap_notMem_chartPrime_inf K j hΦ P hP

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtOrth_Surj =====
section

/-!
# S4-EtOrth, part 20 (COUNT, freeness): right exactness of `H¹_c` and the order formula

* `card_eq_mul_of_exact`: `|B| = |A|·|C|` for a short exact sequence `0 → A → B → C → 0` of additive groups;
* `exists_pull_Z1`: cocycles with values in the image of an injective `f` come from the source;
* **`mapH1c_surjective_of_cx1`**: `H¹_c(X) → H¹_c(Q)` is surjective for `0 → M → X → Q → 0` when `H2All` holds for
  `Γ` and `d¹` of the cone of `M` is surjective (`H2K(M) = 0`; snake lemma on the cone);
* `card_h1c_eq_mul`: `|H¹_c(X)| = |H¹_c(M)|·|H¹_c(Q)|` given that surjectivity (`cx1_surjective_of_h2K` feeds it);
* `h1cCongrEquiv`: `H¹_c` does not depend on the coefficient ring (as a set).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.EtOrth

open CurveCoh PerfectCx CupDuality

noncomputable section

section Ring

end Ring

section Pull

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] {X : Type} [AddCommGroup X] [Module k X]
  {ρ : Representation k G M} {ρX : Representation k G X}

variable [IsTopologicalGroup G] {Q : Type} [AddCommGroup Q] [Module k Q] {ρQ : Representation k G Q}
  {Γ : Subgroup G} {S : Type} {I : S → Subgroup G}

/-- **Right exactness of `H¹_c`**: for `0 → M → X → Q → 0`, `H¹_c(X) → H¹_c(Q)` is surjective when `Γ` has
cohomological dimension one (`H2All`) and the cone differential `d¹` of `M` is surjective (`H2K(M) = 0`). -/
theorem mapH1c_surjective_of_cx1 {l n : ℕ} (hall : H2All k G Γ l n) [Finite X]
    (hXn : ∀ x : X, (l ^ n) • x = 0) (hM : IsOpen (ρ.ker : Set G)) (hX : IsOpen (ρX.ker : Set G))
    {f : M →ₗ[k] X} (hf : IsEquivariant ρ ρX f) (hinj : Function.Injective f)
    {q : X →ₗ[k] Q} (hq : IsEquivariant ρX ρQ q) (hsurj : Function.Surjective q) (hex : Function.Exact f q)
    (hA : Function.Surjective (cx1 ρ Γ I hM)) : Function.Surjective (mapH1c Γ I hq) := by
  intro y
  obtain ⟨P, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨hP1, hP2⟩ := (mem_Z1c ρQ Γ I _).1 P.2
  obtain ⟨c, hc⟩ := z1Map_surjective_of_all ρX ρQ Γ hall hXn hX q hq hsurj ⟨_, hP1⟩
  have hc' : ∀ g, q ((c : Γ → X) g) = (P : (Γ → Q) × (S → Q)).1 g := fun g => by
    rw [← z1Map_apply ρX ρQ Γ q hq c g, hc]
  choose b hb using fun s => hsurj ((P : (Γ → Q) × (S → Q)).2 s)
  have hrange : ∀ s, ∀ g, ((cx1 ρX Γ I hX (c, b) s : Z1 ρX (Γ ⊓ I s)) : ↥(Γ ⊓ I s) → X) g ∈ Set.range f := by
    intro s g
    refine (hex _).1 ?_
    show q ((c : Γ → X) ⟨g.1, (Subgroup.mem_inf.1 g.2).1⟩ - (ρX g (b s) - b s)) = 0
    rw [map_sub, map_sub, hq, hc', hb,
      hP2 s ⟨g.1, (Subgroup.mem_inf.1 g.2).1⟩ (Subgroup.mem_inf.1 g.2).2]
    exact sub_self _
  choose e' he' using fun s => exists_pull_Z1 (Γ ⊓ I s) hf hinj (cx1 ρX Γ I hX (c, b) s) (hrange s)
  obtain ⟨a, ha⟩ := hA e'
  have hmem : ((fun g => (c : Γ → X) g - f ((a.1 : Γ → M) g)), fun s => b s - f (a.2 s)) ∈ Z1c ρX Γ I := by
    refine (mem_Z1c ρX Γ I _).2 ⟨(Z1 ρX Γ).sub_mem c.2 (push_mem_Z1 Γ hf a.1.2), fun s g hg => ?_⟩
    have h1 : f ((a.1 : Γ → M) g - (ρ g (a.2 s) - a.2 s)) = (c : Γ → X) g - (ρX g (b s) - b s) := by
      have h2 := he' s ⟨g.1, Subgroup.mem_inf.2 ⟨g.2, hg⟩⟩
      rw [← ha] at h2
      exact h2
    rw [map_sub, map_sub, hf] at h1
    have key : (c : Γ → X) g = f ((a.1 : Γ → M) g) - (ρX g (f (a.2 s)) - f (a.2 s)) + (ρX g (b s) - b s) := by
      rw [h1]
      abel
    show (c : Γ → X) g - f ((a.1 : Γ → M) g) = ρX g (b s - f (a.2 s)) - (b s - f (a.2 s))
    rw [key, map_sub]
    abel
  refine ⟨H1c.mk ρX Γ I ⟨_, hmem⟩, ?_⟩
  rw [mapH1c_mk]
  change H1c.mk ρQ Γ I _ = H1c.mk ρQ Γ I P
  congr 1
  refine Subtype.ext (Prod.ext (funext fun g => ?_) (funext fun s => ?_))
  · show q ((c : Γ → X) g - f ((a.1 : Γ → M) g)) = (P : (Γ → Q) × (S → Q)).1 g
    rw [map_sub, hex.apply_apply_eq_zero, sub_zero, hc']
  · show q (b s - f (a.2 s)) = (P : (Γ → Q) × (S → Q)).2 s
    rw [map_sub, hex.apply_apply_eq_zero, sub_zero, hb]

/-- `d¹` of the cone is surjective when `H2K = coker d¹` vanishes. -/
theorem cx1_surjective_of_h2K (hM : IsOpen (ρ.ker : Set G)) (h : Subsingleton (H2K ρ Γ I hM)) :
    Function.Surjective (cx1 ρ Γ I hM) :=
  LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 h)

end Pull

end

end RamanujanPetersson.EtOrth


end

-- ===== S4.Def_RP_EtOrth_FibT =====
section

/-!
# S4-EtOrth, part 5: dimension bound and projection formula for `A^1_S ⟶ S`

* **`isZero_rshriek_A1_add_three`**: `R^(n+3) pr_! F = 0` for every `F` (fibres are `A^1_K`);
* **`isZero_rshriek_A1_tens`**: if `R^q pr_! L = 0` and `M` has free stalks of positive finite rank at the closed
  points of `S`, then `R^q pr_! (L ⊗ pr^* M) = 0` (S4-EtPBC-C2 `proj_stalk_free`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C2

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

include p l hl m hΛ in
/-- **Relative dimension one**: `R^(n+3) pr_! F = 0` for `pr : A^1_S ⟶ S`. -/
theorem isZero_rshriek_A1_add_three (F : EtSh Λ (pullback (A1.toSpecK K) gS)) (n : ℕ) :
    IsZero (((A1.cptOver K gS).Rshriek Λ (n + 3)).obj F) := by
  have hΛ' : ((l ^ m : ℕ) : Λ) = 0 := by simpa using hΛ 1
  refine isZero_rshriek_A1_of_fib K Λ p l hl m hΛ gS F (n + 3) fun s _ => ⟨fun a b => ?_⟩
  rw [CurveHn.A1.hc_add_three_eq_zero_all K l hl m hΛ' Set.univ _ n a,
    CurveHn.A1.hc_add_three_eq_zero_all K l hl m hΛ' Set.univ _ n b]

include p l hl m hΛ in
/-- **Projection formula, vanishing form**: `R^q pr_! L = 0` and free closed stalks of `M` give
`R^q pr_! (L ⊗ pr^* M) = 0`. -/
theorem isZero_rshriek_A1_tens (L : EtSh Λ (pullback (A1.toSpecK K) gS)) (M : EtSh Λ S) (q : ℕ)
    (hM : ∀ x : S, IsClosed ({x} : Set S) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj M)))
    (hL : IsZero (((A1.cptOver K gS).Rshriek Λ q).obj L)) :
    IsZero (((A1.cptOver K gS).Rshriek Λ q).obj
      (L ⊗ (pull (pullback.snd (A1.toSpecK K) gS) Λ).obj M)) := by
  refine isZero_of_closed gS _ fun x hx => ?_
  show IsZero (stalk Λ _ x)
  have := isIso_geomPtAt gS x hx
  obtain ⟨r, ⟨b⟩⟩ := hM x hx
  obtain ⟨e⟩ := proj_stalk_free Λ (geomPtAt x) (A1.cptOver K gS)
    (good_cptOver K Λ p l hl m hΛ gS (geomPtAt x)) L M r b q
  have hz : IsZero (((geomPtAt x).stalkF Λ).obj (((A1.cptOver K gS).Rshriek Λ q).obj L)) :=
    Functor.map_isZero _ hL
  have := ModuleCat.subsingleton_of_isZero hz
  exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_FovRel =====
section

/-!
# S4-EtOrth, part 8: FOV-REL in degrees `≤ 1`

`S` noetherian, locally of finite type over `K` (algebraically closed, `F_q ⊆ K`), `g h ∈ Γ(S, ⊤)`, `M` on `S` with
free closed stalks of positive finite rank, `K_S := L_psi(g + t·h) ⊗ pr^* M` on `A^1_S` (`fovSh`). Given
`LpsiLin` (COUNT, `N = 1`):
* **`fovRel_isZero`**: `R^q pr_! K_S = 0` for every `q ≠ 2` (`q ≤ 1`: fibrewise, `L_psi(a + T·b)` with `b ≠ 0` by
  `LpsiLin`, `b = 0` by `lpsiConst_hc`, then the projection formula; `q ≥ 3`: relative dimension one);
* **`fovRel_hc`**: hence `H^n_c(A^1 × S, K_S) = 0` for `n < 2` (one-row Leray, S4-EtLeray `hc_eq_zero_of_lt`), for any
  compactification `d` of `S` with noetherian `Z_d` of finite type over `K` (`good_prZ_A1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtLeray Polynomial

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

include p hl hΛ in
/-- `R^q pr_! L_psi(g + t·h) = 0` for `q ≤ 1`. -/
theorem isZero_rshriek_lpsiLin (hL : LpsiLin K Λ ψ) (g h : Γ(S, ⊤)) (q : ℕ) (hq : q ≤ 1) :
    IsZero (((A1.cptOver K gS).Rshriek Λ q).obj (Lpsi Fq Λ ψ _ (ιP Fq K gS) (linP K gS g h))) := by
  refine isZero_rshriek_A1_of_fib K Λ p l hl m hΛ gS _ q fun s _ => ?_
  obtain ⟨a, ha⟩ := exists_fibSec_liftP K gS s g
  obtain ⟨b, hb⟩ := exists_fibSec_liftP K gS s h
  have hs : Subsingleton ((A1.cpt K).Hc Λ Set.univ
      (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a + X * C b))) q) := by
    by_cases hb0 : b = 0
    · subst hb0
      exact lpsiConst_hc Fq K Λ ψ l hl m hΛ a q (by omega)
    · exact hL a b hb0 q hq
  exact (hcIso Λ (A1.cpt K) (fibLpsiIso Fq K gS s Λ ψ g h a b ha hb) q).injective.subsingleton

include p hl hΛ in
/-- **FOV-REL**: `R^q pr_! (L_psi(g + t·h) ⊗ pr^* M) = 0` for every `q ≠ 2`. -/
theorem fovRel_isZero (hL : LpsiLin K Λ ψ) (g h : Γ(S, ⊤)) (M : EtSh Λ S)
    (hM : ∀ x : S, IsClosed ({x} : Set S) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj M)))
    (q : ℕ) (hq : q ≠ 2) :
    IsZero (((A1.cptOver K gS).Rshriek Λ q).obj (fovSh Fq K Λ ψ gS g h M)) := by
  by_cases hq1 : q ≤ 1
  · exact isZero_rshriek_A1_tens K Λ p l hl m hΛ gS _ M q hM
      (isZero_rshriek_lpsiLin Fq K Λ ψ p l hl m hΛ gS hL g h q hq1)
  · obtain ⟨n, rfl⟩ : ∃ n, q = n + 3 := ⟨q - 3, by omega⟩
    exact isZero_rshriek_A1_add_three K Λ p l hl m hΛ gS _ n

include p hl hΛ in
/-- **FOV-REL, cohomology**: `H^n_c(A^1 × S, L_psi(g + t·h) ⊗ pr^* M) = 0` for `n < 2`, for any compactification
`d` of `S` with noetherian `Z_d` of finite type over `K`. -/
theorem fovRel_hc (hL : LpsiLin K Λ ψ) (g h : Γ(S, ⊤)) (M : EtSh Λ S)
    (hM : ∀ x : S, IsClosed ({x} : Set S) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj M)))
    (d : Cpt gS) [IsNoetherian d.Z] [LocallyOfFiniteType (d.i ≫ d.fbar)] (n : ℕ) (hn : n < 2) :
    Subsingleton (((A1.cpt K).prod d).Hc Λ Set.univ (fovSh Fq K Λ ψ gS g h M) n) :=
  ⟨fun x y => (hc_eq_zero_of_lt (A1.cpt K) d (d.i ≫ d.fbar)
    (fun z hz _ => good_prZ_A1 K Λ p l hl m hΛ d z hz) _ 2
    (fun q hq => fovRel_isZero Fq K Λ ψ p l hl m hΛ gS hL g h M hM q hq) n hn x).trans
    (hc_eq_zero_of_lt (A1.cpt K) d (d.i ≫ d.fbar)
      (fun z hz _ => good_prZ_A1 K Λ p l hl m hΛ d z hz) _ 2
      (fun q hq => fovRel_isZero Fq K Λ ψ p l hl m hΛ gS hL g h M hM q hq) n hn y).symm⟩

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtPi1Geo_LpsiTr =====
section

/-!
# S4-EtPi1Geo, G11 (LpsiTr): LPSI-CMP (ii), Artin-Schreier over `k' ⊇ 𝔽_q` is the trace

`A` a `k'`-algebra (`𝔽_q ⊆ k'` finite, compatible towers), `y` a root of `X^{q'} - X + f` (Katz's sign
`y - y^{q'} = f`): `z := Σ_{i < [k':𝔽_q]} y^{q^i}` is a root of `X^q - X + f` (`zU_mem_rootSet`) and
`σ z - z = Tr_{k'/𝔽_q}(σ y - y)`, so **`asVal_trace`**: `asVal_{𝔽_q} f σ = Tr (asVal_{k'} f σ)` and
**`lpsi_trace`**: `lpsi ψ f = lpsi (ψ ∘ Tr) f`; `traceChar_ne_one`: `ψ ∘ Tr ≠ 1` for `ψ ≠ 1`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial ArtinSchreier

noncomputable section

section LpsiTr

variable (Fq k' : Type) [Field Fq] [Fintype Fq] [Field k'] [Fintype k'] [Algebra Fq k']

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] [Algebra k' A] [Algebra k' K] [IsScalarTower k' A K]
  [Algebra Fq A] [Algebra Fq K] [IsScalarTower Fq A K] [IsScalarTower Fq k' K]

/-- **LPSI-CMP (ii)**: the Artin-Schreier value over `𝔽_q` is the trace of the one over `k'`. -/
theorem asVal_trace (f : A) (σ : Pi1 A K) :
    asVal Fq A K f σ = Algebra.trace Fq k' (asVal k' A K f σ) := by
  apply (algebraMap Fq (AlgebraicClosure K)).injective
  rw [asVal_eq_of_root Fq A K f σ (zU_mem_rootSet Fq k' A K f),
    IsScalarTower.algebraMap_apply Fq k' (AlgebraicClosure K), FiniteField.algebraMap_trace_eq_sum_pow,
    map_sum, Nat.card_eq_fintype_card]
  have h1 : ((σ (zU Fq k' A K f) : maxUnram A K) : AlgebraicClosure K) =
      ∑ i ∈ Finset.range (Module.finrank Fq k'),
        ((σ (asRootU k' A K f) : maxUnram A K) : AlgebraicClosure K) ^ Fintype.card Fq ^ i := by
    simp [zU]
  rw [h1, coe_zU, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, asVal_spec k' A K f σ, sub_pow_card_pow Fq]

/-- **`lpsi ψ f = lpsi (ψ ∘ Tr) f`** (over `𝔽_q` and over `k'`). -/
theorem lpsi_trace {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ) (f : A) :
    lpsi Fq A K ψ f = lpsi k' A K (traceChar Fq k' ψ) f :=
  MonoidHom.ext fun σ => LinearMap.ext fun x => by
    rw [lpsi_apply, lpsi_apply, traceChar_apply, asVal_trace Fq k' A K f σ]

end LpsiTr

end

end EtPi1Geo
end RamanujanPetersson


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

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- `H^n_c(A^1_T × A^1_s, lineSh) = 0` for `n < 2` (FOV-REL over `A^1_T`, then the swap). -/
theorem subsingleton_hc_line (hL : LpsiLin K Λ ψ) (P l' : Γ(A1 K, ⊤)) (M : EtSh Λ (A1 K))
    (hM : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj M)))
    (n : ℕ) (hn : n < 2) :
    Subsingleton (((A1.cpt K).prod (A1.cpt K)).Hc Λ Set.univ (lineSh Fq K Λ ψ P l' M) n) :=
  haveI : IsNoetherian (A1.cpt K).Z := (⟨⟩ : IsNoetherian (P1 K))
  haveI : LocallyOfFiniteType ((A1.cpt K).i ≫ (A1.cpt K).fbar) :=
    (inferInstance : LocallyOfFiniteType (𝟙 (P1 K) ≫ P1.toSpecK K))
  subsingleton_hc_swap (A1.cpt K) (A1.cpt K) Λ _ n
    (fovRel_hc Fq K Λ ψ p l hl m hΛ (A1.toSpecK K) hL P l' M hM (A1.cpt K) n hn)

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_Lisse2D_Wrap =====
section

/-!
# S4-Lisse2D, part 0: small-type wrappers for `Λ`-linear cohomology isomorphisms

Kernel cost (measured 12-01): every declaration that applies a generic combinator (`LinearEquiv.trans`,
`AddEquiv.toLinearEquiv`, `Basis.map`, ...) at `H^n` / `H^n_c` types with the synthesized `Ext` instances pays
about 7-10 s of kernel type checking (the instance terms carry the whole étale-sheaf abelian structure).
Named instances keep those terms out of later statements:
* scoped instances `hAddG`, `hMod`: `AddCommGroup (H Λ F n)`, `Module Λ (H Λ F n)` (definitionally the
  synthesized ones);
* `HisoW`, `pbcW`: `HisoL` and `pbcEquivL` restated with these instances;
* `hcMapU_smul`: `hcMapU (r • 𝟙)` is multiplication by `r`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.Lisse2D

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLin RamanujanPetersson.EtArithA

universe u

/-- `hcMapU (r • 𝟙)` is multiplication by `r`. -/
theorem hcMapU_smul {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (F : EtSh Λ X)
    (r : Λ) (n : ℕ) (x : c.Hc Λ Set.univ F n) : hcMapU Λ c (r • 𝟙 F) n x = r • x := by
  rw [hcMapU_apply, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id, Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]

end RamanujanPetersson.Lisse2D

end

end

-- ===== S4.Def_RP_Lisse2D_Fam =====
section

/-!
# S4-Lisse2D, part 2: the family sheaf `L_ψ(Fn) ⊗ pr_T^* M` on `A^1_T × S`, fibrewise

* `isLisse_famSh`; **`isZero_rshriek_zero_fam`**: `R^0 pr_! famSh = 0` (fibrewise S4-EtPD2-A `H^0_c` of a lisse
  sheaf on `A^1`); **`isZero_rshriek_fam_add_three`**: `R^(q+3) pr_! famSh = 0`;
* `fibSec_liftT`, **`fibSec_famFn`**: on the fibre at a `K`-rational `s`, `P₀ + z₁·Q₁ + z₂·Q₂ ↦ P₀ + a·Q₁ + b·Q₂`;
* **`fibFamIso`**: `fibSec^* (L_ψ(Fn) ⊗ pr_T^* Λ) ≅ L_ψ(f)` when `fibSec^* Fn = f`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.Lisse2D

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.EtMV

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

include p hl hΛ in
/-- **`R^(q+3) pr_! (L_ψ(Fn) ⊗ pr_T^* M) = 0`** (relative dimension one). -/
theorem isZero_rshriek_fam_add_three (Fn : Γ(pullback (A1.toSpecK K) gS, ⊤)) (M : EtSh Λ (A1 K)) (q : ℕ) :
    IsZero ((((A1.cpt K).baseChange gS).Rshriek Λ (q + 3)).obj (famSh Fq K Λ ψ gS Fn M)) :=
  isZero_rshriek_A1_add_three K Λ p l hl m hΛ gS _ q

section Fib

end Fib

end RamanujanPetersson.Lisse2D

end

end


