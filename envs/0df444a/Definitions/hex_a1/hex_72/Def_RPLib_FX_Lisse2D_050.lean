-- Prove2me | Definitions.hex_a1.hex_72.Def_RPLib_FX_Lisse2D_050
-- name    : RPLib_FX_Lisse2D_050
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:18:02.248956+00:00
-- url     : https://prove2.me/theorems/a172a25d-221d-5029-a737-b8738fb041fc
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 050
-- statement:
--   File 050 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CP4a_Trans`: S4-CP4a, part e2: `π₁^geo` is transitive on boundary primes with the same residues
--   * `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
--   * `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
--   * `S4.Def_RP_ThetaCube_Pull`: S4-ThetaCube, T7a: the ideal sheaf of a pulled-back effective divisor
--   * `S4.Def_RP_ThetaSquare_Pts`: Unit S4-ThetaSquare, file Pts: chart points of `J` and translates of `W_{g-1}`
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
--   * `S4.Def_RP_EtCompact_RelVa`: S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit
--   * `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
--   * `S4.Def_RP_Lefschetz_FrobSpec`: S4-Lefschetz, L4h part 3: Frobenius data at the boundary
--   * `S4.Def_RP_PerfectCx`: S4-PD umbrella: the perfect complex and the cone in the S3 chart
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_a0.hex_28.Def_RPLib_FX_Lisse2D_040
import Definitions.hex_17.hex_73.Def_RPLib_FX_Lisse2D_041
import Definitions.hex_3c.hex_c9.Def_RPLib_FX_Lisse2D_042
import Definitions.hex_46.hex_d5.Def_RPLib_FX_Lisse2D_044

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 050

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CP4a_Trans`: S4-CP4a, part e2: `π₁^geo` is transitive on boundary primes with the same residues
* `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
* `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
* `S4.Def_RP_ThetaCube_Pull`: S4-ThetaCube, T7a: the ideal sheaf of a pulled-back effective divisor
* `S4.Def_RP_ThetaSquare_Pts`: Unit S4-ThetaSquare, file Pts: chart points of `J` and translates of `W_{g-1}`
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
* `S4.Def_RP_EtCompact_RelVa`: S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit
* `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
* `S4.Def_RP_Lefschetz_FrobSpec`: S4-Lefschetz, L4h part 3: Frobenius data at the boundary
* `S4.Def_RP_PerfectCx`: S4-PD umbrella: the perfect complex and the cone in the S3 chart
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CP4a_Trans =====
section

/-!
# S4-CP4a, part e2: `π₁^geo` is transitive on boundary primes with the same residues

* `isInvariant_proChart`: `(proChart A K R0)^{π₁(U)} = R0` (`R0` integrally closed with fraction field `K`).
* `exists_smul_of_under_eq'`: `π₁(U)` is transitive on the primes of the pro-chart over a prime of `R0` (profinite).
* `exists_stab_of_algEquiv`: the stabilizer of `Q` surjects onto `Aut((B ⧸ Q)/(R0 ⧸ Q ∩ R0))`.
* `exists_pi1geo_smul`: two primes `Q, Q'` (finite residue rings of `q`-power order) on which every `r ∈ R0` has the
  same constant residue are conjugate under `π₁^geo`.
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

noncomputable section

section Trans

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]

theorem exists_stab_of_algEquiv [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K]
    (Q : Ideal (proChart A K R0)) [Q.IsPrime]
    (σ' : (proChart A K R0 ⧸ Q) ≃ₐ[R0 ⧸ Q.under R0] (proChart A K R0 ⧸ Q)) :
    ∃ δ : Pi1 A K, δ • Q = Q ∧ ∀ b, Ideal.Quotient.mk Q (δ • b) = σ' (Ideal.Quotient.mk Q b) := by
  letI : TopologicalSpace (proChart A K R0) := ⊥
  haveI : DiscreteTopology (proChart A K R0) := ⟨rfl⟩
  haveI : ContinuousSMul (Pi1 A K) (proChart A K R0) := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun x => ?_
    refine Subgroup.isOpen_mono (H₁ := fixElt A K (x : maxUnram A K)) (fun σ hσ => ?_) (fixElt_isOpen A K _)
    exact Subtype.ext hσ
  haveI := isInvariant_proChart (A := A) (K := K) (R0 := R0)
  obtain ⟨⟨δ, hδ⟩, hδσ⟩ :=
    Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Pi1 A K) (Q.under R0) Q σ'
  refine ⟨δ, hδ, fun b => ?_⟩
  rw [← hδσ]
  rfl

end Trans

end

end RamanujanPetersson.CP4a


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

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {q : ℕ}
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  {S : Type} (D : BdryData A K q R0 S)

theorem bdry_exists_true (ψ : Pi1 A K) (s : S) :
    ∃ t, ∃ g ∈ pi1geo A K q, ψ⁻¹ • D.P s = g • D.P t :=
  D.cover _ (D.B_smul ψ⁻¹ _ (D.mem s))

/-- The boundary permutation of `ψ`, with its defining property `trueTau_spec`. -/
def trueTau (ψ : Pi1 A K) : S → S := fun s => (bdry_exists_true D ψ s).choose

/-- The correcting elements of `trueTau`. -/
def trueH (ψ : Pi1 A K) : S → pi1geo A K q := fun s =>
  ⟨(bdry_exists_true D ψ s).choose_spec.choose, (bdry_exists_true D ψ s).choose_spec.choose_spec.1⟩

theorem trueTau_spec (ψ : Pi1 A K) (s : S) :
    ψ⁻¹ • D.P s = ((trueH D ψ s : pi1geo A K q) : Pi1 A K) • D.P (trueTau D ψ s) :=
  (bdry_exists_true D ψ s).choose_spec.choose_spec.2

theorem trueCompat (ψ : Pi1 A K) : BdryCompat (pi1geo A K q) D.inertia ψ (trueTau D ψ) (trueH D ψ) := by
  intro s x hx
  have hx' : (x : Pi1 A K) ∈ (D.P s).inertia (Pi1 A K) := hx
  have h1 := conj_mem_inertia_smul A K R0 ψ⁻¹ hx'
  rw [inv_inv] at h1
  exact inv_conj_mem_inertia A K R0 (trueTau_spec D ψ s) h1

end True

section Level

end Level

section Sres

end Sres

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacRRFam_G =====
section

/-!
# Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`

`ballK K P n = {f | v_P f ≤ exp n}` as a `K`-subspace, with codimension
`cd (ballK P n) (ballK P (n+1)) = deg P = dim_K S/P` (`cd_ballK`, the dimension version of
S3's `relIndex_ballG`). The data `ffDataK K F` of a function field `F / K(x)` over an arbitrary
field `K` satisfies the local axioms `AxiomsK0` (`ffDataK_axioms0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section LocalIndexK

variable (K : Type*) [Field K] {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra K S]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [Algebra K L] [IsScalarTower K S L]

variable {K}

/-- The local index `dim_K ball P (n+1) / ball P n = deg P`. -/
theorem cd_ballK [PlacesK.FDQ K S] (P : HeightOneSpectrum S) (n : ℤ) :
    cd (ballK K (L := L) P n) (ballK K P (n + 1)) = Places.deg K P := by
  obtain ⟨c, hc⟩ := exists_valuation_eq_exp (K := L) P (-(n + 1))
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hc; exact (exp_ne_zero hc.symm).elim
  let g : L →ₗ[K] L := LinearMap.mulLeft K c
  have e1 : ballK K (L := L) P n = (ballK K (L := L) P (-1)).comap g := by
    ext x
    simp only [Submodule.mem_comap, mem_ballK, g, LinearMap.mulLeft_apply, map_mul, hc,
      exp_mul_le_exp_iff]
    rw [show (-1 : ℤ) - -(n + 1) = n by ring]
  have e2 : (ballK K (L := L) P (n + 1)).map g = ballK K P 0 := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      show P.valuation L (c * x) ≤ exp 0
      rw [map_mul, hc, exp_mul_le_exp_iff, show (0 : ℤ) - -(n + 1) = n + 1 by ring]; exact hx
    · intro hy
      refine ⟨c⁻¹ * y, ?_, ?_⟩
      · show P.valuation L (c⁻¹ * y) ≤ exp (n + 1)
        rw [map_mul, map_inv₀, hc, ← exp_neg, exp_mul_le_exp_iff,
          show n + 1 - -(-(n + 1)) = (0 : ℤ) by ring]; exact hy
      · show c * (c⁻¹ * y) = y
        rw [mul_inv_cancel_left₀ hc0]
  rw [e1, cd_comap, e2, cd_ballK_neg_one]

end LocalIndexK

/-! ### The data of a function field over an arbitrary field -/

section FunctionFieldK

end FunctionFieldK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_ThetaCube_Pull =====
section

/-!
# S4-ThetaCube, T7a: the ideal sheaf of a pulled-back effective divisor

For `f : C ⟶ Y` between integral locally Noetherian schemes with factorial stalks, `C` quasi-compact and
`f` quasi-compact, and an effective Weil divisor `D` of finite support on `Y` whose support avoids
`f (η_C)`, the ideal sheaf of the pulled-back divisor is the pulled-back ideal sheaf:
`effI (cpull f D) = (effI D).comap f` (`effI_cpull`).
* `gff_res`: the function-field image of a section is unchanged by restriction.
* `exists_span_eq`: two sections with the same orders along the codimension-one points of an open set
  generate the same ideal on an affine neighbourhood of any point.
* `isLocEq_of_chart`, `fpull_gff`: a chart generator of `effI D` is a local equation of `D`, and its pull-back.
* `exists_span_cpull`: near every point of `f⁻¹ U`, `effI (cpull f D)` is generated by the pull-back of a
  chart generator of `effI D` on `U`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory Order Topology RamanujanPetersson.JacDivisors
  RamanujanPetersson.IntersectB RamanujanPetersson.ThetaSquare

universe u

section Span

end Span

section Pull

variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (f : C ⟶ Y)

variable [∀ x : C, UniqueFactorizationMonoid (C.presheaf.stalk x)] [CompactSpace C]

/-- Near every point of `f⁻¹ U`, `effI (cpull f D)` is generated by the pull-back of a chart
generator of `effI D` on `U`. -/
lemma exists_span_cpull {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hD0 : ∀ z, 0 ≤ D z)
    (hA : Avoid f D) {U : Y.Opens} [Nonempty U] {u : Γ(Y, U)} (hu : Y.germToFunctionField U u ≠ 0)
    (ho : ∀ w ∈ U, coheight w = 1 → Scheme.ord (Y.germToFunctionField U u) w = (D w).toNat)
    (x : C) (hx : f x ∈ U) :
    ∃ W : C.affineOpens, ∃ e : (W : C.Opens) ≤ f ⁻¹ᵁ U, x ∈ (W : C.Opens) ∧
      (effI (cpull f D)).ideal W = Ideal.span {f.appLE U W e u} := by
  have hloc := fun y (hy : y ∈ U) => isLocEq_of_chart hD hD0 hu ho hy
  have hE0 : ∀ z, 0 ≤ cpull f D z := fun z => cpull_nonneg f hD hA z fun w _ _ => hD0 w
  have hEW : cpull f D ∈ weilDivisors C := fun z hz => by
    by_contra h1
    exact hz (by rw [cpull_apply f hD hA, Scheme.ord_eq_zero_of_coheight_neq_one h1])
  obtain ⟨W₁, hxW₁, v, hv, hKv, hov⟩ :=
    effGen (fun z => inferInstance) hEW (support_finite_of_compact (cpull f D)) x
  obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hxW₀, hW₀le⟩ := C.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((W₁.1 ⊓ f ⁻¹ᵁ U : C.Opens) : Set C) from ⟨hxW₁, hx⟩) (W₁.1 ⊓ f ⁻¹ᵁ U).isOpen
  have h1 : W₀ ≤ W₁.1 := fun y hy => (hW₀le hy).1
  have h2 : W₀ ≤ f ⁻¹ᵁ U := fun y hy => (hW₀le hy).2
  have : Nonempty W₀ := ⟨⟨x, hxW₀⟩⟩
  have : Nonempty W₁.1 := ⟨⟨x, hxW₁⟩⟩
  have hga : C.germToFunctionField W₀ (f.appLE U W₀ h2 u) = fpull f (Y.germToFunctionField U u) :=
    (fpull_gff f h2 u).symm
  have hgb : C.germToFunctionField W₀ (C.presheaf.map (homOfLE h1).op v) =
      C.germToFunctionField W₁.1 v := gff_res h1 v
  have hfne : fpull f (Y.germToFunctionField U u) ≠ 0 := by
    obtain ⟨w, hw, hw'⟩ := exists_unit_of_isLocEq f hA (hloc (f x) hx)
    rw [← hw']
    exact fpull_ne_zero f hw
  have hvne : C.germToFunctionField W₁.1 v ≠ 0 := germToFunctionField_ne_zero hv
  obtain ⟨W, hW, hxW, hspan⟩ := exists_span_eq (W := W₀) (a := f.appLE U W₀ h2 u)
    (b := C.presheaf.map (homOfLE h1).op v) (by rw [hga]; exact hfne) (by rw [hgb]; exact hvne)
    (fun w hw hw1 => by
      rw [hga, hgb, ← cpull_eq_of f hD hA (hloc (f w) (h2 hw)),
        ← Scheme.algebraMap_germ_eq_germToFunctionField C hxW₁ v, hov w (h1 hw) hw1,
        Int.toNat_of_nonneg (hE0 w)]) x hxW₀
  have hWW₁ : W ≤ W₁ := Subtype.coe_le_coe.mp (hW.trans h1)
  refine ⟨W, hW.trans h2, hxW, ?_⟩
  rw [ideal_res_span (effI (cpull f D)) hWW₁ hKv]
  have e1 : C.presheaf.map (homOfLE hW).op (f.appLE U W₀ h2 u) = f.appLE U W (hW.trans h2) u := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have e2 : C.presheaf.map (homOfLE hW).op (C.presheaf.map (homOfLE h1).op v) =
      C.presheaf.map (homOfLE (hW.trans h1)).op v := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [← e1, hspan, e2]
  rfl

/-- **T7a**: the ideal sheaf of the pull-back of an effective divisor is the pull-back of its ideal
sheaf. -/
theorem effI_cpull [QuasiCompact f] {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y)
    (hD0 : ∀ z, 0 ≤ D z) (hfin : (Function.support D).Finite) (hA : Avoid f D) :
    effI (cpull f D) = (effI D).comap f := by
  have hufd : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y) := fun y => inferInstance
  choose U hyU u hu hIu hou using fun y : Y => effGen hufd hD hfin y
  have hne : ∀ y, Nonempty ((U y : Y.Opens)) := fun y => ⟨⟨y, hyU y⟩⟩
  have hgu : ∀ y, Y.germToFunctionField (U y) (u y) ≠ 0 := fun y => germToFunctionField_ne_zero (hu y)
  have ho : ∀ y, ∀ w ∈ (U y : Y.Opens), coheight w = 1 →
      Scheme.ord (Y.germToFunctionField (U y) (u y)) w = (D w).toNat := fun y w hw hw1 => by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField Y (hyU y)]
    exact hou y w hw hw1
  apply le_antisymm
  · choose W e hxW hW using fun x : C =>
      exists_span_cpull f hD hD0 hA (hgu (f x)) (ho (f x)) x (hyU (f x))
    refine Scheme.IdealSheafData.le_of_iSup_eq_top W
      (eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxW x⟩) fun x => ?_
    rw [hW x, Ideal.span_le, Set.singleton_subset_iff]
    exact appLE_mem_comap _ f (U (f x)) (W x) (e x) (by rw [hIu]; exact Ideal.subset_span rfl)
  · refine (Scheme.IdealSheafData.map_gc f _ _).mpr ?_
    refine Scheme.IdealSheafData.le_of_iSup_eq_top U
      (eq_top_iff.mpr fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hyU y⟩) fun y => ?_
    rw [hIu y, Ideal.span_le, Set.singleton_subset_iff]
    show u y ∈ ((effI (cpull f D)).subschemeι ≫ f).ker.ideal (U y)
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
    change (effI (cpull f D)).subschemeι.app (f ⁻¹ᵁ (U y : Y.Opens)) (f.app (U y) (u y)) = 0
    refine (effI (cpull f D)).subscheme.IsSheaf.section_ext fun z hz => ?_
    obtain ⟨W, e, hxW, hW⟩ := exists_span_cpull f hD hD0 hA (hgu y) (ho y)
      ((effI (cpull f D)).subschemeι z) hz
    have hmem : f.appLE (U y) W e (u y) ∈ (effI (cpull f D)).ideal W := by
      rw [hW]
      exact Ideal.subset_span rfl
    rw [← (effI (cpull f D)).ker_subschemeι, Scheme.Hom.ker_apply, RingHom.mem_ker] at hmem
    refine ⟨(effI (cpull f D)).subschemeι ⁻¹ᵁ W,
      ((TopologicalSpace.Opens.map (effI (cpull f D)).subschemeι.base).map (homOfLE e)).le, hxW, ?_⟩
    rw [map_zero]
    exact (map_app_apply _ e _ _).trans hmem

end Pull

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaSquare_Pts =====
section

/-!
# Unit S4-ThetaSquare, file Pts: chart points of `J` and translates of `W_{g-1}`

Input for `coheight (zTheta P0) ≤ 1` (file `Codim`, Krull on the chart `X0`):
* `kJ yR`: the `K`-point of `J` at the closed point `yR` of `X0`; `pt_kJ` (it is `jX0 (kpt yR)`) and `cls_kJ`
  (its class is `[Zdiv A] - [Θ]`, `A` the `g` points of `yR`); `deg_thetaK : deg [Θ] = g`;
* `exists_cJ`: the `K`-point `c_φ` with class `[φ] + (g-1)[P0] - [Θ]`;
* `mem_W_of_cls`: a class `[Zdiv S] - (g-1)[P0]` with `#S = g-1` lies on `W`;
* `mem_transl_W`: if `φ` is one of the points of `yR`, then `jX0 (kpt yR) - c_φ ∈ W`;
* `finite_zeros`: a nonzero `u ∈ Rfin` has finitely many zeros.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB

universe u

section Pts

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- A nonzero `u ∈ Rfin` has finitely many zeros. -/
theorem finite_zeros {u : Rfin K F} (hu : u ≠ 0) : {φ : Rfin K F →ₐ[K] K | φ u = 0}.Finite := by
  have hI : Ideal.span {u} ≠ (0 : Ideal (Rfin K F)) := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  refine ((Ideal.finite_factors hI).preimage ptP_injective.injOn).subset fun φ hφ => ?_
  show (ptP φ).asIdeal ∣ Ideal.span {u}
  rw [Ideal.dvd_span_singleton]
  exact mem_ptP.2 hφ

end Pts

end RamanujanPetersson.ThetaSquare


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

omit [IsAlgClosed k] in
theorem exists_lift : ∃ w : stalk Λ ((res j Λ).obj (pbSES s).X₂) (genPt A),
    gs A ((res j Λ).map (pbSES s).g ≫ (resUnitIsoOf (Λ := Λ) j).hom) w = oneStalk Λ (genPt A) :=
  (ModuleCat.epi_iff_surjective _).1 ((epi_iff_stalk Λ _).1 (hSU j s).epi_g (genPt A)) (oneStalk Λ (genPt A))

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

omit [IsAlgClosed k] [IsDomain A] [IsIntegrallyClosed A] in
include hG in
theorem hP : IsLisse Λ ((res j Λ).obj (pbSES s).X₂) := isLisse_of_ext hG (hSU j s)

omit [IsAlgClosed k] in
theorem hR : IsRepExt (EssSurj.fibRep A K G hG) (EssSurj.fibRep A K _ (hP j s hG))
    (gs A (SU j s).f) (unitCoord Λ (genPt A) ∘ₗ gs A (SU j s).g) :=
  isRepExt_fibRep A K hG (hP j s hG) (hSU j s)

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

variable (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

omit [IsAlgClosed k] in
theorem phi_fib (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]
    (hG : IsLisse Λ G) (τ : Pi1 A K) (v : stalk Λ ((res j Λ).obj (pbSES s).X₂) (genPt A)) :
    phi j s (EssSurj.fibRep A K _ (hP j s hG) τ v) = Top j G K τ (phi j s v) := by
  have h1 : EssSurj.fibRep A K _ (hP j s hG) τ =
      galRep Λ ((res j Λ).obj (pbSES s).X₂) (genPt A) (Function.surjInv (genToPi1_surjective A K) τ) := by
    conv_lhs => rw [← Function.surjInv_eq (genToPi1_surjective A K) τ]
    exact EssSurj.fibRep_genToPi1 A K _ _ _
  rw [h1]
  exact LinearMap.congr_fun (galRep_natural Λ _ (genPt A) _) v

section Add

end Add

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelVa =====
section

/-!
# S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit

* `h0Eval_mk₀`, `h0Eval_Hmap_mk₀`, `vS_isUnit`, `h0Push_mk₀`, `bdδ_toQ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

universe u

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

omit [IsAlgClosed k] [IsDomain A] in
theorem h0Push_mk₀ (ψ : (res j Λ).obj (unitSh Λ (P1 k)) ⟶ G) :
    h0Push j G (Ext.mk₀ (((resAdj j Λ).homEquiv _ _) ψ)) = Ext.mk₀ ((resUnitIsoOf (Λ := Λ) j).inv ≫ ψ) := by
  show Ext.addEquiv₀.symm ((resUnitIsoOf (Λ := Λ) j).symm.hom ≫ ((resAdj j Λ).homAddEquiv _ _).symm
    (Ext.addEquiv₀ (Ext.addEquiv₀.symm (((resAdj j Λ).homEquiv _ _) ψ)))) = _
  rw [AddEquiv.apply_symm_apply]
  exact congrArg (fun f => Ext.mk₀ ((resUnitIsoOf (Λ := Λ) j).inv ≫ f))
    (((resAdj j Λ).homEquiv _ _).symm_apply_apply ψ)

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_Lefschetz_ShapData =====
section

/-!
# S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover

Generic part (`ShapGen`): two pro-charts with boundary data `D` (of `V`) and `D'` (of `U`), an isomorphism
`f : proChart(V) ≃+* proChart(U)` equivariant along an injective `r : π₁(U) →* π₁(V)` with `r⁻¹(Γ) = Γ_U`, and
"stabiliser in `Γ` ⇒ inertia" on `V`. Then `gπ`, `gxT` (from `D.cover`), `gJ` satisfy the three Shapiro
hypotheses `InertiaLift`, `DCover`, `DDisj` of `CurveCoh_ShapiroCone` for `H = range r`.

Concrete part (`ShapE`): `V = K`, `U = E ⊆ K_U` over `k' = Kc 𝔽_q E`, `f = chartE.symm`, `r = thetaE`:
`thetaE_mem_pi1geo_iff`, `thetaE_injective`, `stab_mem_inertia_K`, the objects `bdPiE`, `bdxE`, `bdJE` and
`shap_inertiaLift`, `shap_dCover`, `shap_dDisj`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh CP4a

noncomputable section

section ShapGen

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
variable {A' K' R0' : Type} [CommRing A'] [Field K'] [Algebra A' K'] [CommRing R0'] [Algebra R0' K']
  [Algebra R0' (maxUnram A' K')] [IsScalarTower R0' K' (maxUnram A' K')]

/-- Pulling back along an equivariant isomorphism commutes with the pointwise action. -/
theorem comap_smul_equiv (f : proChart A K R0 ≃+* proChart A' K' R0') (r : Pi1 A' K' →* Pi1 A K)
    (hf : ∀ σ x, f (r σ • x) = σ • f x) (σ : Pi1 A' K') (Q : Ideal (proChart A' K' R0')) :
    (σ • Q).comap f = r σ • Q.comap f := by
  ext x
  rw [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Ideal.mem_comap, ← map_inv r σ, hf]

end ShapGen

section ShapE

end ShapE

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

variable {K}

section RFix

variable {E L : IntermediateField K (AlgebraicClosure K)} (hEL : E ≤ L)

/-- `R_fin(E) → rfixE`. -/
def rfixMap : Rfin Fq E →+* rfixE Fq hEL where
  toFun x := ⟨⟨IntermediateField.inclusion hEL (x : E), isIntegral_incl_ptE Fq hEL x⟩, incl_mem_rfixE Fq hEL x⟩
  map_one' := rfixE_ext Fq hEL rfl
  map_mul' _ _ := rfixE_ext Fq hEL rfl
  map_zero' := rfixE_ext Fq hEL rfl
  map_add' _ _ := rfixE_ext Fq hEL rfl

end RFix

section Hyp

end Hyp

end PtE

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

variable (Λ) in
/-- `A_Γ ≃ (Blk (π Γ) → Λ)`, `[F] ↦ (ω ↦ Σ_{x ∈ ω} F_x)`. -/
def aΓEquiv : AΓ (Λ := Λ) π Γ ≃ₗ[Λ] (Blk (Γ.map π) → Λ) :=
  LinearEquiv.ofLinearMap (LinearMap.pi fun ω => qΓ Λ π Γ ω)
    (∑ ω, jΓ Λ π Γ (bRep _ ω) ∘ₗ LinearMap.proj ω)
    (LinearMap.ext fun v => funext fun ω' => by
      simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply, map_sum,
        LinearMap.id_apply]
      rw [Fintype.sum_eq_single ω', qΓ_jΓ_apply, blk_bRep, if_pos rfl]
      intro ω hω
      rw [qΓ_jΓ_apply, blk_bRep, if_neg hω])
    (by
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply,
        LinearMap.id_apply]
      have hs := LinearMap.congr_fun (sum_eBΓ (Λ := Λ) π Γ) x
      rw [LinearMap.sum_apply, LinearMap.id_apply] at hs
      conv_rhs => rw [← hs]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [eBΓ_eq_jΓ_qΓ (Λ := Λ) π Γ (blk_bRep _ ω), LinearMap.comp_apply])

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

end Spec

section Match

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
variable {A' K' R0' : Type} [CommRing A'] [Field K'] [Algebra A' K'] [CommRing R0'] [Algebra R0' K']
  [Algebra R0' (maxUnram A' K')] [IsScalarTower R0' K' (maxUnram A' K')]
variable {q q' : ℕ} {S T : Type} (D : BdryData A K q R0 S) (hDB : ∀ Q, D.B Q ↔ IsBdryPrime A K R0 Q)

include hDB in
/-- The `D`-form of the stabiliser hypothesis of `gen_dCover`. -/
theorem hstabD_of (hstab : ∀ Q, IsBdryPrime A K R0 Q → ∀ σ ∈ pi1geo A K q, σ • Q = Q → σ ∈ Q.inertia (Pi1 A K)) :
    ∀ s, ∀ σ ∈ pi1geo A K q, σ • D.P s = D.P s → σ ∈ D.inertia s :=
  fun s σ hσ hfix => hstab _ ((hDB _).1 (D.mem s)) σ hσ hfix

end Match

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

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {q : ℕ}
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]

/-- `trueTau_spec` solved for `P (t s)` (chart-generic, rule L3'). -/
theorem trueTau_smul {S : Type} (D : BdryData A K q R0 S) (ψ : Pi1 A K) (s : S) :
    D.P (trueTau D ψ s) = (ψ * (trueH D ψ s : Pi1 A K))⁻¹ • D.P s := by
  rw [mul_inv_rev, mul_smul, trueTau_spec D ψ s, inv_smul_smul]

end Gen

section S3

end S3

end

end PerfectCx
end RamanujanPetersson


end


