-- Prove2me | Definitions.hex_e1.hex_43.Def_RPLib_FX_Lisse2D_091
-- name    : RPLib_FX_Lisse2D_091
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:05:23.49315+00:00
-- url     : https://prove2.me/theorems/e143ba8e-7655-54b5-921d-d9925771b07e
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 091
-- statement:
--   File 091 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
--   * `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
--   * `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
--   * `S4.Def_RP_JacComplete_PicMv`: The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)
--   * `S4.Def_RP_ThetaCube_Bas`: S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
--   * `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
--   * `S4.Def_RP_Cone_ResTr`: S4-PD E4S arithmetic ResA, part 2: transport of normalised generators under geometric conjugation
--   * `S4.Def_RP_EtCompact_RelA1d`: S4-EtCompact, O9c assembly A6c (RelA1d): the boundary vertical `α₁`
--   * `S4.Def_RP_Cone_ResAsmFin`: S4-PD E4S arithmetic ResA, part 4b: `exists_norm_tau_fin`
--   * `S4.Def_RP_EtOrth_AsGeoT`: S4-EtOrth, part 14 (COUNT, C5): `π₁^geo` surjects onto `Gal(M_f/K)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_27.hex_c4.Def_RPLib_FX_Lisse2D_085
import Definitions.hex_3e.hex_3e.Def_RPLib_FX_Lisse2D_086
import Definitions.hex_16.hex_e6.Def_RPLib_FX_Lisse2D_087
import Definitions.hex_4f.hex_29.Def_RPLib_FX_Lisse2D_088

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 091

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
* `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
* `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
* `S4.Def_RP_JacComplete_PicMv`: The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)
* `S4.Def_RP_ThetaCube_Bas`: S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
* `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
* `S4.Def_RP_Cone_ResTr`: S4-PD E4S arithmetic ResA, part 2: transport of normalised generators under geometric conjugation
* `S4.Def_RP_EtCompact_RelA1d`: S4-EtCompact, O9c assembly A6c (RelA1d): the boundary vertical `α₁`
* `S4.Def_RP_Cone_ResAsmFin`: S4-PD E4S arithmetic ResA, part 4b: `exists_norm_tau_fin`
* `S4.Def_RP_EtOrth_AsGeoT`: S4-EtOrth, part 14 (COUNT, C5): `π₁^geo` surjects onto `Gal(M_f/K)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_JacRRFam_H =====
section

/-!
# Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields

For a function field `F / K(x)` over an ARBITRARY field `K` (no finiteness, no perfectness),
`ffDataK K F` satisfies all axioms `AxiomsK` (`ffDataK_axioms`): the Riemann input uses the pole
divisor `B` of `x` and the pole divisor `C` of an integral basis (Fintype-free port of S3 `RR_C`).
Consequences: Riemann-Roch `riemannRochFK`, and for `constField K F = ⊥` (e.g. a geometrically
integral curve) `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1` (`ellFK_eq_of_deg`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section RiemannInputK

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem ffDataK_riemannInput : ∃ B : Places.Divisor K F, 0 ≤ B ∧ 0 < (ffDataK K F).degD B ∧
    ∃ C : Places.Divisor K F, 0 ≤ C ∧
      ∃ c : ℤ, ∀ n : ℕ, (n : ℤ) * (ffDataK K F).degD B - c ≤ (ffDataK K F).ell (n • B + C) := by
  have := (bas K F).index_nonempty
  have hpos : 0 < Fintype.card (Module.Free.ChooseBasisIndex K[X] (Places.Rfin K F)) :=
    Fintype.card_pos
  refine ⟨poleBK K F, poleBK_nonneg, ?_, poleCK K F, poleCK_nonneg, 0, fun n => ?_⟩
  · rw [degD_poleBK]; exact_mod_cast hpos
  · rw [degD_poleBK]
    have h := ell_geK (K := K) (F := F) n
    have h' : ((Fintype.card (Module.Free.ChooseBasisIndex K[X] (Places.Rfin K F)) * (n + 1) : ℕ) : ℤ)
        ≤ (ffDataK K F).ell (n • poleBK K F + poleCK K F) := by exact_mod_cast h
    push_cast at h'
    nlinarith

/-- **The axioms of the abstract theory hold for function fields over any field.** -/
theorem ffDataK_axioms : (ffDataK K F).AxiomsK := ⟨ffDataK_axioms0, ffDataK_riemannInput⟩

end RiemannInputK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_I =====
section

/-!
# Riemann-Roch over an arbitrary field, part I: the classical statements for function fields

For a function field `F / K(x)` over an ARBITRARY field `K` (e.g. `K = k(V)`, non-perfect and infinite):
`L(D)`, `ℓ(D) = dim_K L(D)`, the genus, canonical divisors; Riemann-Roch
`ℓ(D) - ℓ(W - D) = deg D + ℓ(0) - g`; and when the full constant field is `K` (`constField K F = ⊥`,
e.g. a geometrically integral curve over `K`): `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section ConcreteK

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-! #### Full constant field `K` (`ℓ(0) = 1`), e.g. a geometrically integral curve over `K` -/

section FullConstantFieldK

variable (hk : Places.constField K F = ⊥)
include hk

/-- `deg W = 2g - 2`. -/
theorem degFK_canonical {W : Places.Divisor K F} (hW : IsCanonicalFK K F W) :
    W.deg = 2 * (genusFK K F : ℤ) - 2 := by
  have := Data.degD_canonicalK ffDataK_axioms hW
  rw [ffDataK_degD] at this
  rw [this]
  have h1 := ellFK_zero_of_bot hk
  simp only [ellFK] at h1
  rw [h1]; push_cast; ring

/-- **`ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1`**, over an arbitrary field `K`. -/
theorem ellFK_eq_of_deg {D : Places.Divisor K F} (hD : 2 * (genusFK K F : ℤ) - 1 ≤ D.deg) :
    (ellFK K F D : ℤ) = D.deg + 1 - genusFK K F := by
  have h1 := ellFK_zero_of_bot hk
  simp only [ellFK] at h1
  have hD' : 2 * ((ffDataK K F).genus : ℤ) - 1 ≤ D.deg := hD
  have := Data.ell_eq_of_large_degDK ffDataK_axioms (D := D) (by
    rw [ffDataK_degD, h1]; push_cast; omega)
  rw [this, h1, ffDataK_degD]; push_cast; ring

end FullConstantFieldK

end ConcreteK

/-! ### The pole-divisor family and constant field extensions (port of S3 `RR_D` to any `K`) -/

section PoleFamilyK

end PoleFamilyK

section ConstantFieldExtensionK

end ConstantFieldExtensionK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacLaw_RRk =====
section

/-!
# S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`

* `IsInf H`: `H` vanishes at the finite places. `Linf H := L(H) ∩ B` as a `K`-subspace of `B`;
  `finrank_Linf` (`= ℓ(H)`, since `L(H) ⊆ B`), `finrank_Linf_eq` (`= deg H + 1 - g` for `deg H ≥ 2g - 1`).
* `mul_mem_Linf`, `poleDiv f = (-div f) ⊔ 0`, `mem_Linf_poleDiv`.
* `ExactPole s Pinf N`: `ord_P s = -N` at `Pinf` and `0` at the other infinite places. Then
  `s ∈ Linf (N • ptInf Pinf)`, `L(H) ∩ s B = s L(H - N Pinf)` (`mem_Linf_sub_of_mul`) and `dim_K B/(s) = N`
  (`finrank_quot_of_exactPole`, when `deg Pinf = 1`).
* `deg_eq_one`: over an algebraically closed `K` every place has degree one; `constField_eq_bot'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section RRk

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem finrank_Linf_eq (hk : Places.constField K F = ⊥) {H : Places.Divisor K F} (hH : IsInf H)
    (hd : 2 * (genusFK K F : ℤ) - 1 ≤ H.deg) :
    (finrank K (Linf K F H) : ℤ) = H.deg + 1 - genusFK K F := by
  rw [finrank_Linf hH]; exact ellFK_eq_of_deg hk hd

end RRk

section AlgClosed

end AlgClosed

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_PicMv =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)

Over an algebraically closed `K`:
* `placeDeg_one`, `deg_single_one`, `eq_zero_of_nonneg_of_deg` (an effective divisor of degree `0` is `0`);
* `exists_move` (Riemann-Roch moving lemma): for a finite set `S` of places, `P ∈ S` and `Q0 ∉ S` there is `h ≠ 0` with
  `div h = E + P - (2g+1) Q0`, `E ≥ 0` vanishing on `S`;
* `pic0_le_of_gen`: a subgroup `R` of `Pic` containing `[v] - [Q0]` for all `v ∉ S` contains `Pic⁰`;
* `clsK_eq_zero_of_genus_zero`: for `g = 0` every degree-`0` class is trivial.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacLaw RamanujanPetersson.RR

section PicMv

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Moving lemma** (Riemann-Roch): `div h = E + P - (2g+1) Q0` with `E ≥ 0` vanishing on `S`. -/
theorem exists_move (S : Finset (Places.Place K F)) {P Q0 : Places.Place K F} (hP : P ∈ S) (hQ0 : Q0 ∉ S) :
    ∃ h : F, h ≠ 0 ∧ ∃ E : Places.Divisor K F, 0 ≤ E ∧ (∀ v ∈ S, E v = 0) ∧
      PlacesK.div h = E + Finsupp.single P 1 - Finsupp.single Q0 (2 * (genusFK K F : ℤ) + 1) := by
  classical
  set D : Places.Divisor K F := Finsupp.single Q0 (2 * (genusFK K F : ℤ) + 1) - Finsupp.single P 1 with hD
  have hdegD : D.deg = 2 * (genusFK K F : ℤ) := by
    rw [hD, PlacesK.Divisor.deg_sub, deg_single', deg_single']; ring
  have hk := constField_eq_bot' (K := K) (F := F)
  have hell : (ellFK K F D : ℤ) = genusFK K F + 1 := by
    rw [ellFK_eq_of_deg hk (by rw [hdegD]; omega), hdegD]; ring
  have hellv : ∀ v : Places.Place K F, (ellFK K F (D - Finsupp.single v 1) : ℤ) = genusFK K F := by
    intro v
    have hd : (D - Finsupp.single v 1).deg = 2 * (genusFK K F : ℤ) - 1 := by
      rw [PlacesK.Divisor.deg_sub, hdegD, deg_single_one]
    rw [ellFK_eq_of_deg hk (by rw [hd]), hd]; ring
  let p : S → Submodule K (LFK K F D) := fun v =>
    (LFK K F (D - Finsupp.single v.1 1)).comap (LFK K F D).subtype
  have hne : ∀ v : S, p v ≠ ⊤ := by
    intro v hv
    have hle : LFK K F D ≤ LFK K F (D - Finsupp.single v.1 1) := by
      intro x hx
      have hm : (⟨x, hx⟩ : LFK K F D) ∈ p v := by rw [hv]; exact Submodule.mem_top
      exact Submodule.mem_comap.1 hm
    have := finiteDimensional_LFK (K := K) (F := F) (D - Finsupp.single v.1 1)
    have h1 := Submodule.finrank_mono hle
    have e1 := ellFK_def (K := K) (F := F) D
    have e2 := ellFK_def (K := K) (F := F) (D - Finsupp.single v.1 1)
    have h2 := hellv v.1
    omega
  obtain ⟨⟨h, hhD⟩, hh⟩ : ∃ x : LFK K F D, ∀ v : S, x ∉ p v := by
    by_contra hcon
    push_neg at hcon
    have hcov : ⋃ v, (p v : Set (LFK K F D)) = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hcon x)
    obtain ⟨v, hv⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
    exact hne v hv
  have hh' : ∀ v ∈ S, h ∉ LFK K F (D - Finsupp.single v 1) := fun v hv hm =>
    hh ⟨v, hv⟩ (Submodule.mem_comap.2 hm)
  have h0 : h ≠ 0 := fun e => hh' P hP (e ▸ Submodule.zero_mem _)
  have hE := (mem_LFK h0).1 hhD
  refine ⟨h, h0, PlacesK.div h + D, hE, ?_, by rw [hD]; abel⟩
  intro v hv
  have hn := hh' v hv
  rw [mem_LFK h0] at hn
  by_contra hne0
  apply hn
  rw [Finsupp.le_def] at hE ⊢
  intro w
  have hw0 := hE w
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_zero, Pi.add_apply, Pi.sub_apply,
    Pi.zero_apply] at hw0 hne0 ⊢
  by_cases hw : w = v
  · subst hw
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_apply, if_neg (Ne.symm hw)]
    omega

end PicMv

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_ThetaCube_Bas =====
section

/-!
# S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
* `b3 g : Fin (3g) → Fin 3`, three blocks of size `g` (`card_blk3`);
* `HS_apply_ne`, `deg_HS`: `H_S` lives at `P0`;
* `exists_fR`: a `K`-basis of `L(H)` inside `Rfin` when `H` has no finite part;
* **`exists_fR_HS`**: for an infinite `P0` and `r ≥ g`, a basis `h^S` of `L(H_S)` indexed by `Fin |S-block| ⊕ Fin r`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Bas

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **The bases `h^S` of `L(H_S)`** (`P0` infinite, `r ≥ g`). -/
theorem exists_fR_HS (hP0 : ∀ P, Sum.inl P ≠ P0) (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) {r : ℕ}
    (hr : genusFK K F ≤ r) (hg : 0 < genusFK K F) :
    ∃ fR : Fin (Finset.univ.filter (fun k => β k ∈ S)).card ⊕ Fin r → Places.Rfin K F,
      (∀ l, incB K F (fR l) ∈ LFK K F (HS P0 n β S r)) ∧ LinearIndependent K (fun l => incB K F (fR l)) := by
  have hk := constField_eq_bot' (K := K) (F := F)
  have hd := deg_HS P0 n β S r
  refine exists_fR (fun P => HS_apply_ne P0 n β S r (hP0 P)) ?_ ?_
  · rw [ellFK_eq_of_deg hk (by rw [hd]; omega), hd, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega

end Bas

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacFrob_Val2 =====
section

/-!
# S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`

Generic:
* `ptOf_comp_xMap`, `symPt_comp_symMap`, `ptSet_comp_symMap`: the support of `y ∘ symMap f` is `(supp y) ∘ f`;
* `thetaK`, `psiJ_kpt`: `psiJ (kpt y) = [Z(y|S_g)] - [Θ]`; `cls_of_kpt`, `cls_mor`, `cls_mor_hom`: classes of `a` and `a ≫ mor φ hφ`.

For `J = J_{F-bar}` over `k-bar`:
* `PhiR_eq_pow`: `Φ b = (σ⁻¹ b)^q` on `Rfin`; `ptP_comp_PhiR`: the place of `χ ∘ Φ` is `σ_*` of the place of `χ`;
* `comp_PhiR_injective`, `Zdiv_image_PhiR`, `Zdiv_ptSet_PhiS`: `Z(y ∘ Φ_S) = σ_* Z(y)`;
* `cTheta = σ_*[Θ] - [Θ] ∈ Pic⁰`; **`jacPicEquiv_piJ0`**: `[a ≫ π_J⁰] = σ_*[a] + cTheta`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory IsDedekindDomain
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR
open RamanujanPetersson.PicDescent

universe u

section SymPt

end SymPt

section Gen

end Gen

section Spec

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

open Classical in
set_option synthInstance.maxHeartbeats 100000 in
theorem Zdiv_image_PhiR (T : Finset (Places.Rfin (kbar Fq Ω) (Fbar Fq F Ω) →ₐ[kbar Fq Ω] kbar Fq Ω)) :
    Zdiv (T.image fun χ => χ.comp (PhiR Fq F Ω hk)) = sigD Fq F Ω hk (Zdiv T) := by
  unfold Zdiv
  rw [Finset.sum_image fun χ _ χ' _ h => comp_PhiR_injective Fq F Ω hk h, map_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [ptP_comp_PhiR]
  exact (Finsupp.equivMapDomain_single _ _ _).symm

set_option synthInstance.maxHeartbeats 100000 in
theorem Zdiv_ptSet_PhiS (y : SymRing (kbar Fq Ω) (Places.Rfin (kbar Fq Ω) (Fbar Fq F Ω))
      (genusFK (kbar Fq Ω) (Fbar Fq F Ω)) →ₐ[kbar Fq Ω] kbar Fq Ω) :
    Zdiv (ptSet (y.comp (PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω))))) =
      sigD Fq F Ω hk (Zdiv (ptSet y)) :=
  (congrArg Zdiv (ptSet_comp_symMap y (PhiR Fq F Ω hk))).trans (Zdiv_image_PhiR Fq F Ω hk _)

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_Cone_ResTr =====
section

/-!
# S4-PD E4S arithmetic ResA, part 2: transport of normalised generators under geometric conjugation

* `inclU_restrict`, `exists_valuation_transport` (L3): if `τ` is the restriction of `g` to a normal level `L`, the
  place of `L` under `g • Q` is the transport of the place under `Q`, and `v_{gQ}(τ b) = v_Q(b)`.
* `norm_conj` (L4, one level): a generator normalised at `(L, Q)` conjugates by `x` (fixing `ζ_N`) to a generator
  normalised at `(L, x • Q)`.
* `NormAll`, `normAll_conj` (L4, S3 chart): the same at all constant levels `M ⊔ K(𝔽_{p^(e k)})`, `k₀ ∣ k`.
* `chi_eq_of_norm` (L5): two generators normalised at the same prime have the same value under every locally
  constant hom `Γ_H → ℤ/N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section Transport

end Transport

section Conj

end Conj

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
/-- `τ ∈ J` is normalised at `Q` at every constant level `M ⊔ K(𝔽_{p^(e k)})` with `k₀ ∣ k` (the `hnorm` shape of
`exists_norm_tau_sum`, for one prime). -/
abbrev NormAll (p e : ℕ) {N : ℕ} [NeZero N] {ζN : maxUnram (Places.Rfin Fq F) F} (hζN : IsPrimitiveRoot ζN N)
    (M : IntermediateField F (AlgebraicClosure F))
    (Q : Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))) (J : Subgroup (Pi1 (Places.Rfin Fq F) F))
    (τ : J) (k₀ : ℕ) : Prop :=
  ∀ k, 0 < k → k₀ ∣ k → ∀ (hLU : M ⊔ constLevel F p (e * k) ≤ maxUnram (Places.Rfin Fq F) F)
    [IsDedekindDomain (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))]
    [IsFractionRing (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))
      ↥(M ⊔ constLevel F p (e * k))]
    (v : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))),
    v.asIdeal = Q.comap (inclU (Places.Rinf Fq F) hLU) →
    ∀ (α : (maxUnram (Places.Rfin Fq F) F)ˣ) (b : ↥(M ⊔ constLevel F p (e * k))),
      (α : maxUnram (Places.Rfin Fq F) F) ^ N = IntermediateField.inclusion hLU b →
      kchar hζN (Γ := J) α τ = ((WithZero.log (v.valuation ↥(M ⊔ constLevel F p (e * k)) b) : ℤ) : ZMod N)

end S3

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelA1d =====
section

/-!
# S4-EtCompact, O9c assembly A6c (RelA1d): the boundary vertical `α₁`

* `alpha1 z b := sp_b (bdStkIso (z_b 1))` (`∈ ⊕ M^{I_b}` by `alpha1_mem`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

/-- **`α₁ z := (sp_b (bdStkIso (z_b 1)))_b ∈ ⊕_b M^{I_b}`.** -/
def alpha1 (z : H Λ (bdQ j G) 0) :
    CurveCoh.bdryInv (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) :=
  ⟨fun b => (spHom' j b.1 (bd_closed j b) G).hom ((bdStkIso j G b.1 b.2).hom.hom (h0Eval Λ (bdQ j G) b.1 z)),
    alpha1_mem j K hG z⟩

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_Cone_ResAsmFin =====
section

/-!
# S4-PD E4S arithmetic ResA, part 4b: `exists_norm_tau_fin`

`exists_norm_tau_sum` for `J t = I(Q t) ∩ ker π` in the S3 chart, with all level data (`d = |Gf|_{p'}`, roots of
unity, places, `x`) discharged (split from `Def_RP_Cone_ResAsm` for build time).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option maxHeartbeats 1600000 in
/-- `exists_norm_tau_sum` for `J t = I(Q t) ∩ ker π`, with the level data (`d = |Gf|_{p'}`, `ζ`, places, `x`)
discharged. -/
theorem exists_norm_tau_fin {N : ℕ} [NeZero N] (hNF : (N : F) ≠ 0)
    {ζN : maxUnram (Places.Rfin Fq F) F} (hζN : IsPrimitiveRoot ζN N)
    (hζNg : ∀ σ ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), σ ζN = ζN)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ∈ unramSet (Places.Rfin Fq F) F)
    (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    {Gf : Type} [Group Gf] [Finite Gf] (π : Pi1 (Places.Rfin Fq F) F →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    {T : Type} [Fintype T] (Qt : T → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F)))
    (hQt : ∀ t, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (Qt t))
    (hcover : ∀ Q, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q → ∃ t,
      ∃ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
        g ∈ (IntermediateField.restrict hMU).fixingSubgroup ∧ Q = g • Qt t)
    (hdisj : ∀ t t', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
      g ∈ (IntermediateField.restrict hMU).fixingSubgroup → Qt t' = g • Qt t → t = t')
    (Γ : Subgroup (Pi1 (Places.Rfin Fq F) F))
    (hΓ : ∀ σ, σ ∈ Γ ↔ σ ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ∧
      σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (hJΓ : ∀ t, Jt π (Qt t) ≤ Γ) :
    ∃ k₀, 0 < k₀ ∧ ∃ τ : ∀ t, Jt π (Qt t),
      (∀ t, TauProp (Qt t) (Jt π (Qt t)) N (τ t)) ∧
      (∀ t, NormAll p e hζN M (Qt t) (Jt π (Qt t)) (τ t) k₀) ∧
      ∀ χ : Γ → ZMod N, IsLocallyConstant χ → (∀ σ σ', χ (σ * σ') = χ σ + χ σ') →
        ∑ t, χ ⟨τ t, hJΓ t (τ t).2⟩ = 0 := by
  have hp : p.Prime := Fact.out
  have hc0 : Nat.card Gf ≠ 0 := Nat.card_pos.ne'
  obtain ⟨d, hd_def⟩ : ∃ d, d = Nat.card Gf / p ^ Nat.factorization (Nat.card Gf) p := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd_def]
    exact Nat.ordCompl_pos p hc0
  have hdF : (d : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p, hd_def]
    exact Nat.not_dvd_ordCompl hp hc0
  have hpd : p ^ Nat.factorization (Nat.card Gf) p * d = Nat.card Gf := by
    rw [hd_def]
    exact Nat.ordProj_mul_ordCompl_eq_self (Nat.card Gf) p
  have hNd : ((N * d : ℕ) : F) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero hNF hdF
  haveI : NeZero (N * d) := ⟨Nat.mul_ne_zero (NeZero.ne N) hd0.ne'⟩
  obtain ⟨ζd, hζd, hζdg⟩ := CP4a.exists_zeta_geo hq he hNd
  have hne : ∀ t, (Qt t).comap (algebraMap (Places.Rinf Fq F)
      (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))) ≠ ⊥ := by
    intro t
    have := (hQt t).1
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hQt t).2
    exact Ideal.comap_ne_bot_of_integral_mem hz0 hz (Algebra.IsIntegral.isIntegral z)
  obtain ⟨x, hx⟩ : ∃ x : T → HeightOneSpectrum (Places.Rinf Fq F), ∀ t, (x t).asIdeal =
      (Qt t).comap (algebraMap (Places.Rinf Fq F) (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))) :=
    ⟨fun t => ⟨(Qt t).comap (algebraMap (Places.Rinf Fq F) (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))),
      Ideal.IsPrime.comap _ (hK := (hQt t).1), hne t⟩, fun _ => rfl⟩
  obtain ⟨k₀, hk₀, τ, hT, hn, hs⟩ := exists_norm_tau_sum hq he (CP4a.exists_zeta_level he)
    (CP4a.isUnit_cast_Rinf hNF) hζN hζNg hM hMU Qt hQt hcover hdisj Γ hΓ (fun t => Jt π (Qt t)) hJΓ
    (fun t σ => Subgroup.mem_inf.trans (and_congr Iff.rfl (MonoidHom.mem_ker.trans (eq_one_iff_fixM hMU hπM σ))))
    (fun _ => d) (fun _ => hd0) (fun _ => CP4a.isUnit_cast_Rfin hNd) (fun _ => CP4a.isUnit_cast_Rinf hNd)
    (fun _ => ζd) (fun _ => hζd)
    (fun t σ hσ => by
      haveI := (hQt t).1
      exact hζdg σ (Kummer.inertia_le_pi1geo he hq (hP := (hQt t).1) hσ))
    x hx (fun _ => (⟨algebraMap Fq[X] F X, isIntegral_algebraMap⟩ : Places.Rfin Fq F))
    (fun t => by
      have h := JacComplete.one_lt_placeVal_inr_x (K := Fq) (F := F) (x t)
      exact h)
    (fun _ => Nat.factorization (Nat.card Gf) p)
    (fun t σ hσ => by
      show σ ^ (p ^ Nat.factorization (Nat.card Gf) p * d) ∈ Jt π (Qt t)
      rw [hpd]
      exact Subgroup.mem_inf.2 ⟨Subgroup.pow_mem _ hσ _, by rw [MonoidHom.mem_ker, map_pow, pow_card_eq_one']⟩)
  refine ⟨k₀, hk₀, τ, hT, fun t => ?_, hs⟩
  intro k hk hdvd hLU hD hF v hv α b hαb
  exact @hn k hk hdvd hLU hD hF t v hv α b hαb

end S3

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtOrth_AsGeoT =====
section

/-!
# S4-EtOrth, part 14 (COUNT, C5): `π₁^geo` surjects onto `Gal(M_f/K)`

Along `rA1 = phiG : π₁(k[X]) → π₁^geo(R_fin)` (`k` algebraically closed, algebraic over `𝔽_q`) the Artin-Schreier
value is preserved: **`asVal_rA1`** `asVal_R(f)(rA1 σ) = asVal_{k[X]}(f)(σ)`. With part 12 (`asVal_surjective`) this
gives **`geo_top`**: `π₁^geo(R_fin).map (asPi f) = ⊤` for `deg f = N ≥ 1`, `(N, q) = 1`, and **`geo_top'`** (with
`k = 𝔽̄_q`, no `k` in the statement), the hypothesis `hgeo` of `finrank_h1c_as`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a

section T

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] [Algebra Fq FK] [IsScalarTower Fq k[X] FK]

include p k FK in
/-- **Geometric fullness** of `M_f`: `π₁^geo` surjects onto `Gal(M_f/K)`. -/
theorem geo_top (f0 : Fq[X]) (fR : Rfin Fq (RatFunc Fq))
    (hf : algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) fR = algebraMap Fq[X] (RatFunc Fq) f0) {N : ℕ}
    (h : (covM Fq (asMf_mem Fq fR)).IsASGen Fq (asMf Fq fR) (asY Fq fR)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) fR) N) :
    (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)).map (asPi Fq fR) = ⊤ := by
  have hdeg := h.deg
  rw [hf, RatFunc.intDegree_polynomial] at hdeg
  have hN : f0.natDegree = N := by exact_mod_cast hdeg
  have hmap : (f0.map (algebraMap Fq k)).natDegree = N := by
    rw [natDegree_map, hN]
  obtain ⟨n, hp, hcard⟩ := FiniteField.card Fq p
  have hpN : ¬ p ∣ (f0.map (algebraMap Fq k)).natDegree := by
    rw [hmap]
    intro hd
    have h1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hd h.coprime)
      (by rw [hcard]; exact dvd_pow_self p n.ne_zero)
    exact hp.one_lt.ne' h1
  rw [eq_top_iff]
  intro g _
  obtain ⟨σ, hσ⟩ := asVal_surjective Fq p k FK (f0.map (algebraMap Fq k)) (hmap ▸ h.one_le) hpN (h.val g)
  refine Subgroup.mem_map.2 ⟨phiG p Fq k FK σ, (cmpR p Fq k FK σ).2, ?_⟩
  apply h.val_injective
  rw [val_asPi Fq fR h, phiG_apply, asVal_rA1 p Fq k FK f0 fR hf, hσ]

end T

end RamanujanPetersson.EtOrth

end

end


