-- Prove2me | Definitions.hex_7f.hex_b6.Def_RPLib_FX_Lisse2D_134
-- name    : RPLib_FX_Lisse2D_134
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:42:33.948536+00:00
-- url     : https://prove2.me/theorems/7fb67e59-3489-5ee9-9eb9-d4a02298c290
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 134
-- statement:
--   File 134 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CP4a_Bridge`: S4-CP4a, part c: the trace of geometric Frobenius on `H¹(X̄, ℤ/l^n)` (Core B as a hypothesis)
--   * `S4.Def_RP_CP4a_Lef`: S4-CP4a, part d2 (curve): the Lefschetz identity mod `l^n` for constant coefficients (Core B as a hypothesis)
--   * `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
--   * `S4.Def_RP_ThetaSquare_PlusX`: Unit S4-ThetaSquare, file PlusX: the plus-curve is a translate of the Abel-Jacobi map
--   * `S4.Def_RP_ThetaSquare_Curve6`: Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)
--   * `S4.Def_RP_JacFrob_PolyG`: S4-JacFrob, part PolyG: `ℤ[π] → End(J)` on points, generically
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_ca.hex_ad.Def_RPLib_FX_Lisse2D_133

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 134

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CP4a_Bridge`: S4-CP4a, part c: the trace of geometric Frobenius on `H¹(X̄, ℤ/l^n)` (Core B as a hypothesis)
* `S4.Def_RP_CP4a_Lef`: S4-CP4a, part d2 (curve): the Lefschetz identity mod `l^n` for constant coefficients (Core B as a hypothesis)
* `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
* `S4.Def_RP_ThetaSquare_PlusX`: Unit S4-ThetaSquare, file PlusX: the plus-curve is a translate of the Abel-Jacobi map
* `S4.Def_RP_ThetaSquare_Curve6`: Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)
* `S4.Def_RP_JacFrob_PolyG`: S4-JacFrob, part PolyG: `ℤ[π] → End(J)` on points, generically
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CP4a_Bridge =====
section

/-!
# S4-CP4a, part c: the trace of geometric Frobenius on `H¹(X̄, ℤ/l^n)` (Core B as a hypothesis)

* `tatePicN`: the CoreA Tate coordinates at level `n` as a map `(ℤ/l^n)^s → Pic⁰(X̄)[l^n]`; bijective when
  `A = Pic(X̄)[l^∞]` is divisible (CB1), and `π` acts by `M mod l^n` (`tatePic_frob`).
* `CoreBHyp`: Core B (CB1 + CB2) as an explicit `Prop`: `A` is `l`-divisible, and every CoreA Tate matrix of `π`
  has characteristic polynomial `Π (X - ω_i) ∈ ℤ[X]` for the zeta roots `ω`.
* `trace_of_picEquiv`: for any `ZMod (l^n)`-module `H` with an additive `Φ : H ≃ Pic⁰(X̄)[l^n]` such that
  `π (Φ (f x)) = q Φ x`, `Tr(f^m | H) = 1 + q^m - N_m` (via `exists_tateEquivN`, `coords_key`, `trace_pow_of_coords`).
* `trace_frobPar` (review R4): with the F-equivariant Kummer isomorphism `H¹_par ≃ Pic⁰(X̄)[l^n]` (S4-Kummer),
  `Tr(F^m | H¹_par(Ū, ℤ/l^n)) = 1 + q^m - N_m` for the geometric Frobenius `F`, all `m ≥ 1`.
-/

set_option autoImplicit false

open Polynomial Matrix

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer

section LinAlg

end LinAlg

section Abstract

end Abstract

section Tate

end Tate

section Frob

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (hk : constField Fq F = ⊥)

/-- **Trace from a Frobenius-equivariant `H ≃ Pic⁰(X̄)[l^n]`** (Core B as a hypothesis): if `π (Φ (f x)) = q Φ x`,
then `Tr(f^m | H) = 1 + q^m - N_m` for every `m ≥ 1`. -/
theorem trace_of_picEquiv (l n : ℕ) [Fact l.Prime] (hn : 0 < n) {N : ℕ} (hN : N = l ^ n)
    (hlq : ¬ l ∣ Fintype.card Fq) (hB : CoreBHyp hk l) {H : Type*} [AddCommGroup H] [Module (ZMod N) H]
    (f : Module.End (ZMod N) H) (Φ : H ≃+ PicBar0N (AlgebraicClosure F) hk N)
    (hΦ : ∀ x, piBar (AlgebraicClosure F) hk (Φ (f x) : PicBar (AlgebraicClosure F) hk) =
      Fintype.card Fq • (Φ x : PicBar (AlgebraicClosure F) hk)) (m : ℕ) (hm : 1 ≤ m) :
    LinearMap.trace (ZMod N) H (f ^ m) =
      (((1 + (Fintype.card Fq : ℤ) ^ m - (numPoints Fq F m : ℤ)) : ℤ) : ZMod N) := by
  have : Fact (1 < N) := ⟨hN ▸ Nat.one_lt_pow hn.ne' (Fact.out : l.Prime).one_lt⟩
  have hqu : IsUnit ((Fintype.card Fq : ℕ) : ZMod N) := by
    rw [ZMod.isUnit_iff_coprime, hN]
    exact Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hlq))
  obtain ⟨k0, hdiv, b1, hb1, M, hTate, hM, -, -, htopiff, -, -⟩ :=
    tate_module_Pic (Ω := AlgebraicClosure F) hk l hlq
  obtain ⟨c, hcard, -, -, hNm, h0, -, hfe, -⟩ := zeta_RH_FE hk
  obtain ⟨P0, hP0c, hMP⟩ := hB.2 k0 hdiv b1 hb1 M (fun j => (hTate j).1) hM c hcard.le hNm
  have hP0 : P0.Monic := by
    refine Polynomial.monic_of_injective (f := Int.castRingHom ℂ) Int.cast_injective ?_
    rw [hP0c]
    exact monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r
  obtain ⟨E, Mn, hMn, hE⟩ := exists_tateEquivN hk hdiv b1 hb1 (fun j => (hTate j).1) (fun j => (hTate j).2)
    (htopiff.mpr hB.1) hM n N hN P0 hMP
  obtain ⟨sk, hs⟩ := trace_pow_of_coords (Φ.trans E.symm) f Mn _ hqu
    (coords_key Φ E f (piBar (AlgebraicClosure F) hk) Mn _ hΦ hE) P0 hP0 c hP0c hMn h0 hfe
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [(hs k).1]
  have h := hNm (k + 1) (by omega)
  rw [(hs k).2] at h
  have h' : ((sk k : ℤ) : ℂ) = ((1 + (Fintype.card Fq : ℤ) ^ (k + 1) - (numPoints Fq F (k + 1) : ℤ) : ℤ) : ℂ) := by
    push_cast
    linear_combination h
  have h'' : sk k = 1 + (Fintype.card Fq : ℤ) ^ (k + 1) - (numPoints Fq F (k + 1) : ℤ) := by exact_mod_cast h'
  rw [h'']

end Frob

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_Lef =====
section

/-!
# S4-CP4a, part d2 (curve): the Lefschetz identity mod `l^n` for constant coefficients (Core B as a hypothesis)

* `free_of_picEquiv`, `free_curveH1par`: `H¹_par(Ū, ℤ/l^n) ≅ Pic⁰(X̄)[l^n]` is finite free over `ℤ/l^n`.
* `trace_frobH1c_curve`: `Tr(F^m | H¹_c(Ū, ℤ/l^n)) = #Fix(τ^m) - 1 + (1 + q^m - N_m)`, where `τ` is the
  permutation of the boundary `S` in any boundary-compatible geometric Frobenius `T_{φ⁻¹, τ, h}` (from the exact sequence `0 → H⁰ → ⊕_S Λ → H¹_c → H¹_par → 0`).
* `trace_geomFrobH2c_triv`: `Tr(F^m | H²_c(Ū, ℤ/l^n)) = q^m`.
* `lefschetz_triv`: `Tr(F^m | H²_c) - Tr(F^m | H¹_c) = N_m - #Fix(τ^m)` in `ℤ/l^n`, every `m ≥ 1`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer

section Lef

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (hk : constField Fq F = ⊥)

/-- A module additively isomorphic to `Pic⁰(X̄)[l^n]` is finite free over `ℤ/l^n` (CoreA + divisibility). -/
theorem free_of_picEquiv (l n : ℕ) [Fact l.Prime] {N : ℕ} (hN : N = l ^ n) (hlq : ¬ l ∣ Fintype.card Fq)
    (hB : CoreBHyp hk l) {H : Type*} [AddCommGroup H] [Module (ZMod N) H]
    (Φ : H ≃+ PicBar0N (AlgebraicClosure F) hk N) : Module.Free (ZMod N) H ∧ Module.Finite (ZMod N) H := by
  subst hN
  obtain ⟨k0, hdiv, b1, hb1, M, hTate, hM, -, -, htopiff, -, -⟩ :=
    tate_module_Pic (Ω := AlgebraicClosure F) hk l hlq
  obtain ⟨E, -⟩ := exists_tateEquiv hk hdiv b1 hb1 (fun j => (hTate j).1) (fun j => (hTate j).2)
    (htopiff.mpr hB.1) hM n
  let Ψ := Φ.trans E.symm
  let ΨL : H ≃ₗ[ZMod (l ^ n)] (Fin (2 * genusF Fq F) → ZMod (l ^ n)) := Ψ.toLinearEquiv (ZMod.map_smul Ψ)
  exact ⟨Module.Free.of_equiv ΨL.symm, Module.Finite.equiv ΨL.symm⟩

end Lef

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacComplete_AJVal =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values

* `specO K R`, `kptO x` (the `K`-point of `Spec R` at `x : R →ₐ[K] K`), `SpecMap_closedPoint`.
* `jMap φ : Spec R ⟶ J` (`Spec φ ≫ jX0`); its `K`-points have value `ψ(x ∘ φ)` (`jacPicEquiv_jMap`).
* `ajCls P0 Q = [Q] - [P0] ∈ Pic⁰`, `ajK P0 Q = jacPicEquiv⁻¹ (ajCls P0 Q)`, `ajPt P0 Q` (its point of `J`).
* **`ajMap P0 φ κ = const (κ - [Θ] - [P0]) * (jMap φ)⁻¹`** (group law on `Spec R ⟶ J`), with value
  `ajK P0 Q` at every `K`-point `x` with `ψ(x ∘ φ) = κ - [Θ] - [Q]` (`kptO_ajMap`, `ajMap_kpt`).
* **`ajPiece P0 c0 D c := ajMap P0 (lawMapP c0 D c) (kapP c0 D c)`** on the piece `Spec LocR`: value `ajPt P0 Q`
  (value lemmas for the piece: next file; see NOTES session 19).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section SpecPt

end SpecPt

section JMap

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **The Abel-Jacobi point** of `Q`: the closed point of `J` with class `[Q] - [P0]`. -/
noncomputable def ajPt (Q : Place K F) : (Jac K F).left := (ajK K F P0 Q).left (IsLocalRing.closedPoint K)

/-- **The Abel-Jacobi map on `Spec R`**: `const (κ - [Θ] - [P0]) * (Spec φ ≫ jX0)⁻¹`. -/
noncomputable def ajMap {R : Type u} [CommRing R] [Algebra K R] (φ : LawRing K F →ₐ[K] R) (κ : PicK K F) :
    specO K R ⟶ Jac K F :=
  (toUnit (specO K R) ≫ ajC K F P0 κ) * (jMap K F φ)⁻¹

/-- **Value of the AJ map**: `ajK P0 Q` at a `K`-point `x` with `ψ(x ∘ φ) = κ - [Θ] - [Q]`. -/
theorem kptO_ajMap {R : Type u} [CommRing R] [Algebra K R] (φ : LawRing K F →ₐ[K] R) (κ : PicK K F)
    (x : R →ₐ[K] K) (Q : Place K F)
    (hx : psiJ K F (kpt (x.comp φ)) = κ - thetaK K F - clsK K F (Finsupp.single Q 1)) :
    kptO x ≫ ajMap K F P0 φ κ = ajK K F P0 Q := by
  have h1 : psiJ K F (kpt (x.comp φ)) ∈ Pic0K K F := by
    rw [← jacPicEquiv_jMap K F φ x]
    exact (Multiplicative.toAdd (jacPicEquiv K F (kptO x ≫ jMap K F φ))).2
  have hmem : κ - thetaK K F - clsK K F (Finsupp.single P0 1) ∈ Pic0K K F := by
    have e : κ - thetaK K F - clsK K F (Finsupp.single P0 1) =
        psiJ K F (kpt (x.comp φ)) + (ajCls K F P0 Q : PicK K F) := by
      rw [hx]
      show _ = _ + (clsK K F (Finsupp.single Q 1) - clsK K F (Finsupp.single P0 1))
      abel
    rw [e]
    exact add_mem h1 (ajCls K F P0 Q).2
  rw [ajMap, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc,
    toUnit_unique (kptO x ≫ toUnit (specO K R)) (𝟙 _), Category.id_comp]
  apply (jacPicEquiv K F).injective
  rw [map_mul, map_inv, ajC, ajK, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, dif_pos hmem]
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd]
  apply Subtype.ext
  rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, jacPicEquiv_jMap K F φ x, hx]
  show κ - thetaK K F - clsK K F (Finsupp.single P0 1) + -(κ - thetaK K F - clsK K F (Finsupp.single Q 1)) =
    clsK K F (Finsupp.single Q 1) - clsK K F (Finsupp.single P0 1)
  abel

end JMap

section Piece

open Classical

end Piece

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_ThetaSquare_PlusX =====
section

/-!
# Unit S4-ThetaSquare, file PlusX: the plus-curve is a translate of the Abel-Jacobi map

`plusX c0 a i0 : Spec R2 ⟶ X1` (through the chart `{c0}`) and the constant `cE a i0 P0` (class `[E] + [P0] - [Θ]`)
satisfy **`plus_eq`**: `(const cE) * (plusX ≫ AJ_{P0}) = jMap lawMapPlus` (`Spec R2 → X0 → J`).
Also `exists_eq_kptO` (every `K`-point of `Spec R` is `kptO x`) and `finiteType_R1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

universe u

section KptO

end KptO

section PlusX

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable [IsAlgClosed K]

variable (a : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (i0 : Fin (genusFK K F)) (P0 : Place K F)

theorem mem_Pic0K_cE :
    clsK K F (plusE a i0) + clsK K F (Finsupp.single P0 1) - thetaK K F ∈ Pic0K K F := by
  rw [mem_Pic0K, map_sub, map_add, deg_thetaK, degPicK_clsK, degPicK_clsK, deg_plusE, deg_single_one]
  ring

end PlusX

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve6 =====
section

/-!
# Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)

* `ell_two_eq_one`: for `G ≥ 0` reduced of degree `g` with `ℓ(G) = 1`, `ℓ(W0 - G + 2[v]) = 1` for every place `v`;
* `exists_cK`, `exists_c2`: the constant `K`-points of classes `[W0] - (g-2)[P0] - [Θ]` and `g[P0] - [Θ]`;
* `exists_kJ`: a `K`-point of `J` whose closed point lies in `jX0 (X0)` is `kJ yR`;
* `avoid_of_not_mem`: `e ∉ W` makes `f_e` avoid `Θ`;
* **`isGoodFor_of`**: if `e ∉ W`, `c_K e⁻¹ ∈ jX0 (X0)`, and `AJ(q)² e c_2 ∈ jX0 (X0)` whenever `f_e (q) ∈ W`, then
  `e` is good for some `G` (`IsGoodFor P0 W0 e G`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Curve6

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- The constant `c_K` of class `[W0] - (g-2)[P0] - [Θ]`. -/
theorem exists_cK (P0 : Place K F) {W0 : Places.Divisor K F} (hW : IsCanonicalFK K F W0) :
    ∃ c : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F,
      ((Multiplicative.toAdd (jacPicEquiv K F c) : Pic0K K F) : PicK K F) =
        clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) - thetaK K F := by
  apply exists_pt_cls
  rw [map_sub, map_sub, map_zsmul, degPicK_clsK, degPicK_clsK, deg_single_one, deg_thetaK,
    degFK_canonical (constField_eq_bot' (K := K) (F := F)) hW, smul_eq_mul]
  ring

/-- The constant `c_2` of class `g[P0] - [Θ]`. -/
theorem exists_c2 (P0 : Place K F) :
    ∃ c : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F,
      ((Multiplicative.toAdd (jacPicEquiv K F c) : Pic0K K F) : PicK K F) =
        (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) - thetaK K F := by
  apply exists_pt_cls
  rw [map_sub, map_zsmul, degPicK_clsK, deg_single_one, deg_thetaK, smul_eq_mul]
  ring

end Curve6

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_JacFrob_PolyG =====
section

/-!
# S4-JacFrob, part PolyG: `ℤ[π] → End(J)` on points, generically

For a map `ψ : J ⟶ J` whose action on the classes of the `K`-points is `πM` (through an additive map `t`
from `Pic⁰`): `cls_piter`, **`cls_polyEnd`** (`F(ψ)` acts as `aeval πM F`), `hom_ext_kpt` (maps `J ⟶ J` agreeing
on `K`-points are equal), `polyEnd_X`, **`polyEnd_mul_of_cls`** (`F G ↦ (FG)(ψ) = G(ψ) ≫ F(ψ)`: the ring map
`ℤ[π] → End(J)`), `polyEnd_eq_one_iff`, **`kerPtsEquiv`** (`Ker F(ψ)(K) ≃ ker (aeval πM F)`),
**`degree_polyEnd_eq_card_ker`** (`deg F(ψ) = #ker (aeval πM F)` when `dψ = 1`, `p ∤ F(0)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Gen

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {M : Type*} [AddCommGroup M]

/-- **Values of `F(ψ)` on points**: `F(ψ)` acts as `aeval πM F`. -/
theorem cls_polyEnd (ψ : Jac K F ⟶ Jac K F) (t : Pic0K K F →+ M) (πM : Module.End ℤ M)
    (hψ : ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F,
      t (Multiplicative.toAdd (jacPicEquiv K F (a ≫ ψ))) = πM (t (Multiplicative.toAdd (jacPicEquiv K F a))))
    (P : ℤ[X]) (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    t (Multiplicative.toAdd (jacPicEquiv K F (a ≫ IsogDegB.polyEnd ψ P))) =
      aeval πM P (t (Multiplicative.toAdd (jacPicEquiv K F a))) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [IsogDegB.polyEnd_add, MonObj.comp_mul, cls0_mul, map_add, hP, hQ, map_add, LinearMap.add_apply]
  | monomial n c =>
    rw [IsogDegB.polyEnd_monomial, GrpObj.comp_zpow, cls0_zpow, map_zsmul, cls_piter ψ t πM hψ n a,
      aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]

end Gen

end RamanujanPetersson.JacFrob


end


