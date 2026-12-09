-- Prove2me | Definitions.hex_ca.hex_ad.Def_RPLib_FX_Lisse2D_133
-- name    : RPLib_FX_Lisse2D_133
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:31:26.737424+00:00
-- url     : https://prove2.me/theorems/caad9f12-858d-5f7d-b0f0-650fd1aa4134
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 133
-- statement:
--   File 133 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CoreA`: S4-CoreA (gate G1a): `T_l Pic⁰(X̄)` is free of rank `2g`, without a Jacobian (review R3)
--   * `S4.Def_RP_JacComplete_PicJ`: The Jacobian (unit S4-JacComplete), part `PicJ` (L20, final form)
--   * `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
--   * `S4.Def_RP_ThetaSquare_Pts`: Unit S4-ThetaSquare, file Pts: chart points of `J` and translates of `W_{g-1}`
--   * `S4.Def_RP_ThetaSquare_Curve3`: Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)
--   * `S4.Def_RP_ThetaSquare_Curve6`: Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)
--   * `S4.Def_RP_ThetaSquare_Curve8`: Unit S4-ThetaSquare, file Curve8: points of `X1^g` (T4c (D), nonemptiness, part 1)
--   * `S4.Def_RP_JacFrob_Val`: S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`
--   * `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
--   * `S4.Def_RP_JacFrob_Val3`: S4-JacFrob, part Val3: `π_J := π_J⁰ · (translation by cPt)` and `[a ≫ π_J] = σ_*[a]` over `D(u0) ∩ D(Φ u0)`
--   * `S4.Def_RP_JacFrob_Hom`: S4-JacFrob, part Hom: `π_J` is a homomorphism of group objects
--   * `S4.Def_RP_JacFrob_All`: S4-JacFrob, part All: `[a ≫ π_J] = σ_*[a]` for every `K`-point; `π_J` is the arithmetic Frobenius on `Pic(X-bar)`
--   * `S4.Def_RP_JacFrob_PolyG`: S4-JacFrob, part PolyG: `ℤ[π] → End(J)` on points, generically
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_a3.hex_d6.Def_RPLib_FX_Lisse2D_132

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 133

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CoreA`: S4-CoreA (gate G1a): `T_l Pic⁰(X̄)` is free of rank `2g`, without a Jacobian (review R3)
* `S4.Def_RP_JacComplete_PicJ`: The Jacobian (unit S4-JacComplete), part `PicJ` (L20, final form)
* `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
* `S4.Def_RP_ThetaSquare_Pts`: Unit S4-ThetaSquare, file Pts: chart points of `J` and translates of `W_{g-1}`
* `S4.Def_RP_ThetaSquare_Curve3`: Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)
* `S4.Def_RP_ThetaSquare_Curve6`: Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)
* `S4.Def_RP_ThetaSquare_Curve8`: Unit S4-ThetaSquare, file Curve8: points of `X1^g` (T4c (D), nonemptiness, part 1)
* `S4.Def_RP_JacFrob_Val`: S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`
* `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
* `S4.Def_RP_JacFrob_Val3`: S4-JacFrob, part Val3: `π_J := π_J⁰ · (translation by cPt)` and `[a ≫ π_J] = σ_*[a]` over `D(u0) ∩ D(Φ u0)`
* `S4.Def_RP_JacFrob_Hom`: S4-JacFrob, part Hom: `π_J` is a homomorphism of group objects
* `S4.Def_RP_JacFrob_All`: S4-JacFrob, part All: `[a ≫ π_J] = σ_*[a]` for every `K`-point; `π_J` is the arithmetic Frobenius on `Pic(X-bar)`
* `S4.Def_RP_JacFrob_PolyG`: S4-JacFrob, part PolyG: `ℤ[π] → End(J)` on points, generically
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CoreA =====
section

/-!
# S4-CoreA (gate G1a): `T_l Pic⁰(X̄)` is free of rank `2g`, without a Jacobian (review R3)

Umbrella file of the unit (namespace `RamanujanPetersson.CoreA`). `F / Fq` is a function field with
`constField Fq F = ⊥`, genus `g`, `q = #Fq`; `Ω` is algebraically closed over `F`; `l` is a prime with `l ∤ q`.
`A = Pic(X̄)[l^∞]` (`Aℓ Ω hk l`, inside `Pic⁰(X̄)`), `π = piA` the arithmetic Frobenius, `h_n = hBar Ω hk n =
#Pic⁰(X̄)^(π^n) = #Pic⁰(X_n) = Π (1 - ω_i ^ n)`.

Parts (each file below 150 user-s):
* abstract Core A for an `l`-primary group with a Frobenius: `Ord` (orders in `GL_D(F_l)`), `Fin` (`A[l]` finite),
  `Div` (divisible part `D = l^k0 A`, `A ⧸ D` finite), `Basis`/`Tate` (Tate coordinates `tateMap`, matrices
  `IsTateMat` over `ℤ_[l]`), `Det` (`#ker = l ^ v det`), `Grow` (`v det (1 - M^(d l^j))` grows by `s` per step),
  `Rank`, `Main` (**`tate_rank`**: rank `s = e`);
* zeta inputs: `ZInt` (**`card_eq_two_genus`**: `#ω = 2g`, `Π ω_i = q^g`, `Π (1 - ω_i X) ∈ ℤ[X]`),
  `Val`/`ValZ` (**`valuation_growth_padic`**: `v_l(h_N) ≤ C + 2g v_l(N)`, `v_l(h(d l^j)) = C' + 2g j`, in `ℂ_l`);
* `Pic`: `card_primaryComponent`, `piA`, `card_fix_piA` (`#A^(π^n) = l ^ v_l(h_n)`), **`tate_rank_Pic`**.

Main result here, **`tate_module_Pic`**: with `D = l^k0 A` divisible and `Phi = A ⧸ D` finite, the level maps
`tateMap N : (ℤ/l^N)^(2g) → D` are injective with image `D[l^N]` (so `T_l A = T_l D ≅ ℤ_[l]^(2g)`), `π` acts on
`T_l` by the matrix `M`, `v det (1 - M^n) ≤ v_l(h_n) ≤ v det (1 - M^n) + K0` (the `Phi` contribution), with
equality for all `n` when `Phi = 0`; and `Phi = 0 ↔ A` is `l`-divisible `↔ #A[l] = l ^ 2g` (the divisibility that
S4-CoreB supplies).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial Matrix

namespace RamanujanPetersson.CoreA

open Places ZetaSB PicDescent RR

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {Ω : Type*} [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω] [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

/-- **G1a: `T_l Pic⁰(X̄)` is free of rank `2g` over `ℤ_[l]`** (`l ∤ q`), with the Frobenius matrix `M`, the
valuation of `det (1 - M^n)` against `v_l(h_n)`, and `Phi = 0 ↔ A` divisible `↔ #A[l] = l ^ 2g`. -/
theorem tate_module_Pic (l : ℕ) [Fact l.Prime] (hq : ¬ l ∣ Fintype.card Fq) :
    ∃ (k0 : ℕ) (hdiv : ∀ y : (smulHom (Aℓ Ω hk l) (l ^ k0)).range, ∃ z, l • z = y)
      (b1 : Fin (2 * genusF Fq F) → (smulHom (Aℓ Ω hk l) (l ^ k0)).range) (hb1 : ∀ i, l • b1 i = 0)
      (M : Matrix (Fin (2 * genusF Fq F)) (Fin (2 * genusF Fq F)) ℤ_[l]),
      (∀ N, Function.Injective (tateMap hdiv b1 hb1 N) ∧
        ∀ x : (smulHom (Aℓ Ω hk l) (l ^ k0)).range, l ^ N • x = 0 → ∃ cb, tateMap hdiv b1 hb1 N cb = x) ∧
      IsTateMat hdiv b1 hb1 (endD (piA Ω hk l) (l ^ k0)) M ∧
      Finite (Aℓ Ω hk l ⧸ (smulHom (Aℓ Ω hk l) (l ^ k0)).range) ∧
      (∃ K0, ∀ n, 0 < n → (1 - M ^ n).det ≠ 0 ∧ (1 - M ^ n).det.valuation ≤ padicValNat l (hBar Ω hk n) ∧
        padicValNat l (hBar Ω hk n) ≤ (1 - M ^ n).det.valuation + K0) ∧
      ((smulHom (Aℓ Ω hk l) (l ^ k0)).range = ⊤ ↔ ∀ y : Aℓ Ω hk l, ∃ z, l • z = y) ∧
      (Nat.card {x : Aℓ Ω hk l // l • x = 0} = l ^ (2 * genusF Fq F) ↔
        (smulHom (Aℓ Ω hk l) (l ^ k0)).range = ⊤) ∧
      ((smulHom (Aℓ Ω hk l) (l ^ k0)).range = ⊤ →
        ∀ n, 0 < n → (1 - M ^ n).det.valuation = padicValNat l (hBar Ω hk n)) := by
  obtain ⟨k0, hdiv, b1, hb1, M, h1inj, h1span, hrest⟩ := tate_rank_Pic (Ω := Ω) hk l hq
  exact ⟨k0, hdiv, b1, hb1, M, fun N => ⟨tateMap_injective hdiv b1 hb1 h1inj N,
    exists_tateMap_eq hdiv b1 hb1 h1span N⟩, hrest⟩

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_JacComplete_PicJ =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicJ` (L20, final form)

**`jacPicEquiv K F : J(K) ≃* Multiplicative Pic⁰(X_K)`** (Milne III.7.5-7.6): `kptEquiv` followed by the bijective
class map `jacPic0` (`jacPic0_injective`, `jacPic0_surjective`).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section PicJ

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem jacPicEquiv_apply (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    jacPicEquiv K F a = jacPic0 K F (kptEquiv K F a) := rfl

end PicJ

end RamanujanPetersson.JacComplete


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

/-- The value of `Spec R ⟶ J` at a `K`-point is `ψ(x ∘ φ)`. -/
theorem jacPicEquiv_jMap {R : Type u} [CommRing R] [Algebra K R] (φ : LawRing K F →ₐ[K] R) (x : R →ₐ[K] K) :
    ((Multiplicative.toAdd (jacPicEquiv K F (kptO x ≫ jMap K F φ)) : Pic0K K F) : PicK K F) =
      psiJ K F (kpt (x.comp φ)) := by
  have e : kptEquiv K F (kptO x ≫ jMap K F φ) =
      ⟨(lawChunk K F).lamB (kpt (x.comp φ)) (JacLaw.isClosed_kpt _),
        (lawChunk K F).lamB_mem_H _ (JacLaw.isClosed_kpt _)⟩ :=
    Subtype.ext (kval_jMap K F φ x)
  rw [jacPicEquiv_apply, e]
  exact jacPic0_lamB K F _ _

variable (P0 : Place K F)

/-- The `K`-point `jacPicEquiv⁻¹ ([Q] - [P0])` of `J`. -/
noncomputable def ajK (Q : Place K F) : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F :=
  (jacPicEquiv K F).symm (Multiplicative.ofAdd (ajCls K F P0 Q))

open Classical in
/-- The constant `κ - [Θ] - [P0]` (in `Pic⁰` as soon as the piece has a `K`-point). -/
noncomputable def ajC (κ : PicK K F) : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F :=
  (jacPicEquiv K F).symm (Multiplicative.ofAdd
    (if h : κ - thetaK K F - clsK K F (Finsupp.single P0 1) ∈ Pic0K K F then ⟨_, h⟩ else 0))

end JMap

section Piece

open Classical

end Piece

end RamanujanPetersson.JacComplete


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

open RamanujanPetersson.Places (Place Rfin Rinf)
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

variable (P0 : Place K F)

theorem cls_kJ (yR : LawRing K F →ₐ[K] K) :
    ((Multiplicative.toAdd (jacPicEquiv K F (kJ yR)) : Pic0K K F) : PicK K F) =
      clsK K F (Zdiv (ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)))) - thetaK K F := by
  rw [kJ, jacPicEquiv_jMap, AlgHom.comp_id, psiJ, psiS_kpt]
  rfl

theorem deg_thetaK : degPicK K F (thetaK K F) = genusFK K F := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (LawRing K F)
  obtain ⟨y0, -⟩ := JacLaw.exists_kpt (K := K) (A := LawRing K F) ((⟨m, hm.isPrime⟩ : PrimeSpectrum (LawRing K F)) : X0 K F)
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hm)
  have h0 := (mem_Pic0K K F).1 (Multiplicative.toAdd (jacPicEquiv K F (kJ y0))).2
  rw [cls_kJ, map_sub, degPicK_clsK, deg_Zdiv, card_lawPt] at h0
  omega

/-- The `K`-point `c_φ` with class `[φ] + (g-1)[P0] - [Θ]`. -/
theorem exists_cJ (hg : 0 < genusFK K F) (φ : Rfin K F →ₐ[K] K) :
    ∃ c : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F, ((Multiplicative.toAdd (jacPicEquiv K F c) : Pic0K K F) : PicK K F) =
      clsK K F (Finsupp.single (Sum.inl (ptP φ)) 1) + n0 K F • clsK K F (Finsupp.single P0 1) - thetaK K F := by
  have hm : clsK K F (Finsupp.single (Sum.inl (ptP φ)) 1) + n0 K F • clsK K F (Finsupp.single P0 1) -
      thetaK K F ∈ Pic0K K F := by
    rw [mem_Pic0K, map_sub, map_add, map_nsmul, degPicK_clsK, degPicK_clsK, deg_single_one, deg_single_one,
      deg_thetaK, nsmul_eq_mul, _root_.mul_one]
    simp only [n0]
    omega
  exact ⟨(jacPicEquiv K F).symm (Multiplicative.ofAdd ⟨_, hm⟩), by rw [MulEquiv.apply_symm_apply]; rfl⟩

end Pts

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve3 =====
section

/-!
# Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)

* `div_pow_of_div`, `le_ell_single`: if `div f = [Q'] - [Q]` with `Q ≠ Q'` then `ℓ(n[Q]) ≥ n + 1` for all `n`;
* **`eq_of_clsK_single`** (Abel for one point, `g ≥ 1`): `[Q] ~ [Q'] ⇒ Q = Q'`; `ajK_injective`;
* `kPl_kptO_plusX`: the place of the plus-curve point at `x` is `ptR2 x`; `kPl_chart`: the place of a chart point;
* **`exists_chart0`**: every `K`-point `q` of `X1` lies in a chart `{c0}`, at a point centered at `kPl q`;
  `xcR_ne_of_isCenter`: then `x - c0` does not vanish at that place;
* **`eq_iota2`**: if `ptR2 x` is the place of `q` (chart `{c0}` from `exists_chart0`), then `q = ι2 (kpt x)`.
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

section Abel

end Abel

section Geom

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem ajK_injective (hg : 0 < genusFK K F) (P0 : Place K F) : Function.Injective (ajK K F P0) := by
  intro Q Q' h
  have h1 : ajCls K F P0 Q = ajCls K F P0 Q' :=
    Multiplicative.ofAdd.injective ((jacPicEquiv K F).symm.injective h)
  have h2 : ((ajCls K F P0 Q : Pic0K K F) : PicK K F) = ajCls K F P0 Q' := by rw [h1]
  rw [coe_ajCls, coe_ajCls] at h2
  exact eq_of_clsK_single hg (sub_left_inj.1 h2)

end Geom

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

theorem ajK_self (P0 : Place K F) : ajK K F P0 P0 = 1 := by
  rw [ajK, ajCls_self, ofAdd_zero, map_one]

/-- A `K`-point of `J` with a given degree-`0` class. -/
theorem exists_pt_cls (X : PicK K F) (hX : degPicK K F X = 0) :
    ∃ c : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F,
      ((Multiplicative.toAdd (jacPicEquiv K F c) : Pic0K K F) : PicK K F) = X :=
  ⟨(jacPicEquiv K F).symm (Multiplicative.ofAdd ⟨X, (mem_Pic0K K F).2 hX⟩), by
    rw [MulEquiv.apply_symm_apply]; rfl⟩

end Curve6

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve8 =====
section

/-!
# Unit S4-ThetaSquare, file Curve8: points of `X1^g` (T4c (D), nonemptiness, part 1)

* `exists_pt_coord`: a `K`-point of `X1^n` with prescribed coordinates;
* `coe_sum_ajCls`, `deg_sum_single`: classes and degrees of `Σ [t_i]`;
* `exists_c3`: the constant `c_3` of class `[W0] - (g-2)[P0] - g[P0]`;
* `eM c3 : X1^g ⟶ J`, `p ↦ c_3 Φ_g(p)⁻¹`, of class `[W0 - Σ [p_i]] - (g-2)[P0]` (`cls_eM`), surjective on
  `K`-points (`eM_surj`);
* `ell_eq_one_of_not_mem`: `ℓ(G) = 1` when the class `[W0 - G] - (g-2)[P0]` is off `W`;
* `exists_t_swap`: the Riemann-Roch step for the chart condition at a coordinate.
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

section Curve8

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- The constant `c_3` of class `[W0] - (g-2)[P0] - g[P0]`. -/
theorem exists_c3 (P0 : Place K F) {W0 : Places.Divisor K F} (hW : IsCanonicalFK K F W0) :
    ∃ c : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F,
      ((Multiplicative.toAdd (jacPicEquiv K F c) : Pic0K K F) : PicK K F) =
        clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) -
          (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) := by
  apply exists_pt_cls
  simp only [map_sub, map_zsmul, degPicK_clsK, deg_single_one,
    degFK_canonical (constField_eq_bot' (K := K) (F := F)) hW, smul_eq_mul]
  ring

end Curve8

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_JacFrob_Val =====
section

/-!
# S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`

Generic (JacComplete context `K F : Type u`, `[IsAlgClosed K]`):
* `kptEquiv_of_jX0`, `jacPicEquiv_of_jX0`: a `K`-point `a` of `J` with closed point `jX0 x` (`x` closed in `X0`) has value
  `lamB x` in `H` and class `psiJ x` in `Pic⁰`;
* `eJ_kpt`, `mor_kpt`: `mor φ hφ` sends `jX0 (kpt (z ∘ ι))` to `jX0 (kpt (z ∘ rho φ))` for `z : S_g[1/u0][1/φ u0] →ₐ[K] K`;
* `jacPicEquiv_mor`: the class of `a ≫ mor φ hφ` is `psiJ (kpt (z ∘ rho φ))`;
* `zOf`, `zOf_comp`: every `y` with `y (φ u0) ≠ 0` factors through `S_g[1/u0][1/φ u0]`;
* `comp_rho_S`: on `S_g`, `z ∘ rho φ` is `(z ∘ ι) ∘ φ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Val

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem jacPicEquiv_of_jX0 (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (x : X0 K F) (hx : IsClosed ({x} : Set (X0 K F)))
    (ha : a.left (IsLocalRing.closedPoint K) = jX0 K F x) :
    ((Multiplicative.toAdd (jacPicEquiv K F a) : Pic0K K F) : PicK K F) = psiJ K F x := by
  rw [jacPicEquiv_apply, kptEquiv_of_jX0 a x hx ha]
  exact jacPic0_lamB (K := K) (F := F) x hx

end Val

end RamanujanPetersson.JacFrob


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

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (φ : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] SymRing K (Places.Rfin K F) (genusFK K F))

/-- The class of a `K`-point over `D(u0) ∩ D(φ u0)`: `[Z(y_S)] - [Θ]` with `y_S = z ∘ ι ∘ ι` on `S_g`. -/
theorem cls_of_kpt (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (z : BRing φ →ₐ[K] K)
    (ha : a.left (IsLocalRing.closedPoint K) =
      jX0 K F (kpt (z.comp (IsScalarTower.toAlgHom K (LawRing K F) (BRing φ))))) :
    ((Multiplicative.toAdd (jacPicEquiv K F a) : Pic0K K F) : PicK K F) =
      clsK K F (Zdiv (ptSet ((z.comp (IsScalarTower.toAlgHom K (LawRing K F) (BRing φ))).comp
        (IsScalarTower.toAlgHom K (SymRing K (Places.Rfin K F) (genusFK K F)) (LawRing K F))))) - thetaK K F :=
  (jacPicEquiv_of_jX0 a _ (JacLaw.isClosed_kpt _) ha).trans (psiJ_kpt _)

end Gen

section Spec

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_Val3 =====
section

/-!
# S4-JacFrob, part Val3: `π_J := π_J⁰ · (translation by cPt)` and `[a ≫ π_J] = σ_*[a]` over `D(u0) ∩ D(Φ u0)`

Generic: `cls_mul` (classes of products of `K`-points add), `comp_mul_toUnit` (`a ≫ (ψ * (toUnit ≫ c)) = (a ≫ ψ) * c`).
For `J = J_{F-bar}`: `cPt` (the point of class `-cTheta`), `cls_cPt`, **`piJ`**, **`jacPicEquiv_piJ`**.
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

theorem cls_mul (a b : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    ((Multiplicative.toAdd (jacPicEquiv K F (a * b)) : Pic0K K F) : PicK K F) =
      ((Multiplicative.toAdd (jacPicEquiv K F a) : Pic0K K F) : PicK K F) +
        ((Multiplicative.toAdd (jacPicEquiv K F b) : Pic0K K F) : PicK K F) := by
  rw [map_mul, toAdd_mul, AddSubgroup.coe_add]

end Gen

section Spec

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
/-- The `K`-point of `J` with class `-cTheta`. -/
noncomputable def cPt : 𝟙_ (Over (Spec (.of (kbar Fq Ω)))) ⟶ Jac (kbar Fq Ω) (Fbar Fq F Ω) :=
  (jacPicEquiv _ _).symm
    (Multiplicative.ofAdd (-(⟨cTheta Fq F Ω hk, cTheta_mem_Pic0K Fq F Ω hk⟩ : Pic0K (kbar Fq Ω) (Fbar Fq F Ω))))

set_option synthInstance.maxHeartbeats 100000 in
theorem cls_cPt :
    ((Multiplicative.toAdd (jacPicEquiv _ _ (cPt Fq F Ω hk)) : Pic0K _ _) : PicK (kbar Fq Ω) (Fbar Fq F Ω)) =
      -cTheta Fq F Ω hk := by
  rw [cPt, MulEquiv.apply_symm_apply, toAdd_ofAdd, AddSubgroup.coe_neg]

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_Hom =====
section

/-!
# S4-JacFrob, part Hom: `π_J` is a homomorphism of group objects

Generic (JacComplete context): `ptW` (a `K`-point of `J` inside `jX0(D(φ u0))` comes from a `K`-point of
`S_g[1/u0][1/φ u0]`), `UJ W` (the dense open `fst⁻¹W ∩ snd⁻¹W ∩ μ⁻¹W` of `J × J`), and `isMonHom_of_cls`:
a map `ψ : J ⟶ J` acting on the classes of the `K`-points over a dense open `W` through an additive map `s`
is a homomorphism of group objects. For `J = J_{F-bar}`: **`isMonHom_piJ`**.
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

variable (ψ : Jac K F ⟶ Jac K F) (s : PicK K F ≃+ PicK K F) (W : (Jac K F).left.Opens)

theorem mul_comp_of_cls
    (hψ : ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F, a.left (IsLocalRing.closedPoint K) ∈ W →
      ((Multiplicative.toAdd (jacPicEquiv K F (a ≫ ψ)) : Pic0K K F) : PicK K F) =
        s ((Multiplicative.toAdd (jacPicEquiv K F a) : Pic0K K F) : PicK K F))
    (b₁ b₂ : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (h₁ : b₁.left (IsLocalRing.closedPoint K) ∈ W)
    (h₂ : b₂.left (IsLocalRing.closedPoint K) ∈ W) (h₁₂ : (b₁ * b₂).left (IsLocalRing.closedPoint K) ∈ W) :
    (b₁ * b₂) ≫ ψ = (b₁ ≫ ψ) * (b₂ ≫ ψ) := by
  apply (jacPicEquiv K F).injective
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  rw [hψ _ h₁₂, cls_mul, cls_mul, map_add, hψ _ h₁, hψ _ h₂]

theorem comp_mu_comp
    (hψ : ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F, a.left (IsLocalRing.closedPoint K) ∈ W →
      ((Multiplicative.toAdd (jacPicEquiv K F (a ≫ ψ)) : Pic0K K F) : PicK K F) =
        s ((Multiplicative.toAdd (jacPicEquiv K F a) : Pic0K K F) : PicK K F))
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F ⊗ Jac K F)
    (h₁ : (p ≫ fst _ _).left (IsLocalRing.closedPoint K) ∈ W)
    (h₂ : (p ≫ snd _ _).left (IsLocalRing.closedPoint K) ∈ W)
    (h₃ : (p ≫ μ).left (IsLocalRing.closedPoint K) ∈ W) :
    p ≫ μ ≫ ψ = p ≫ (ψ ⊗ₘ ψ) ≫ μ := by
  have e : p ≫ μ = (p ≫ fst _ _) * (p ≫ snd _ _) := by rw [MonObj.mul_eq_mul, MonObj.comp_mul]
  rw [← Category.assoc, e, mul_comp_of_cls ψ s W hψ _ _ h₁ h₂ (by rw [← e]; exact h₃),
    MonObj.mul_eq_mul (M := Jac K F), MonObj.comp_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]
  simp only [Category.assoc]

theorem mul_hom_of_cls (hW : Dense (W : Set (Jac K F).left))
    (hψ : ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F, a.left (IsLocalRing.closedPoint K) ∈ W →
      ((Multiplicative.toAdd (jacPicEquiv K F (a ≫ ψ)) : Pic0K K F) : PicK K F) =
        s ((Multiplicative.toAdd (jacPicEquiv K F a) : Pic0K K F) : PicK K F)) :
    μ ≫ ψ = (ψ ⊗ₘ ψ) ≫ μ := by
  apply eq_of_kpt_eq (V := Jac K F ⊗ Jac K F) (dense_UJ W hW)
  intro u
  have hp : (u ≫ ιU _ (UJ K F W)).left (IsLocalRing.closedPoint K) ∈ UJ K F W := by
    rw [comp_left_cp]
    exact (u.left (IsLocalRing.closedPoint K)).2
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hp
  have := comp_mu_comp ψ s W hψ (u ≫ ιU _ (UJ K F W)) (by rw [comp_left_cp]; exact h₁)
    (by rw [comp_left_cp]; exact h₂) (by rw [comp_left_cp]; exact h₃)
  simpa only [Category.assoc] using this

/-- **A map `J ⟶ J` acting on the classes of the `K`-points over a dense open through `s` is a homomorphism.** -/
theorem isMonHom_of_cls (hW : Dense (W : Set (Jac K F).left))
    (hψ : ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F, a.left (IsLocalRing.closedPoint K) ∈ W →
      ((Multiplicative.toAdd (jacPicEquiv K F (a ≫ ψ)) : Pic0K K F) : PicK K F) =
        s ((Multiplicative.toAdd (jacPicEquiv K F a) : Pic0K K F) : PicK K F)) :
    IsMonHom ψ where
  one_hom := one_hom_of_mul_hom ψ (mul_hom_of_cls ψ s W hW hψ)
  mul_hom := mul_hom_of_cls ψ s W hW hψ

end Gen

section Spec

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_All =====
section

/-!
# S4-JacFrob, part All: `[a ≫ π_J] = σ_*[a]` for every `K`-point; `π_J` is the arithmetic Frobenius on `Pic(X-bar)`

Generic: `exists_kpt_mem` (every nonempty open of `J` contains a `K`-point), `invMul a` (`x ↦ x⁻¹ * a`),
`cls_all` (a homomorphism acting through `s` on the classes of the `K`-points over a dense open does so everywhere).
For `J = J_{F-bar}`: **`jacPicEquiv_piJ_all`**, **`piBar_jacPicEquiv_piJ`** (review R4, through `Ψ : PicBar ≃+ PicK`).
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

/-- **Values on all points**: a homomorphism `ψ : J ⟶ J` acting through `s` on the classes of the `K`-points
over a dense open `W` does so on all `K`-points. -/
theorem cls_all (ψ : Jac K F ⟶ Jac K F) [IsMonHom ψ] (s : PicK K F ≃+ PicK K F) (W : (Jac K F).left.Opens)
    (hW : Dense (W : Set (Jac K F).left))
    (hψ : ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F, a.left (IsLocalRing.closedPoint K) ∈ W →
      ((Multiplicative.toAdd (jacPicEquiv K F (a ≫ ψ)) : Pic0K K F) : PicK K F) =
        s ((Multiplicative.toAdd (jacPicEquiv K F a) : Pic0K K F) : PicK K F))
    (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    ((Multiplicative.toAdd (jacPicEquiv K F (a ≫ ψ)) : Pic0K K F) : PicK K F) =
      s ((Multiplicative.toAdd (jacPicEquiv K F a) : Pic0K K F) : PicK K F) := by
  have : Nonempty (Jac K F).left := ⟨(η[Jac K F]).left (IsLocalRing.closedPoint K)⟩
  obtain ⟨c, hc⟩ := exists_kpt_mem W hW.nonempty
  have h2 : (((invMul a).left ⁻¹ᵁ W : (Jac K F).left.Opens) : Set (Jac K F).left).Nonempty := by
    refine ⟨(a * c⁻¹).left (IsLocalRing.closedPoint K), ?_⟩
    show (invMul a).left ((a * c⁻¹).left (IsLocalRing.closedPoint K)) ∈ W
    rw [← comp_left_cp, comp_invMul, _root_.mul_inv_rev, _root_.inv_inv, _root_.mul_assoc,
      _root_.inv_mul_cancel, _root_.mul_one]
    exact hc
  obtain ⟨y, hy2, hy1⟩ := hW.inter_open_nonempty _ ((invMul a).left ⁻¹ᵁ W).isOpen h2
  obtain ⟨b, hb1, hb2⟩ := exists_kpt_mem (W ⊓ (invMul a).left ⁻¹ᵁ W) ⟨y, hy1, hy2⟩
  have hb2' : (b⁻¹ * a).left (IsLocalRing.closedPoint K) ∈ W := by
    rw [← comp_invMul, comp_left_cp]
    exact hb2
  have ha : a = b * (b⁻¹ * a) := (_root_.mul_inv_cancel_left b a).symm
  rw [ha, MonObj.mul_comp, cls_mul, cls_mul, map_add, hψ _ hb1, hψ _ hb2']

end Gen

section Spec

end Spec

end RamanujanPetersson.JacFrob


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

theorem cls0_mul (a b : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    Multiplicative.toAdd (jacPicEquiv K F (a * b)) =
      Multiplicative.toAdd (jacPicEquiv K F a) + Multiplicative.toAdd (jacPicEquiv K F b) := by
  rw [map_mul, toAdd_mul]

theorem cls0_zpow (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (n : ℤ) :
    Multiplicative.toAdd (jacPicEquiv K F (a ^ n)) = n • Multiplicative.toAdd (jacPicEquiv K F a) := by
  rw [map_zpow, toAdd_zpow]

/-- Values of `ψ^∘n` on points. -/
theorem cls_piter (ψ : Jac K F ⟶ Jac K F) (t : Pic0K K F →+ M) (πM : Module.End ℤ M)
    (hψ : ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F,
      t (Multiplicative.toAdd (jacPicEquiv K F (a ≫ ψ))) = πM (t (Multiplicative.toAdd (jacPicEquiv K F a))))
    (n : ℕ) (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    t (Multiplicative.toAdd (jacPicEquiv K F (a ≫ IsogDegB.piter ψ n))) =
      (πM ^ n) (t (Multiplicative.toAdd (jacPicEquiv K F a))) := by
  induction n generalizing a with
  | zero =>
    show t (Multiplicative.toAdd (jacPicEquiv K F (a ≫ 𝟙 _))) = _
    rw [Category.comp_id, pow_zero, Module.End.one_apply]
  | succ n ih =>
    show t (Multiplicative.toAdd (jacPicEquiv K F (a ≫ ψ ≫ IsogDegB.piter ψ n))) = _
    rw [← Category.assoc, ih, hψ, pow_succ, Module.End.mul_apply]

end Gen

end RamanujanPetersson.JacFrob


end


