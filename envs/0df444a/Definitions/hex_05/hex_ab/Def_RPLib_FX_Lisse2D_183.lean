-- Prove2me | Definitions.hex_05.hex_ab.Def_RPLib_FX_Lisse2D_183
-- name    : RPLib_FX_Lisse2D_183
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:30:53.960621+00:00
-- url     : https://prove2.me/theorems/05aba8a0-053d-5e29-a786-eeedbe3cf3d1
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 183
-- statement:
--   File 183 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
--   * `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
--   * `S4.Def_RP_JacLaw_InstBase`: S4-JacLaw, file O10e (part Base): points below points of `D(numA _)`
--   * `S4.Def_RP_JacLaw_InstL`: S4-JacLaw, file O10e (part L, law_r_m, law_m_r): the point relations of `Law`/`Assoc` on `T0[1/u3][1/u2]`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_12.hex_c4.Def_RPLib_FX_Lisse2D_116
import Definitions.hex_51.hex_1d.Def_RPLib_FX_Lisse2D_117

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 183

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
* `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
* `S4.Def_RP_JacLaw_InstBase`: S4-JacLaw, file O10e (part Base): points below points of `D(numA _)`
* `S4.Def_RP_JacLaw_InstL`: S4-JacLaw, file O10e (part L, law_r_m, law_m_r): the point relations of `Law`/`Assoc` on `T0[1/u3][1/u2]`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_PicDescent_A =====
section

/-!
# S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`

* `Pic Fq F := Divisor Fq F ⧸ princ Fq F`, `degPic`, `Pic0 Fq F := ker degPic`.
* `exists_deg_one` (**F. K. Schmidt**, from S3-ZetaSB's `delta_eq_one`): with full constant field there is a
  divisor of degree `1`.
* `finite_Pic0`, `card_Pic0_eq_hcl`: `Pic⁰` is finite and its order is the number of classes of any degree
  `N ≥ 2g - 1`; `card_Pic0_mul`: `A_N (q - 1) = h (q ^ (N + 1 - g) - 1)` with `h = #Pic⁰`.
* `prod_eq_of_newton` (abstract power-series lemma) and **`classNumber_eq_prod`**: for EVERY multiset `c ⊆ ℂ` with
  `N_m = 1 + q^m - Σ_i c_i^m` for all `m ≥ 1`, `#Pic⁰(F) = Π_i (1 - c_i)`, i.e. `h = L(1)`.
* `classNumber_zeta`: the same together with S3-ZetaSB's `zeta_shape` (`#c ≤ 2g`, `‖c_i‖ ≤ √q`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places RR ZetaSB

section PS

open PowerSeries

end PS

section Pic

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

/-- Translation by a class of degree `N` identifies `Pic⁰` with the classes of degree `N`, which (for
`N ≥ 2g - 1`) are exactly the classes of effective divisors of degree `N`. -/
theorem nonempty_equiv_classes [DecidableEq (Pic Fq F)] (hk : constField Fq F = ⊥) {N : ℕ}
    (hN : 2 * (genusF Fq F : ℤ) - 1 ≤ N) :
    Nonempty (Pic0 Fq F ≃ ((effDivs Fq F N).image (cls Fq F))) := by
  obtain ⟨D1, hD1⟩ := exists_deg_one Fq F hk
  set B : Pic Fq F := cls Fq F ((N : ℤ) • D1) with hB
  have hdegB : degPic Fq F B = N := by rw [hB, cls, degPic_mk, deg_zsmul, hD1, mul_one]
  have hT : ∀ y : Pic Fq F, y ∈ (effDivs Fq F N).image (cls Fq F) ↔ degPic Fq F y = N := by
    intro y
    constructor
    · intro hy
      obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hy
      rw [cls, degPic_mk, (mem_effDivs.mp hE).2]
    · intro hy
      obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨E, hE, hEc⟩ := exists_eff_of_deg hk hN D (by rwa [degPic_mk] at hy)
      exact Finset.mem_image.mpr ⟨E, hE, hEc⟩
  exact ⟨{ toFun := fun x => ⟨x.1 + B, (hT _).mpr (by rw [map_add, (mem_Pic0 Fq F).mp x.2, hdegB, zero_add])⟩
           invFun := fun y => ⟨y.1 - B, (mem_Pic0 Fq F).mpr (by rw [map_sub, (hT _).mp y.2, hdegB, sub_self])⟩
           left_inv := fun x => Subtype.ext (add_sub_cancel_right _ _)
           right_inv := fun y => Subtype.ext (sub_add_cancel _ _) }⟩

end Pic

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_JacLaw_Inst =====
section

/-!
# S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`

* `nestK v : T[1/w][1/v] → T[1/(w·num v)]` (`numA v`), `nestK_base`; `nestC f`, `tgtW f` read `v` off the type of `f`.
* `TT K S := S ⊗[K] S` with `iLg`, `iRg`: every `S`-instance through `CommRing S` (the path of `PreChunk K S`;
  a tensor product elaborated directly at `S_g` takes Subalgebra instances and its defeq checks time out).
* `LawData`: `mOutL rOutL lOutL`, `mU rU lU`, `ωm μm ωr ρr ωl lal`, bases `mB rB lB`.
  Base lemmas are in `Def_RP_JacLaw_InstBase`, the point relations in `Def_RP_JacLaw_InstL`.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Nest

end Nest

section NestC

end NestC

section TT

end TT

section Inst

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace LawData

variable (L : LawData K F)

noncomputable abbrev rB (y : Localization.Away L.rU →ₐ[K] K) :=
  rBase (T := T0 K F) L.Dr3 L.Dr2 L.c0 L.c1 (iL K F) (iR K F) y
noncomputable abbrev lB (y : Localization.Away L.lU →ₐ[K] K) :=
  rBase (T := T0 K F) L.Dl3 L.Dl2 L.c0 L.c1 (iR K F) (iL K F) y

end LawData

end Inst

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_InstBase =====
section

/-!
# S4-JacLaw, file O10e (part Base): points below points of `D(numA _)`

`mB_L mB_R rB_L rB_R lB_L lB_R` (`nestK_base` at `T0`, `iL`, `iR`: the base of `x ∘ nestK` is `pL x`, `pR x`)
and `m_nest r_nest l_nest` (`x ∘ μm = (x ∘ nestK) ∘ mOutL`, etc.).
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Inst

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace LawData

variable (L : LawData K F)

section Base

variable (xr : Localization.Away L.ωr →ₐ[K] K) (xl : Localization.Away L.ωl →ₐ[K] K)

theorem rB_L : (L.rB (xr.comp (nestK (K := K) L.rU))).comp (iL K F) = pL xr := nestK_base L.rU xr (iL K F)
theorem rB_R : (L.rB (xr.comp (nestK (K := K) L.rU))).comp (iR K F) = pR xr := nestK_base L.rU xr (iR K F)
theorem lB_L : (L.lB (xl.comp (nestK (K := K) L.lU))).comp (iL K F) = pL xl := nestK_base L.lU xl (iL K F)
theorem lB_R : (L.lB (xl.comp (nestK (K := K) L.lU))).comp (iR K F) = pR xl := nestK_base L.lU xl (iR K F)

end Base

end LawData

end Inst

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_InstL =====
section

/-!
# S4-JacLaw, file O10e (part L, law_r_m, law_m_r): the point relations of `Law`/`Assoc` on `T0[1/u3][1/u2]`

`law_r_m law_m_r law_l_m law_m_l law_assoc`: `r_mOut`, `m_rOut`, `l_mOut`, `m_lOut`, `assoc_mOut` at `T := T0 K F`,
`iL`, `iR`, for abstract points `y` (instantiating them at `x ∘ nestK` directly is slow).
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Inst

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace LawData

variable (L : LawData K F)

section Law

/-! The point relations of `Law`/`Assoc` for abstract points `y` of the nested localizations (instantiating them
at `x ∘ nestK` directly is slow; through these lemmas it is a plain application). -/

variable (y y₁ y₂ y₃ y₄ : Localization.Away L.mU →ₐ[K] K) (yr : Localization.Away L.rU →ₐ[K] K)

set_option maxHeartbeats 400000 in
theorem law_r_m (ha : (L.rB yr).comp (iL K F) = (L.mB y).comp (iL K F))
    (hc : (L.rB yr).comp (iR K F) = y.comp L.mOutL) : yr.comp L.rOutL = (L.mB y).comp (iR K F) :=
  r_mOut (T := T0 K F) (T' := T0 K F) (D3 := L.Dm3) (D3' := L.Dr3) (D2 := L.Dm2) (D2' := L.Dr2) (c0 := L.c0)
    (c1 := L.c1) (φa := iL K F) (φb := iR K F) (ψa := iL K F) (ψc := iR K F) L.hr3 L.hr2 y yr ha hc

end Law

end LawData

end Inst

end RamanujanPetersson.JacLaw


end


