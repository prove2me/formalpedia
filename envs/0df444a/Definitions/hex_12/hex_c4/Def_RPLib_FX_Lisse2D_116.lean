-- Prove2me | Definitions.hex_12.hex_c4.Def_RPLib_FX_Lisse2D_116
-- name    : RPLib_FX_Lisse2D_116
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:25:08.508603+00:00
-- url     : https://prove2.me/theorems/12c434d2-da28-56b4-8d6b-bf5ef4bc9058
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 116
-- statement:
--   File 116 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_JacLaw_InstL3`: S4-JacLaw, file O10e (part L, law_assoc): the point relations of `Law`/`Assoc` on `T0[1/u3][1/u2]`
--   * `S4.Def_RP_JacLaw_GenWit`: S4-JacLaw, file O9h (G5 GenWit): a witness point for the law data
--   * `S4.Def_RP_JacComplete_CommLaw`: The Jacobian (unit S4-JacComplete), part `CommLaw` (L22: Weil's law is commutative at points)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_c3.hex_8d.Def_RPLib_FX_Lisse2D_184

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 116

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_JacLaw_InstL3`: S4-JacLaw, file O10e (part L, law_assoc): the point relations of `Law`/`Assoc` on `T0[1/u3][1/u2]`
* `S4.Def_RP_JacLaw_GenWit`: S4-JacLaw, file O9h (G5 GenWit): a witness point for the law data
* `S4.Def_RP_JacComplete_CommLaw`: The Jacobian (unit S4-JacComplete), part `CommLaw` (L22: Weil's law is commutative at points)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_JacLaw_InstL3 =====
section

/-!
# S4-JacLaw, file O10e (part L, law_assoc): the point relations of `Law`/`Assoc` on `T0[1/u3][1/u2]`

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

variable (y y₁ y₂ y₃ y₄ : Localization.Away L.mU →ₐ[K] K)

set_option maxHeartbeats 400000 in
theorem law_assoc (ha : (L.mB y₄).comp (iL K F) = (L.mB y₁).comp (iL K F))
    (hb : (L.mB y₂).comp (iL K F) = (L.mB y₁).comp (iR K F))
    (hc : (L.mB y₃).comp (iR K F) = (L.mB y₂).comp (iR K F))
    (hab : (L.mB y₃).comp (iL K F) = y₁.comp L.mOutL)
    (hbc : (L.mB y₄).comp (iR K F) = y₂.comp L.mOutL) : y₃.comp L.mOutL = y₄.comp L.mOutL :=
  assoc_mOut (T1 := T0 K F) (T2 := T0 K F) (T3 := T0 K F) (T4 := T0 K F) (D3 := L.Dm3) (D2 := L.Dm2)
    (c0 := L.c0) (c1 := L.c1) (φa := iL K F) (φb := iR K F) (φb' := iL K F) (φc := iR K F) (ψab := iL K F)
    (ψc := iR K F) (χa := iL K F) (χbc := iR K F) y₁ y₂ y₃ y₄ ha hb hc hab hbc

end Law

end LawData

end Inst

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenWit =====
section

/-!
# S4-JacLaw, file O9h (G5 GenWit): a witness point for the law data

* `wit_mu_gen`: the point set of `m(a,b)` at a point of the `mOut` target, from the two `m`-roles (any `T`).
* `pair_iL`, `pair_iR`; `wit_m`, `wit_mu`, `wit_r`, `wit_l`: the four steps at `T0 = S_g ⊗ S_g`.
* **`exists_lawData_wit`**: `∃ L : LawData K F, ∃ x, x (phiS L.μm L.ωr) ≠ 0 ∧ x (psiS L.μm L.ωl) ≠ 0`
  (the hypothesis `hw` of `LawData.toPre` / `LawData.chunk`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section GenWit

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

section Gen

end Gen

variable (L : LawData K F) {a b E c : Finset (Places.Rfin K F →ₐ[K] K)}

/-- **`(a, m(a,b))` lies in `D(ωr)`.** -/
theorem wit_r {ta : Fin (genusFK K F) → (Places.Rfin K F →ₐ[K] K)} (ea : ptSet (symPt ta) = a)
    (hr2 : RoleOn L.Dr2 (c ∪ Finset.univ.image L.c1) E) (hr3 : RoleOn L.Dr3 (a ∪ E ∪ Finset.univ.image L.c0) b)
    (w : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] K) (hw : ptSet w = c) :
    pair (symPt ta) w L.ωr ≠ 0 :=
  ne_numA_r (T := T0 K F) L.Dr3 L.Dr2 L.c0 L.c1 (iL K F) (iR K F) (pair (symPt ta) w)
    (by rw [pair_iR, hw]) hr2 (by rw [pair_iL, ea]) (fun y hy => (hr3 y hy).1)

/-- **`(m(a,b), b)` lies in `D(ωl)`.** -/
theorem wit_l {tb : Fin (genusFK K F) → (Places.Rfin K F →ₐ[K] K)} (eb : ptSet (symPt tb) = b)
    (hl2 : RoleOn L.Dl2 (c ∪ Finset.univ.image L.c1) E) (hl3 : RoleOn L.Dl3 (b ∪ E ∪ Finset.univ.image L.c0) a)
    (w : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] K) (hw : ptSet w = c) :
    pair w (symPt tb) L.ωl ≠ 0 :=
  ne_numA_r (T := T0 K F) L.Dl3 L.Dl2 L.c0 L.c1 (iR K F) (iL K F) (pair w (symPt tb))
    (by rw [pair_iL, hw]) hl2 (by rw [pair_iR, eb]) (fun y hy => (hl3 y hy).1)

end GenWit

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_CommLaw =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `CommLaw` (L22: Weil's law is commutative at points)

* `comm_mOut`: `m(a,b) = m(b,a)` at points: the support of `a + b + c0` is symmetric in `a, b`, so both sides run
  through the same points of `Sym^(2g+r3)` and `Sym^(g+r2)` (`pts_mOut`, `eq_of_ptSet_eq`).
* `lawData_law_comm`, `lawData_rel_comm`: the same for the law `μm` of a `LawData` at points of `D(ωm)`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacLaw
open CategoryTheory AlgebraicGeometry

section Pt

end Pt

universe u

section Law

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (L : LawData K F)

set_option maxHeartbeats 400000 in
theorem lawData_law_comm (y y' : Localization.Away L.mU →ₐ[K] K)
    (ha : (L.mB y').comp (iL K F) = (L.mB y).comp (iR K F))
    (hb : (L.mB y').comp (iR K F) = (L.mB y).comp (iL K F)) : y.comp L.mOutL = y'.comp L.mOutL :=
  comm_mOut (T1 := T0 K F) (T2 := T0 K F) (D3 := L.Dm3) (D2 := L.Dm2) (c0 := L.c0) (c1 := L.c1)
    (φa := iL K F) (φb := iR K F) (φa' := iL K F) (φb' := iR K F) y y' ha hb

end Law

end RamanujanPetersson.JacComplete


end


