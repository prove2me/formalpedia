-- Prove2me | Definitions.hex_e8.hex_dd.Def_RPLib_FX_Lisse2D_147
-- name    : RPLib_FX_Lisse2D_147
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:39:51.34553+00:00
-- url     : https://prove2.me/theorems/e8dddf5f-416b-5bd5-b2a6-8343aff09301
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 147
-- statement:
--   File 147 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
--   * `S4.Def_RP_ThetaCube_Pick`: S4-ThetaCube, file Pick (D-C3, part 1): a generic choice of the auxiliary points `m`
--   * `S4.Def_RP_JacFrob_Val`: S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`
--   * `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_e1.hex_77.Def_RPLib_FX_Lisse2D_145

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 147

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `S4.Def_RP_ThetaCube_Pick`: S4-ThetaCube, file Pick (D-C3, part 1): a generic choice of the auxiliary points `m`
* `S4.Def_RP_JacFrob_Val`: S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`
* `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_ThetaCube_Good =====
section

/-!
# S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `IsSat n i B`: `B` contains the `i`-th line through each of its `K`-points; `isSat_iUnion`, `isSat_empty`;
* `ConstAlong n i φ`: `φ` is constant along the `i`-th lines; `isSat_preimage`, closure under `≫`, `*`, `⁻¹`,
  constants, `psiE`, `epsS := psiE · x0`;
* `ne_univ_of_compl`: finitely many closed sets with nonempty complements do not cover an irreducible space;
* `exists_ne_place`: every place has a different one;
* **`bad P0 n β i x0 cK c2 A`** `= ⋃ badC`: `e_S(p) ∉ Ogood` (all `S`), `p_k = A l` (`k ≠ i`), `p_k = p_k'`
  (`k ≠ k'`, both `≠ i`), in Abel-Jacobi coordinates; **`isClosed_bad`**, **`isSat_bad`**, **`bad_ne_univ`** (when
  `x0 ∈ Ogood`), **`of_not_mem_bad`** (the three conditions at a good `K`-point).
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

section Good

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

variable (n : ℕ) (β : Fin n → Fin 3) (i : Fin n) (x0 cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {s : ℕ}
  (A : Fin s → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))

theorem exists_not_mem_badC (hg : 0 < genusFK K F) (hx0 : pt (Jac K F) x0 ∈ Ogood P0 cK c2)
    (c : Finset (Fin 3) ⊕ (Fin n × Fin s) ⊕ (Fin n × Fin n)) : ∃ y, y ∉ badC P0 n β i x0 cK c2 A c := by
  obtain ⟨p0, hp0⟩ := exists_pt_coord hg P0 n (fun _ => P0)
  rcases c with S | ⟨k, l⟩ | ⟨k, k'⟩
  · refine ⟨p0.left (IsLocalRing.closedPoint K), ?_⟩
    rw [badC_inl]
    intro h
    apply h
    show (p0 ≫ epsS P0 n β S i x0).left (IsLocalRing.closedPoint K) ∈ Ogood P0 cK c2
    rw [comp_epsS, psiE_of_P0 P0 n β S i p0 hp0, _root_.one_mul]
    exact hx0
  · by_cases hk : k = i
    · exact ⟨p0.left (IsLocalRing.closedPoint K), by rw [badC_mid, if_pos hk]; simp⟩
    · obtain ⟨Q, hQ⟩ := exists_ne_place (kPl (A l))
      obtain ⟨p, hp⟩ := exists_pt_coord hg P0 n (fun _ => Q)
      refine ⟨p.left (IsLocalRing.closedPoint K), ?_⟩
      rw [badC_mid, if_neg hk]
      intro h
      apply hQ
      have e : p ≫ prj K F n k ≫ ajO P0 = A l ≫ ajO P0 := JacChunk.GrpPt.ev_inj (Jac K F) h
      rw [← Category.assoc, kPl_spec P0 (p ≫ prj K F n k), kPl_spec P0 (A l), hp k] at e
      exact ajK_injective hg P0 e
  · by_cases hk : k = i ∨ k' = i ∨ k = k'
    · exact ⟨p0.left (IsLocalRing.closedPoint K), by rw [badC_pair, if_pos hk]; simp⟩
    · obtain ⟨Q, hQ⟩ := exists_ne_place P0
      obtain ⟨p, hp⟩ := exists_pt_coord hg P0 n (fun j => if j = k then Q else P0)
      refine ⟨p.left (IsLocalRing.closedPoint K), ?_⟩
      rw [badC_pair, if_neg hk]
      intro h
      simp only [not_or] at hk
      have e : p ≫ ((prj K F n k ≫ ajO P0) * (prj K F n k' ≫ ajO P0)⁻¹) = 1 :=
        JacChunk.GrpPt.ev_inj (Jac K F) h
      rw [MonObj.comp_mul, GrpObj.comp_inv, mul_inv_eq_one, ← Category.assoc, ← Category.assoc,
        kPl_spec P0 (p ≫ prj K F n k), kPl_spec P0 (p ≫ prj K F n k')] at e
      have e2 := ajK_injective hg P0 e
      have hk1 : kPl (p ≫ prj K F n k) = Q := by simpa using hp k
      have hk2 : kPl (p ≫ prj K F n k') = P0 := by simpa [Ne.symm hk.2.2] using hp k'
      rw [hk1, hk2] at e2
      exact hQ e2

end Good

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Pick =====
section

/-!
# S4-ThetaCube, file Pick (D-C3, part 1): a generic choice of the auxiliary points `m`
* `xM c3 : X1^g ⟶ J`, `p ↦ c_3 Φ_g(p)` (class `[W0 + Σ [p_i]] - (3g-2)[P0]`, `cls_xM`), onto on `K`-points;
* `badM`: the closed conditions "`x0 ∉ Ogood`", "`p_l = P0`", "`p_l = p_l'`" on `X1^g`, each missing a point;
* **`exists_m_x0`**: `g` distinct points `m_l ≠ P0` with `x0 := c_3 Φ_g(m) ∈ Ogood` of the class `cube_PP` needs.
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

section Pick

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

variable (cK c2 c3 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)

theorem exists_not_mem_badM (hg : 0 < genusFK K F) {W0 : Places.Divisor K F} (hW : IsCanonicalFK K F W0)
    (hc2 : ((Multiplicative.toAdd (jacPicEquiv K F c2) : Pic0K K F) : PicK K F) =
        (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (c : Unit ⊕ Fin (genusFK K F) ⊕ (Fin (genusFK K F) × Fin (genusFK K F))) :
    ∃ y, y ∉ badM P0 cK c2 c3 c := by
  rcases c with _ | l | ⟨l, l'⟩
  · obtain ⟨e, he⟩ := exists_kpt_Ogood P0 cK hg hW hc2
    obtain ⟨p, hp⟩ := xM_surj P0 c3 e
    refine ⟨p.left (IsLocalRing.closedPoint K), fun h => h ?_⟩
    show (p ≫ xM P0 c3).left (IsLocalRing.closedPoint K) ∈ Ogood P0 cK c2
    rw [hp]
    exact he
  · obtain ⟨Q, hQ⟩ := exists_ne_place P0
    obtain ⟨p, hp⟩ := exists_pt_coord hg P0 (genusFK K F) (fun _ => Q)
    refine ⟨p.left (IsLocalRing.closedPoint K), fun h => hQ ?_⟩
    have e : p ≫ prj K F (genusFK K F) l ≫ ajO P0 = 1 := JacChunk.GrpPt.ev_inj (Jac K F) h
    rw [← Category.assoc, kPl_spec P0, hp l, ← ajK_self P0] at e
    exact ajK_injective hg P0 e
  · by_cases hk : l = l'
    · obtain ⟨p0, -⟩ := exists_pt_coord hg P0 (genusFK K F) (fun _ => P0)
      refine ⟨p0.left (IsLocalRing.closedPoint K), ?_⟩
      show _ ∉ (if l = l' then ∅ else _)
      rw [if_pos hk]
      exact Set.notMem_empty _
    · obtain ⟨Q, hQ⟩ := exists_ne_place P0
      obtain ⟨p, hp⟩ := exists_pt_coord hg P0 (genusFK K F) (fun j => if j = l then Q else P0)
      refine ⟨p.left (IsLocalRing.closedPoint K), ?_⟩
      show _ ∉ (if l = l' then ∅ else _)
      rw [if_neg hk]
      intro h
      have e : p ≫ ((prj K F (genusFK K F) l ≫ ajO P0) * (prj K F (genusFK K F) l' ≫ ajO P0)⁻¹) = 1 :=
        JacChunk.GrpPt.ev_inj (Jac K F) h
      rw [MonObj.comp_mul, GrpObj.comp_inv, mul_inv_eq_one, ← Category.assoc, ← Category.assoc,
        kPl_spec P0 (p ≫ prj K F (genusFK K F) l), kPl_spec P0 (p ≫ prj K F (genusFK K F) l')] at e
      have e2 := ajK_injective hg P0 e
      have hk1 : kPl (p ≫ prj K F (genusFK K F) l) = Q := by simpa using hp l
      have hk2 : kPl (p ≫ prj K F (genusFK K F) l') = P0 := by simpa [Ne.symm hk] using hp l'
      rw [hk1, hk2] at e2
      exact hQ e2

end Pick

end RamanujanPetersson.ThetaCube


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

variable (φ : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] SymRing K (Places.Rfin K F) (genusFK K F))

theorem mor_kpt (hφ : φ (lawPre K F).u0 ≠ 0) (z : BRing φ →ₐ[K] K) :
    (mor φ hφ).left (jX0 K F (kpt (z.comp (IsScalarTower.toAlgHom K (LawRing K F) (BRing φ))))) =
      jX0 K F (kpt (z.comp (rho φ))) := by
  have h := congrArg (fun f : Spec (.of (BRing φ)) ⟶ (Jac K F).left => f (kpt z)) (eJ_mor φ hφ)
  simp only [Scheme.Hom.comp_apply] at h
  rw [eJ_kpt] at h
  rw [h]
  exact congrArg (fun p => jX0 K F p) (SpecMap_kpt (rho φ) z)

/-- **Values of `mor φ hφ`**: a `K`-point with closed point `jX0 (kpt (z ∘ ι))` goes to the class `psiJ (kpt (z ∘ rho φ))`. -/
theorem jacPicEquiv_mor (hφ : φ (lawPre K F).u0 ≠ 0) (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (z : BRing φ →ₐ[K] K)
    (ha : a.left (IsLocalRing.closedPoint K) =
      jX0 K F (kpt (z.comp (IsScalarTower.toAlgHom K (LawRing K F) (BRing φ))))) :
    ((Multiplicative.toAdd (jacPicEquiv K F (a ≫ mor φ hφ)) : Pic0K K F) : PicK K F) =
      psiJ K F (kpt (z.comp (rho φ))) :=
  jacPicEquiv_of_jX0 _ _ (JacLaw.isClosed_kpt _) (by rw [left_comp_closedPoint, ha, mor_kpt])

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

/-- The class of `a ≫ mor φ hφ`: `[Z(y_S ∘ φ)] - [Θ]`. -/
theorem cls_mor (hφ : φ (lawPre K F).u0 ≠ 0) (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (z : BRing φ →ₐ[K] K)
    (ha : a.left (IsLocalRing.closedPoint K) =
      jX0 K F (kpt (z.comp (IsScalarTower.toAlgHom K (LawRing K F) (BRing φ))))) :
    ((Multiplicative.toAdd (jacPicEquiv K F (a ≫ mor φ hφ)) : Pic0K K F) : PicK K F) =
      clsK K F (Zdiv (ptSet (((z.comp (IsScalarTower.toAlgHom K (LawRing K F) (BRing φ))).comp
        (IsScalarTower.toAlgHom K (SymRing K (Places.Rfin K F) (genusFK K F)) (LawRing K F))).comp φ))) -
        thetaK K F := by
  rw [jacPicEquiv_mor φ hφ a z ha, psiJ_kpt, comp_rho_S]

/-- `[a ≫ mor φ hφ] = s[a] + (s[Θ] - [Θ])` when `Z(y ∘ φ) = s Z(y)` on classes. -/
theorem cls_mor_hom (hφ : φ (lawPre K F).u0 ≠ 0) (s : PicK K F ≃+ PicK K F)
    (hs : ∀ y : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] K,
      clsK K F (Zdiv (ptSet (y.comp φ))) = s (clsK K F (Zdiv (ptSet y))))
    (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (z : BRing φ →ₐ[K] K)
    (ha : a.left (IsLocalRing.closedPoint K) =
      jX0 K F (kpt (z.comp (IsScalarTower.toAlgHom K (LawRing K F) (BRing φ))))) :
    ((Multiplicative.toAdd (jacPicEquiv K F (a ≫ mor φ hφ)) : Pic0K K F) : PicK K F) =
      s ((Multiplicative.toAdd (jacPicEquiv K F a) : Pic0K K F) : PicK K F) + (s (thetaK K F) - thetaK K F) := by
  rw [cls_mor φ hφ a z ha, cls_of_kpt φ a z ha, hs, map_sub]
  abel

end Gen

section Spec

end Spec

end RamanujanPetersson.JacFrob


end


