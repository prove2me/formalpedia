-- Prove2me | Definitions.hex_57.hex_d7.Def_RPLib_FX_Lisse2D_010
-- name    : RPLib_FX_Lisse2D_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:40:31.491462+00:00
-- url     : https://prove2.me/theorems/57d7f254-0537-5132-91bb-112a01cf972a
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 010
-- statement:
--   File 010 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLin_RelC`: S4-EtLin, RelC: `hcLshEquiv`, `Λ`-linearly
--   * `S4.Def_RP_Lefschetz_PtTorsor`: S4-Lefschetz, L5a: points of an unramified Galois cover form a torsor
--   * `S4.Def_RP_Lefschetz_PtExt`: S4-Lefschetz, L5b (part 1): points extend along integral extensions
--   * `S4.Def_RP_Lefschetz_PtCount`: S4-Lefschetz, L5b: counting Frobenius-fixed points of an intermediate cover
--   * `S4.Def_RP_Lefschetz_PtFix`: S4-Lefschetz, L5c1: generic point-count bookkeeping
--   * `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
--   * `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
--   * `S4.Def_RP_Lefschetz_PtLift`: S4-Lefschetz, L5c4a: the block count through `π₁(U)` (generic), block subgroup lemmas, open fixers
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_Lefschetz_Euler`: S4-Lefschetz L1: Euler characteristic of traces for a three-term complex
--   * `S4.Def_RP_Lefschetz_BlockLef`: S4-Lefschetz, L3f1: the Euler characteristic of one fixed block
--   * `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
--   * `S4.Def_RP_Lefschetz_ShapFrob`: S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius
--   * `S4.Def_RP_Lefschetz_FrobSpec`: S4-Lefschetz, L4h part 3: Frobenius data at the boundary
--   * `S4.Def_RP_Lefschetz_AmbSub`: S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`
--   * `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
--   * `S4.Def_RP_Lefschetz_H1Les`: S4-Lefschetz, L3e2d1: `H¹_c` with constant coefficients is finite free
--   * `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
--   * `S4.Def_RP_Lefschetz_BlockPt`: S4-Lefschetz, L3f2b: one fixed block counts the points of its cover
--   * `S4.Def_RP_Lefschetz_ZFin1`: S4-Lefschetz, L6z (1): finiteness of cocycle modules, the group-theoretic part
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_55.hex_01.Def_RPLib_FX_Lisse2D_004
import Definitions.hex_29.hex_51.Def_RPLib_FX_Lisse2D_005

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 010

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLin_RelC`: S4-EtLin, RelC: `hcLshEquiv`, `Λ`-linearly
* `S4.Def_RP_Lefschetz_PtTorsor`: S4-Lefschetz, L5a: points of an unramified Galois cover form a torsor
* `S4.Def_RP_Lefschetz_PtExt`: S4-Lefschetz, L5b (part 1): points extend along integral extensions
* `S4.Def_RP_Lefschetz_PtCount`: S4-Lefschetz, L5b: counting Frobenius-fixed points of an intermediate cover
* `S4.Def_RP_Lefschetz_PtFix`: S4-Lefschetz, L5c1: generic point-count bookkeeping
* `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
* `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
* `S4.Def_RP_Lefschetz_PtLift`: S4-Lefschetz, L5c4a: the block count through `π₁(U)` (generic), block subgroup lemmas, open fixers
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_Lefschetz_Euler`: S4-Lefschetz L1: Euler characteristic of traces for a three-term complex
* `S4.Def_RP_Lefschetz_BlockLef`: S4-Lefschetz, L3f1: the Euler characteristic of one fixed block
* `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
* `S4.Def_RP_Lefschetz_ShapFrob`: S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius
* `S4.Def_RP_Lefschetz_FrobSpec`: S4-Lefschetz, L4h part 3: Frobenius data at the boundary
* `S4.Def_RP_Lefschetz_AmbSub`: S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`
* `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
* `S4.Def_RP_Lefschetz_H1Les`: S4-Lefschetz, L3e2d1: `H¹_c` with constant coefficients is finite free
* `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
* `S4.Def_RP_Lefschetz_BlockPt`: S4-Lefschetz, L3f2b: one fixed block counts the points of its cover
* `S4.Def_RP_Lefschetz_ZFin1`: S4-Lefschetz, L6z (1): finiteness of cocycle modules, the group-theoretic part
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLin_RelC =====
section

/-!
# S4-EtLin, RelC: `hcLshEquiv`, `Λ`-linearly

`CurveHn.P1.hcLshEquivL`: `H¹_c(U, G) ≃ₗ[Λ] H¹(P¹, j_! G)` (`closedHL` then `HisoL`; underlying map `hcLshEquiv`).
Every `H` after the source sits at the `P1 k` form (`closedHL` with `Z := P1 k`): mixing the forms `(P1.cptOf j).Z`
and `P1 k` in one `H` type costs the kernel ~20 s (kb/kernel_tax_raw_hasext.md).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {U : Scheme.{0}} (j : U ⟶ P1 k)
  [IsOpenImmersion j]

/-- `P1.hcLshEquiv`, `Λ`-linearly. -/
def P1.hcLshEquivL (G : EtSh Λ U) (n : ℕ) : (P1.cptOf j).Hc Λ Set.univ G n ≃ₗ[Λ] H Λ ((lsh j Λ).obj G) n :=
  (@EtLin.closedHL Λ _ (P1.cptOf j).P (P1 k) (P1.cptOf j).i (P1.cptOf j).isClosedImmersion_i
    ((lsh j Λ).obj (cut Λ Set.univ G)) n).trans (EtLin.HisoL Λ ((lsh j Λ).mapIso (cutUnivIso G)) n)

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_Lefschetz_PtTorsor =====
section

/-!
# S4-Lefschetz, L5a: points of an unramified Galois cover form a torsor

For `B / A` with a finite group `G` acting (`A = B^G`, `Algebra.IsInvariant`) and every inertia group trivial
(unramified), and a field `Ω`:
* `hom_smul_free`: `w ∘ g = w` for a ring hom `w : B → Ω` forces `g = 1`;
* `hom_smul_trans`: two ring homs `w, w' : B → Ω` that agree on `A` differ by an element of `G`
  (`w' = w ∘ g`), provided the residue ring `B / ker w'` is finite.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section PtTorsor

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {G : Type} [Group G] [MulSemiringAction G B]
  {Ω : Type} [Field Ω]

/-- **Freeness**: an unramified Galois action has no fixed ring homs. -/
theorem hom_smul_free (hun : ∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) (w : B →+* Ω) {g : G}
    (h : ∀ b, w (g • b) = w b) : g = 1 := by
  have hg : g ∈ (RingHom.ker w).inertia G :=
    AddSubgroup.mem_inertia.2 fun b => (RingHom.mem_ker (f := w)).2 (by rw [map_sub, h, sub_self])
  rw [hun _ (RingHom.ker_isPrime w)] at hg
  exact hg

/-- In a finite field `κ`, every image `ι' x` of a ring hom `ι' : κ → Ω` lies in the image of any other ring hom
`ι : κ → Ω`. -/
theorem mem_range_of_finite {κ : Type} [Field κ] [Fintype κ] (ι ι' : κ →+* Ω) (x : κ) :
    ∃ z, ι z = ι' x := by
  classical
  have hmon : (X ^ Fintype.card κ - X : κ[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast Fintype.one_lt_card)
  have hroots := FiniteField.roots_X_pow_card_sub_X κ
  have hdeg : (X ^ Fintype.card κ - X : κ[X]).natDegree = Fintype.card κ :=
    FiniteField.X_pow_card_sub_X_natDegree_eq κ Fintype.one_lt_card
  have hprod : (Finset.univ.val.map fun a : κ => X - C a).prod = (X ^ Fintype.card κ - X : κ[X]) := by
    rw [← hroots]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [hroots, hdeg]; rfl)
  have hprod' : ∏ a : κ, (X - C a) = (X ^ Fintype.card κ - X : κ[X]) := hprod
  have hev := congrArg (fun f => eval (ι' x) (f.map ι)) hprod'
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_prod, eval_sub,
    eval_pow, eval_X, eval_C] at hev
  have hx : ι' x ^ Fintype.card κ - ι' x = 0 := by rw [← map_pow, FiniteField.pow_card, sub_self]
  rw [hx, Finset.prod_eq_zero_iff] at hev
  obtain ⟨z, -, hz⟩ := hev
  exact ⟨z, (sub_eq_zero.1 hz).symm⟩

end PtTorsor

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtExt =====
section

/-!
# S4-Lefschetz, L5b (part 1): points extend along integral extensions

`exists_hom_extend`: for an injective integral `C → B` and an algebraically closed field `Ω`, every ring hom
`v : C → Ω` extends to `w : B → Ω` (lying over + `IsAlgClosed.lift` on the residue rings).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section PtExt

/-- **Extension of points** along an injective integral extension, into an algebraically closed field. -/
theorem exists_hom_extend {C B Ω : Type} [CommRing C] [CommRing B] [Algebra C B] [Algebra.IsIntegral C B]
    [FaithfulSMul C B] [Field Ω] [IsAlgClosed Ω] (v : C →+* Ω) :
    ∃ w : B →+* Ω, w.comp (algebraMap C B) = v := by
  classical
  have hP : (RingHom.ker v).IsPrime := RingHom.ker_isPrime v
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker v) (⊥ : Ideal B)
    (Ideal.comap_bot_le_of_injective _ (FaithfulSMul.algebraMap_injective C B))
  have : Q.LiesOver (RingHom.ker v) := ⟨hQP.symm⟩
  have : IsDomain (C ⧸ RingHom.ker v) := Ideal.Quotient.isDomain _
  have : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain _
  let vb : C ⧸ RingHom.ker v →+* Ω := Ideal.Quotient.lift _ v fun c hc => RingHom.mem_ker.1 hc
  have hvb : Function.Injective vb := by
    refine (injective_iff_map_eq_zero vb).2 fun x hx => ?_
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 hx)
  letI : Algebra (C ⧸ RingHom.ker v) Ω := vb.toAlgebra
  have : Module.IsTorsionFree (C ⧸ RingHom.ker v) Ω := Module.isTorsionFree_iff_algebraMap_injective.2 hvb
  have hinj : Function.Injective (algebraMap (C ⧸ RingHom.ker v) (B ⧸ Q)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk Q (algebraMap C B c) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    rw [← hQP]
    exact hx
  have : Module.IsTorsionFree (C ⧸ RingHom.ker v) (B ⧸ Q) := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : Algebra.IsIntegral (C ⧸ RingHom.ker v) (B ⧸ Q) := inferInstance
  have : Algebra.IsAlgebraic (C ⧸ RingHom.ker v) (B ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let ψ : (B ⧸ Q) →ₐ[C ⧸ RingHom.ker v] Ω := IsAlgClosed.lift
  refine ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun c => ?_⟩
  show ψ (algebraMap (C ⧸ RingHom.ker v) (B ⧸ Q) (Ideal.Quotient.mk _ c)) = v c
  rw [ψ.commutes]
  rfl

end PtExt

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtCount =====
section

/-!
# S4-Lefschetz, L5b: counting Frobenius-fixed points of an intermediate cover

`B / A` with a finite group `G` (`A = B^G`, unramified), a subgroup `H`, an intermediate ring `C` with `C = B^H`,
an algebraically closed field `Ω` with an endomorphism `Fr`, a point `u : A → Ω` and a lift `w0 : B → Ω` of `u` with
`Fr ∘ w0 = w0 ∘ F` (`F ∈ G`). Then (`card_fixed_ptRes`)

  `#{x ∈ G | x⁻¹ F x ∈ H} = #{v : C → Ω over u | Fr ∘ v = v} * |H|`,

via the restrictions `ptRes C w0 x : c ↦ w0 (x • c)` (fibers = left cosets `x H`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section PtCountGen

/-- **Counting by fibers**: if `f` maps `{x | P x}` onto `{t | Q t}` with fibers the right cosets `x H`, then
`#{x | P x} = #{t | Q t} * |H|`. -/
theorem pt_card_eq_mul {G X : Type} [Group G] (H : Subgroup G) (P : G → Prop) (Q : X → Prop) (f : G → X)
    (hfib : ∀ x0 x, P x0 → (f x = f x0 ↔ x0⁻¹ * x ∈ H)) (hPH : ∀ x h, P x → h ∈ H → P (x * h))
    (hsurj : ∀ t, Q t → ∃ x, P x ∧ f x = t) (hPQ : ∀ x, P x → Q (f x)) :
    Nat.card {x : G // P x} = Nat.card {t : X // Q t} * Nat.card H := by
  classical
  have hsurj' : ∀ t, ∃ x, Q t → P x ∧ f x = t := by
    intro t
    by_cases hq : Q t
    · obtain ⟨x, hx⟩ := hsurj t hq
      exact ⟨x, fun _ => hx⟩
    · exact ⟨1, fun h => absurd h hq⟩
  choose sec hsec using hsurj'
  let e : {x : G // P x} ≃ {t : X // Q t} × H :=
    { toFun := fun x => (⟨f x.1, hPQ x.1 x.2⟩,
        ⟨(sec (f x.1))⁻¹ * x.1, (hfib _ x.1 (hsec _ (hPQ x.1 x.2)).1).1 (hsec _ (hPQ x.1 x.2)).2.symm⟩)
      invFun := fun p => ⟨sec p.1.1 * p.2, hPH _ _ (hsec _ p.1.2).1 p.2.2⟩
      left_inv := fun x => Subtype.ext (by
        show sec (f x.1) * ((sec (f x.1))⁻¹ * x.1) = x.1
        exact mul_inv_cancel_left _ _)
      right_inv := fun p => by
        have hf : f (sec p.1.1 * p.2) = p.1.1 :=
          ((hfib _ _ (hsec _ p.1.2).1).2 (by rw [inv_mul_cancel_left]; exact p.2.2)).trans (hsec _ p.1.2).2
        refine Prod.ext (Subtype.ext hf) (Subtype.ext ?_)
        show (sec (f (sec p.1.1 * p.2)))⁻¹ * (sec p.1.1 * p.2) = p.2
        rw [hf, inv_mul_cancel_left] }
  rw [Nat.card_congr e, Nat.card_prod]

end PtCountGen

section PtCount

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {G : Type} [Group G] [MulSemiringAction G B]
  {Ω : Type} [Field Ω]

/-- Two translates of a ring hom `w : B → Ω` agree only for equal group elements (unramified action). -/
theorem pt_smul_eq (hun : ∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) (w : B →+* Ω) {g₁ g₂ : G}
    (h : ∀ b, w (g₁ • b) = w (g₂ • b)) : g₁ = g₂ := by
  have h1 : g₂⁻¹ * g₁ = 1 := by
    refine hom_smul_free hun (w.comp (MulSemiringAction.toRingHom G B g₂)) fun b => ?_
    show w (g₂ • (g₂⁻¹ * g₁) • b) = w (g₂ • b)
    rw [← mul_smul, mul_inv_cancel_left]
    exact h b
  exact (inv_mul_eq_one.1 h1).symm

/-- The restriction `c ↦ w (x • c)` of a translate of `w : B → Ω` to `C`. -/
def ptRes (C : Type) [CommRing C] [Algebra C B] (w : B →+* Ω) (x : G) : C →+* Ω :=
  (w.comp (MulSemiringAction.toRingHom G B x)).comp (algebraMap C B)

theorem ptRes_apply (C : Type) [CommRing C] [Algebra C B] (w : B →+* Ω) (x : G) (c : C) :
    ptRes C w x c = w (x • algebraMap C B c) := rfl

end PtCount

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtFix =====
section

/-!
# S4-Lefschetz, L5c1: generic point-count bookkeeping

* `card_algHom_eq_fixed`: `k`-points of a `k`-algebra `R` (`k` finite, `|k| = Q`) are the `Ω`-points `v` of `R`
  with `v ∘ (k → R) = ι` and `v ^ Q = v`.
* `card_fixed_ptRes_pred`: `card_fixed_ptRes` with an extra condition `Rp` on the points (constant on fibers),
  and `finite_fixed_ptRes_pred` (the counted points form a finite set).
* `card_eq_sum_fiber`: counting a set of points by their restrictions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section PtFixGen

/-- Every `z` with `z ^ |k| = z` lies in the image of a ring hom `ι : k → Ω` (`k` finite). -/
theorem mem_range_of_pow_card_pt {k Ω : Type} [Field k] [Fintype k] [Field Ω] (ι : k →+* Ω) {z : Ω}
    (hz : z ^ Fintype.card k = z) : ∃ c, ι c = z := by
  classical
  have hmon : (X ^ Fintype.card k - X : k[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast Fintype.one_lt_card)
  have hroots := FiniteField.roots_X_pow_card_sub_X k
  have hdeg : (X ^ Fintype.card k - X : k[X]).natDegree = Fintype.card k :=
    FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card
  have hprod : (Finset.univ.val.map fun a : k => X - C a).prod = (X ^ Fintype.card k - X : k[X]) := by
    rw [← hroots]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [hroots, hdeg]; rfl)
  have hprod' : ∏ a : k, (X - C a) = (X ^ Fintype.card k - X : k[X]) := hprod
  have hev := congrArg (fun f => eval z (f.map ι)) hprod'
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_prod, eval_sub,
    eval_pow, eval_X, eval_C] at hev
  have hx : z ^ Fintype.card k - z = 0 := by rw [hz, sub_self]
  rw [hx, Finset.prod_eq_zero_iff] at hev
  obtain ⟨c, -, hc⟩ := hev
  exact ⟨c, (sub_eq_zero.1 hc).symm⟩

/-- **Counting by restrictions.** -/
theorem card_eq_sum_fiber {V U : Type} (res : V → U) (P : V → Prop) (s : Finset U)
    (hs : ∀ v, P v → res v ∈ s) [∀ u, Finite {v // res v = u ∧ P v}] :
    Nat.card {v // P v} = ∑ u ∈ s, Nat.card {v // res v = u ∧ P v} := by
  classical
  let e : {v // P v} ≃ Σ u : s, {v // res v = u ∧ P v} :=
    { toFun := fun v => ⟨⟨res v.1, hs v.1 v.2⟩, ⟨v.1, rfl, v.2⟩⟩
      invFun := fun p => ⟨p.2.1, p.2.2.2⟩
      left_inv := fun v => rfl
      right_inv := by
        rintro ⟨⟨u, hu⟩, ⟨v, hvu, hv⟩⟩
        have e : res v = u := hvu
        subst e
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_coe_sort s (fun u => Nat.card {v // res v = u ∧ P v})

end PtFixGen

section PtFix

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {G : Type} [Group G] [MulSemiringAction G B]
  {Ω : Type} [Field Ω]
variable [Finite G] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
  (H : Subgroup G) {C : Type} [CommRing C] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
  [SMulCommClass H C B] [Algebra.IsInvariant C B H]

/-- Restrictions of translates by `x` with `x⁻¹ F x ∈ H` are `Fr`-fixed points over `u`. -/
theorem ptRes_mem (Fr : Ω →+* Ω) (u : A →+* Ω) (w0 : B →+* Ω) (hw0 : w0.comp (algebraMap A B) = u) (F : G)
    (hF : ∀ b, Fr (w0 b) = w0 (F • b)) {x : G} (hx : x⁻¹ * F * x ∈ H) :
    (ptRes C w0 x).comp (algebraMap A C) = u ∧ Fr.comp (ptRes C w0 x) = ptRes C w0 x := by
  refine ⟨?_, ?_⟩
  · refine RingHom.ext fun a => ?_
    show w0 (x • algebraMap C B (algebraMap A C a)) = u a
    rw [← IsScalarTower.algebraMap_apply, smul_algebraMap]
    exact RingHom.congr_fun hw0 a
  · refine RingHom.ext fun c => ?_
    show Fr (w0 (x • algebraMap C B c)) = w0 (x • algebraMap C B c)
    have hfix : (x⁻¹ * F * x) • algebraMap C B c = algebraMap C B c :=
      smul_algebraMap (⟨x⁻¹ * F * x, hx⟩ : H) c
    have hFx : F * x = x * (x⁻¹ * F * x) := by group
    rw [hF, ← mul_smul, hFx, mul_smul, hfix]

end PtFix

end

end Lefschetz
end RamanujanPetersson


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

/-- The solutions of `z ^ Q = z` in a field form a finite set. -/
theorem finite_setOf_pow_eq {F : Type} [Field F] {Q : ℕ} (hQ : 1 < Q) : {z : F | z ^ Q = z}.Finite := by
  classical
  have hne : (X ^ Q - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hQ
  refine (((X ^ Q - X : F[X]).roots.toFinset : Set F).toFinite).subset fun z hz => ?_
  have hz' : z ^ Q = z := hz
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_pow, eval_X, hz', sub_self]

/-- A point of a finite `A`-algebra whose restriction to `A` has finite image has a finite residue ring. -/
theorem finite_quot_ker {A B Ω : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] [Field Ω]
    (w : B →+* Ω) (hu : (Set.range (w.comp (algebraMap A B))).Finite) : Finite (B ⧸ RingHom.ker w) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  have : Finite (Set.range (w.comp (algebraMap A B))) := hu.to_subtype
  let f : (s → Set.range (w.comp (algebraMap A B))) → Ω := fun c => ∑ i : s, (c i : Ω) * w i
  have hsub : Set.range w ⊆ Set.range f := by
    rintro _ ⟨b, rfl⟩
    have hb : b ∈ Submodule.span A (s : Set B) := by rw [hs]; exact Submodule.mem_top
    obtain ⟨g, hg⟩ := Submodule.mem_span_finset'.1 hb
    refine ⟨fun i => ⟨w (algebraMap A B (g i)), g i, rfl⟩, ?_⟩
    show ∑ i : s, w (algebraMap A B (g i)) * w i = w b
    rw [← hg, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul]
  have hfin : (Set.range w).Finite := (Set.finite_range f).subset hsub
  have : Finite w.range := by
    rw [← SetLike.coe_sort_coe, RingHom.coe_range]
    exact hfin.to_subtype
  exact Finite.of_equiv _ (RingHom.quotientKerEquivRange w).symm.toEquiv

/-- A set stable under right multiplication by an open subgroup is closed. -/
theorem isClosed_of_mul_mem {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (U : Subgroup P)
    (hU : IsOpen (U : Set P)) (T : Set P) (hT : ∀ σ ∈ T, ∀ s ∈ U, σ * s ∈ T) : IsClosed T := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun σ hσ => ?_)
  refine ⟨(fun s => σ * s) '' U, ?_, isOpenMap_mul_left σ _ hU, ⟨1, U.one_mem, mul_one σ⟩⟩
  rintro _ ⟨s, hs, rfl⟩ hsT
  apply hσ
  have := hT _ hsT _ (U.inv_mem hs)
  rwa [mul_inv_cancel_right] at this

end PtProGen

section PtPro

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- Restriction `π₁(U) → Gal(L/K)` to a normal finite level `L ≤ K_U`. -/
def resPt {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L] :
    Pi1 A K →* (L ≃ₐ[K] L) :=
  letI : Algebra L (maxUnram A K) := (IntermediateField.inclusion hLU).toAlgebra
  haveI : IsScalarTower K L (maxUnram A K) := IsScalarTower.of_algHom (IntermediateField.inclusion hLU)
  AlgEquiv.restrictNormalHom L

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

/-- One unramified finite Galois level containing a finite set `s ⊆ K_U` whose fixer lies in an open subgroup. -/
theorem exists_unramSet_fix (N : Subgroup (Pi1 A K)) (hN : IsOpen (N : Set (Pi1 A K)))
    (s : Finset (AlgebraicClosure K)) (hs : ∀ x ∈ s, x ∈ maxUnram A K) :
    ∃ L ∈ unramSet A K, IntermediateField.adjoin K (s : Set (AlgebraicClosure K)) ≤ L ∧
      ∀ σ : Pi1 A K, (∀ y : maxUnram A K, (y : AlgebraicClosure K) ∈ L → σ y = y) → σ ∈ N := by
  classical
  obtain ⟨E, hE, hEN⟩ :=
    (krullTopology_mem_nhds_one_iff K (maxUnram A K) N).mp (hN.mem_nhds N.one_mem)
  have hfg : E.FG := by
    apply IntermediateField.fg_of_fg_toSubalgebra
    apply Subalgebra.fg_of_fg_toSubmodule
    exact (Submodule.fg_iff_finiteDimensional _).mpr hE
  obtain ⟨t, htfin, hadj⟩ := IntermediateField.fg_def.mp hfg
  obtain ⟨L, hL, hle⟩ := exists_unramSet_of_finite A K
    (s ∪ htfin.toFinset.image (fun x : maxUnram A K => (x : AlgebraicClosure K))) (by
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact hs x hx
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
        exact y.2)
  refine ⟨L, hL, le_trans (IntermediateField.adjoin.mono K _ _ ?_) hle, fun σ hσ => ?_⟩
  · intro x hx
    exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hx))
  apply hEN
  have hgen : ∀ x ∈ t, σ x = x := by
    intro x hx
    apply hσ
    apply hle
    apply IntermediateField.subset_adjoin
    exact Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, htfin.mem_toFinset.mpr hx, rfl⟩))
  have hEfix : E ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    rw [← hadj, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro g hg
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, AlgEquiv.mul_apply, hgen x hx, ih (Subgroup.zpow_mem_zpowers σ _)]
    | pred n ih =>
      have hinv : σ⁻¹ x = x := by
        conv_lhs => rw [← hgen x hx]
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      rw [zpow_sub_one, AlgEquiv.mul_apply, hinv, ih (Subgroup.zpow_mem_zpowers σ _)]
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact (IntermediateField.mem_fixedField_iff _ _).mp (hEfix hx) σ (Subgroup.mem_zpowers σ)

variable {A K}

theorem le_maxUnram_of_mem {L : IntermediateField K (AlgebraicClosure K)} (hL : L ∈ unramSet A K) :
    L ≤ maxUnram A K := by
  unfold maxUnram
  exact le_iSup (f := fun L : unramSet A K => (L : IntermediateField K (AlgebraicClosure K))) ⟨L, hL⟩

end PtCovLevel

section KStar

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable {k0 : Type} [Field k0] [Fintype k0] [Algebra k0 K] {p e : ℕ} [Fact p.Prime] [CharP K p]

/-- The constants `x ∈ K_U` with `x ^ (p ^ (e * n)) = x` (`= x ^ (q ^ n)` for `q = #k0 = p ^ e`). -/
def kStar (_hq : Fintype.card k0 = p ^ e) (n : ℕ) : Subfield (maxUnram A K) :=
  (iterateFrobenius (maxUnram A K) p (e * n)).eqLocusField (RingHom.id _)

theorem mem_kStar (hq : Fintype.card k0 = p ^ e) (n : ℕ) (x : maxUnram A K) :
    x ∈ kStar A K hq n ↔ x ^ (Fintype.card k0 ^ n) = x := by
  rw [hq, ← pow_mul]
  exact Iff.rfl

theorem finite_kStar (hq : Fintype.card k0 = p ^ e) (n : ℕ) (hQ : 1 < p ^ (e * n)) :
    Finite (kStar A K hq n) := by
  have h : ((kStar A K hq n : Set (maxUnram A K))).Finite :=
    (finite_setOf_pow_eq (F := maxUnram A K) hQ).subset fun x hx => hx
  exact h.to_subtype

end KStar

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtLift =====
section

/-!
# S4-Lefschetz, L5c4a: the block count through `π₁(U)` (generic), block subgroup lemmas, open fixers

* `liftHom r hr π hker : G →* Gf` (`π` through a surjection `r` with `ker r ≤ ker π`), `liftHom_apply`;
* `card_fixed_blk_lift`: `card_fixed_blk` with `Γ`, `F`, `π` given upstairs (in `P`, e.g. `π₁(U)`), through
  `r : P →* G`: the count is `#{p ∈ π(Γ) | (p a)⁻¹ π(F) (p a) = γ}`;
* `mem_blkH_of_fix_iff` (`x ζ = ζ`: `x ∈ H_ω ↔ π x = 1`), `mem_blkH_of_ginv_iff` (`x ζ = g⁻¹ ζ`:
  `x ∈ H_ω ↔ π x = π g⁻¹`);
* `mem_fixRestrict_iff`, `isOpen_fixRestrict`, `resPt_eq_one_of_fix`: the fixer of a finite level `L ≤ K_U` is open
  and is `ker resPt`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section LiftHom

variable {P G Gf : Type} [Group P] [Group G] [Group Gf]

theorem eq_of_lift_eq (r : P →* G) (π : P →* Gf) (hker : ∀ σ, r σ = 1 → π σ = 1) {x y : P}
    (h : r x = r y) : π x = π y := by
  have h1 := hker (x⁻¹ * y) (by rw [map_mul, map_inv, h, inv_mul_cancel])
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1

end LiftHom

section PtLift

end PtLift

section BlkFix

end BlkFix

section FixRestrict

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
variable {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)

theorem mem_fixRestrict_iff (σ : Pi1 A K) : σ ∈ (IntermediateField.restrict hLU).fixingSubgroup ↔
    ∀ y : maxUnram A K, (y : AlgebraicClosure K) ∈ L → σ y = y := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    exact h y ((IntermediateField.mem_restrict hLU y).2 hy)
  · intro h y hy
    exact h y ((IntermediateField.mem_restrict hLU y).1 hy)

theorem isOpen_fixRestrict [FiniteDimensional K L] :
    IsOpen ((IntermediateField.restrict hLU).fixingSubgroup : Set (Pi1 A K)) := by
  haveI : FiniteDimensional K (IntermediateField.restrict hLU) :=
    LinearEquiv.finiteDimensional (IntermediateField.restrictAlgEquiv hLU).toLinearEquiv
  exact IntermediateField.fixingSubgroup_isOpen _

end FixRestrict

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

open GalCover CurveCoh

theorem conj_eq_iff_ptE {G : Type} [Group G] (X a γ : G) : a⁻¹ * X * a = γ ↔ X = a * γ * a⁻¹ := by
  constructor
  · rintro rfl
    group
  · rintro rfl
    group

section PtE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

variable {K}

/-- `Gal(L/E)` inside `Gal(L/K)`. -/
abbrev galLE {E L : IntermediateField K (AlgebraicClosure K)} (hEL : E ≤ L) : Subgroup (L ≃ₐ[K] L) :=
  (IntermediateField.restrict hEL).fixingSubgroup

/-- `FixedPoints.subalgebra`, elaborated over `CommRing`s. -/
abbrev fixSubG (R B : Type) [CommRing R] [CommRing B] [Algebra R B] {G : Type} [Group G] [MulSemiringAction G B]
    [SMulCommClass G R B] (H : Subgroup G) : Subalgebra R B :=
  FixedPoints.subalgebra R B H

section RFix

end RFix

section Hyp

end Hyp

end PtE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Euler =====
section

/-!
# S4-Lefschetz L1: Euler characteristic of traces for a three-term complex

Over a local ring, for a complex `K⁰ → K¹ → K²` of free finite modules with injective `d⁰` and free finite
cohomology `H¹ = ker d¹ / im d⁰`, `H² = coker d¹`, an endomorphism `(f⁰, f¹, f²)` of the complex satisfies
`Tr f⁰ - Tr f¹ + Tr f² = Tr(f | H²) - Tr(f | H¹)` (`euler3`). The tools: traces along a split short exact sequence
(`trace_split`), the splitting of `0 → Q → P → P ⧸ Q → 0` when `P ⧸ Q` is free (`trace_eq_restrict_add_quot`), and
freeness of such `Q` over a local ring (`sub_free_finite`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Lefschetz

open LinearMap (trace)

noncomputable section

section Intw

end Intw

section Split

end Split

section Quot

end Quot

section Euler

variable {R : Type*} [CommRing R] {K0 K1 K2 : Type*} [AddCommGroup K0] [Module R K0] [AddCommGroup K1] [Module R K1] [AddCommGroup K2] [Module R K2] (d0 : K0 →ₗ[R] K1) (d1 : K1 →ₗ[R] K2)

variable {d0 d1} {f1 : K1 →ₗ[R] K1} {f2 : K2 →ₗ[R] K2}

theorem mem_ker_f1 (h1 : ∀ x, f2 (d1 x) = d1 (f1 x)) : ∀ x ∈ LinearMap.ker d1, f1 x ∈ LinearMap.ker d1 :=
  fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← h1, hx, map_zero]

theorem mem_range_d1 (h1 : ∀ x, f2 (d1 x) = d1 (f1 x)) : ∀ y ∈ LinearMap.range d1, f2 y ∈ LinearMap.range d1 := by
  rintro y ⟨x, rfl⟩
  exact ⟨f1 x, (h1 x).symm⟩

end Euler

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockLef =====
section

/-!
# S4-Lefschetz, L3f1: the Euler characteristic of one fixed block

For a block `ω = [a]` of `Gf` fixed by `π(ψ^m) · γ` with `ψ^m = c0 g` (`c0 ∈ Γ`, `g ∈ H`, `π g = a γ⁻¹ a⁻¹`):
the alternating trace of `P_ω ∘ ρPC γ⁻¹ ∘ frobPC^m` on the total perfect complex equals `c^m - Tr(F | H¹_c)` of the
`G'`-cone with coefficients `coind_{H ∩ G'}^{G'} σH` (`block_euler`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh MonoidAlgebra Representation

section BlockEuler

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S] (I : S → Subgroup G) [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)] (a : Gf)

/-- The fixed-block condition from the block data. -/
theorem hfix_of_block {γ : Gf} {ψm c0 g : G} (hc0 : c0 ∈ Γ) (hψ : ψm = c0 * g) (hπg : π g = a * γ⁻¹ * a⁻¹) :
    π ψm * a * γ * a⁻¹ ∈ Γ.map π := by
  rw [hψ, map_mul, hπg]
  exact ⟨c0, hc0, by group⟩

end BlockEuler

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_LisseDuality_Amb =====
section

/-!
# S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group

For subgroups `Δ₁ ≤ G₁`, `Δ₂ ≤ G₂`, a continuous isomorphism `e : Δ₁ ≃ₜ* Δ₂` intertwining `ρ₁` and `ρ₂`
(`Intw`) and matching the boundary subgroups (`IntwI`), the cocycle and cohomology groups are transported:
`z1Tr : Z¹(Δ₁, ρ₁) ≃ Z¹(Δ₂, ρ₂)`, `h1Tr`, `z1cTr`, `h1cTr` and (with `infTr` on `Δ ⊓ I s`) `h2kTr` on the cone `H²`.
Used for the ambient change `G ⇝ K·Γ` in the disconnected case of lisse duality.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace CupDuality

open CurveCoh

noncomputable section

section Tr

variable {k : Type} [CommRing k] {G₁ G₂ : Type} [Group G₁] [Group G₂] [TopologicalSpace G₁]
  [TopologicalSpace G₂] {M : Type} [AddCommGroup M] [Module k M]
  {ρ₁ : Representation k G₁ M} {ρ₂ : Representation k G₂ M} {Δ₁ : Subgroup G₁} {Δ₂ : Subgroup G₂}

/-- `e` intertwines `ρ₁` and `ρ₂`. -/
def Intw (ρ₁ : Representation k G₁ M) (ρ₂ : Representation k G₂ M) (e : Δ₁ ≃ₜ* Δ₂) : Prop :=
  ∀ g : Δ₁, ρ₁ g = ρ₂ (e g)

variable {e : Δ₁ ≃ₜ* Δ₂}

theorem comp_symm_comp {X : Type} (c : Δ₂ → X) : (c ∘ e) ∘ e.symm = c :=
  funext fun g => by simp

theorem comp_comp_symm {X : Type} (c : Δ₁ → X) : (c ∘ e.symm) ∘ e = c :=
  funext fun g => by simp

/-! ## The compactly supported part -/

variable {S : Type} {I₁ : S → Subgroup G₁} {I₂ : S → Subgroup G₂}

/-- `e` matches the boundary subgroups. -/
def IntwI (I₁ : S → Subgroup G₁) (I₂ : S → Subgroup G₂) (e : Δ₁ ≃ₜ* Δ₂) : Prop :=
  ∀ (s : S) (g : Δ₁), (g : G₁) ∈ I₁ s ↔ ((e g : Δ₂) : G₂) ∈ I₂ s

/-! ## The boundary groups and the cone `H²` -/

end Tr

end

end CupDuality
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ShapFrob =====
section

/-!
# S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius

Setting of `Def_RP_CurveCoh_ShapiroCone`: `H = π₁(U) ≤ G = π₁(V)`, `Γ = π₁^geo(V)` normal, boundary data
`I`, `J`, `π`, `xT`. A Frobenius lift `ψ ∈ H` acts on the cone complex of `V` (with boundary data `τ`, `h`) and on the
cone complex of `U` (with `τ'`, `h'`).

* `FrobMatch`: the two sets of boundary data match: `π (τ' t) = τ (π t)` and
  `(h'_t x_{τ' t})⁻¹ (ψ⁻¹ x_t ψ h_{π t}) ∈ I (τ (π t))`;
* `resEvc_twistc` (cocycle level, exact equality) and `shapiroH1c_frob`:
  `shapiroH1c ∘ frobH1c(f_* M; ψ, τ, h) = frobH1c(M; ψ, τ', h') ∘ shapiroH1c`;
* `trace_pow_eq_of_comm`, `trace_frob_shapiro`: equal traces of all powers through `shapiroH1cEquiv`;
* `conjΓ_tr`, `h1cTr_frob`: the ambient transport `h1cTr` (along `e : Δ₁ ≃ₜ* Δ₂` restricting `E : G₁ ≃* G₂`)
  commutes with the Frobenius on `H¹_c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh Representation

/-! ## Traces through a linear equivalence -/

theorem conj_pow_end {k : Type} [CommRing k] {N₁ N₂ : Type} [AddCommGroup N₁] [Module k N₁] [AddCommGroup N₂]
    [Module k N₂] (e : N₁ ≃ₗ[k] N₂) (f : Module.End k N₁) (m : ℕ) : e.conj (f ^ m) = e.conj f ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    ext x
    simp [LinearEquiv.conj_apply]
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearEquiv.conj_comp]

/-! ## Shapiro and Frobenius -/

section Shap

end Shap

/-! ## Ambient transport commutes with Frobenius -/

section Amb

open CupDuality

end Amb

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

open GalCover CurveCoh

noncomputable section

section Spec

end Spec

section Match

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
variable {A' K' R0' : Type} [CommRing A'] [Field K'] [Algebra A' K'] [CommRing R0'] [Algebra R0' K']
  [Algebra R0' (maxUnram A' K')] [IsScalarTower R0' K' (maxUnram A' K')]
variable (r : Pi1 A' K' →* Pi1 A K)

/-- The image `r ψ'` of a Frobenius lift of the cover, as an element of `H = range r`. -/
def rangeElt (ψ' : Pi1 A' K') : r.range := ⟨r ψ', MonoidHom.mem_range.2 ⟨ψ', rfl⟩⟩

end Match

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_AmbSub =====
section

/-!
# S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`

The cone Shapiro isomorphism `shapiroH1cEquiv` needs `G = H·Γ`. For a cover `E` whose constant field is `𝔽_{q^d}`
this holds only inside the ambient subgroup `G' = H·Γ` (the degree-divisible-by-`d` part of `G`). Here every piece
of Shapiro data for `(G, Γ, H, I, J, π, x)` is moved to `(G', Γ ∩ G', H ∩ G', I ∩ G', J, π, x)` (all by definitional
unfolding: the coercions are literal), and `Γ ∩ H` computed inside `G'` is identified with `Γ ∩ H` by `eGeoT`.

* `inertiaLift_sub`, `dCover_sub`, `dDisj_sub`, `cosetReps_sub`, `hcov_sub` (`hcov'_of_le_sup`), `isOpen_sub`,
  `bdryCompat_sub`, `bdryCompat_geo_sub`, `frobMatch_sub`;
* `eGeoT : (Γ ∩ G') ∩ (H ∩ G') ≃ₜ* Γ ∩ H`, `EH : H ∩ G' ≃* H`, `intw_sub`, `intwI_sub`, `trace_geo_sub`;
* **`trace_shapiro_sub`**: `Tr(F^m | H¹_c(G'; Ind_H^{G'} σ)) = Tr(F^m | H¹_c(Γ ∩ H; σ))` for `G' = H·Γ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh Representation CupDuality

section AmbSub

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M] [Module k M] {Γ H G' : Subgroup G}

variable (H G') in
/-- `H ∩ G'` (inside `G'`) maps to `H`. -/
def downH : H.subgroupOf G' →* H where
  toFun x := ⟨((x : G') : G), x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `H → H ∩ G'`. -/
def upH (hH : H ≤ G') (x : H) : H.subgroupOf G' := ⟨⟨x, hH x.2⟩, x.2⟩

/-- `Γ → Γ ∩ G'`. -/
def liftΓ (hΓ : Γ ≤ G') (x : Γ) : geoU Γ G' := ⟨⟨x, hΓ x.2⟩, x.2⟩

/-- `Γ ∩ G' → Γ`. -/
def downΓ (y : geoU Γ G') : Γ := ⟨((y : G') : G), y.2⟩

/-! ## Shapiro data inside `G'` -/

theorem hcov'_of_le_sup [Γ.Normal] (hle : G' ≤ H ⊔ Γ) : ∀ x ∈ G', ∃ a ∈ H, ∃ b ∈ Γ, x = a * b := by
  intro x hx
  have h1 : x ∈ ((H ⊔ Γ : Subgroup G) : Set G) := hle hx
  rw [Subgroup.mul_normal H Γ] at h1
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.1 h1
  exact ⟨a, ha, b, hb, hab.symm⟩

theorem isOpen_sub (hHo : IsOpen (H : Set G)) : IsOpen ((H.subgroupOf G' : Subgroup G') : Set G') :=
  hHo.preimage continuous_subtype_val

section Top

end Top

end AmbSub

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_H2Sh =====
section

/-!
# S4-Lefschetz, L4i3: `H²_c` of an induced trivial module

For `G = H·Γ` with finitely many cosets (`R : CosetReps Γ H`) and `σ` the trivial representation of `H` on `k`,
`H²_c(Γ; Ind_H^G k) = (Ind_H^G k)_Γ ≃ k` by summing over the coset representatives, and every Frobenius
`frobH2c ψ χ` acts there as `χ`.

* `indH` (the indicator of `H`), `sumMap`, `coind_decomp`, `sumMap_rho`, `mk_eq_smul`;
* `h2ShEquiv : H2c (pushRep H σ) Γ ≃ₗ[k] k`, `frobH2c_ind : frobH2c (pushRep H σ) Γ ψ χ = χ • 1`;
* **`trace_frobH2c_ind`**: `Tr(frobH2c ψ χ ^ m | H²_c(Γ; Ind_H^G k)) = χ ^ m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh Representation

section H2Sh

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {Γ H : Subgroup G} (σ : Representation k H k) (hσ : ∀ h : H, σ h = 1)

open Classical in
/-- The indicator function of `H`, an element of `Ind_H^G k`. -/
def indH : coindV H.subtype σ :=
  ⟨fun x => if x ∈ H then 1 else 0, by
    rw [mem_coindV]
    intro g x
    rw [hσ]
    show (if (g : G) * x ∈ H then (1 : k) else 0) = if x ∈ H then 1 else 0
    simp only [H.mul_mem_cancel_left g.2]⟩

end H2Sh

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_H1Les =====
section

/-!
# S4-Lefschetz, L3e2d1: `H¹_c` with constant coefficients is finite free

* `free_finite_of_les`: in an exact `0 → H₀ → B → C → P → 0` with `B` finite, `B / H₀` free and `P` finite free,
  `C` is finite free (`C ≅ B / H₀ × P`: the sequence splits since `P` is projective).
* `free_H1c_triv`: `H¹_c(Γ, {I_s}; Λ)` is finite free when `H¹_par` is (`0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0`).
* `free_curveH1c`: for a curve `U/𝔽_q` with full constant field, `H¹_c(Ū, ℤ/l^n)` is finite free (CP4a's
  `free_curveH1par` with Core B discharged by `CoreB.coreBHyp_proved`, as in `CP4.lefschetz_point_count`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent CurveCoh Kummer GalCover

section Les

variable {R : Type*} [CommRing R]

/-- In an exact `0 → H₀ → B → C → P → 0` with `B` finite, `B / H₀` free and `P` finite free, `C` is finite free. -/
theorem free_finite_of_les {H0 B C P : Type*} [AddCommGroup H0] [Module R H0] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup P] [Module R P]
    (i : H0 →ₗ[R] B) (d : B →ₗ[R] C) (π : C →ₗ[R] P)
    (hid : Function.Exact i d) (hdπ : Function.Exact d π) (hπ : Function.Surjective π)
    (hBf : Module.Finite R B) (hQ : Module.Free R (B ⧸ LinearMap.range i))
    (hP : Module.Free R P ∧ Module.Finite R P) :
    Module.Free R C ∧ Module.Finite R C := by
  obtain ⟨_, _⟩ := hP
  have hker : LinearMap.ker d = LinearMap.range i := LinearMap.exact_iff.mp hid
  have hker' : LinearMap.ker π = LinearMap.range d := LinearMap.exact_iff.mp hdπ
  let dq : (B ⧸ LinearMap.range i) →ₗ[R] C := (LinearMap.range i).liftQ d hker.ge
  have hdq : Function.Injective dq := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot' _ _ hker.symm
  have hex : Function.Exact dq π := by
    rw [LinearMap.exact_iff, Submodule.range_liftQ, hker']
  obtain ⟨l, hl⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let e := (hex.splitSurjectiveEquiv hdq ⟨l, hl⟩).1
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩

end Les

section Pair

end Pair

section Curve

end Curve

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Red =====
section

/-!
# S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)

`Λ' = Λ/(t)` is encoded as a `Λ`-algebra with `algebraMap` onto, `t ↦ 0` and kernel `t Λ`. A `Λ`-linear `f : V → V'`
onto a `Λ'`-module with kernel in `t V` induces `Λ' ⊗ V ≃ V'` (`redEquiv`), which intertwines base changes of maps
compatible with the reductions (`redEquiv_comm`); Hattori–Stallings traces then reduce (`hs_red_of`). For
`A = Λ[Gf]`: coefficientwise reduction `redA` (onto, kernel `t A`) and the induced map on cocycles
`redZ1 : Z¹(Δ; Λ[Gf]) → Z¹(Δ; Λ'[Gf])`, onto with kernel `t Z¹` under `H2All` (`redZ1_surjective`, `redZ1_ker`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra TensorProduct

noncomputable section

section BC

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] (hsurj : Function.Surjective (algebraMap Λ Λ')) {V V' : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [Module Λ' V'] [IsScalarTower Λ Λ' V']

include hsurj in
/-- Every element of `Λ' ⊗ V` is `1 ⊗ x` (`algebraMap` onto). -/
theorem exists_one_tmul_of_surj (u : Λ' ⊗[Λ] V) : ∃ x : V, u = 1 ⊗ₜ x := by
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨0, (tmul_zero _ _).symm⟩
  | tmul r v =>
    obtain ⟨a, rfl⟩ := hsurj r
    exact ⟨a • v, by rw [← smul_tmul, Algebra.algebraMap_eq_smul_one]⟩
  | add u v hu hv =>
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨y, rfl⟩ := hv
    exact ⟨x + y, (tmul_add _ _ _).symm⟩

end BC

section RedA

variable (Λ Λ' : Type) [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] (Gf : Type) [Group Gf]

/-- Coefficientwise reduction `Λ[Gf] → Λ'[Gf]`. -/
def redA : MonoidAlgebra Λ Gf →ₗ[Λ] MonoidAlgebra Λ' Gf :=
  (mapAlgHom Gf (Algebra.ofId Λ Λ')).toLinearMap

end RedA

section RedZ1

end RedZ1

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockPt =====
section

/-!
# S4-Lefschetz, L3f2b: one fixed block counts the points of its cover

For a block `[a]` of `Gf` fixed by `π(φ⁻¹^m) · γ`, with block data `c0 ∈ π₁^geo`, `g = c0⁻¹ φ⁻¹^m`, a cover `E` with
`#k'_E = q^m`, a Frobenius lift `σ` of `E` with `thetaE σ = g⁻¹` and `range thetaE ∩ π₁^geo = ker π ∩ π₁^geo`:
`Σ_i (-1)^i Tr(P_[a] ∘ ρPC γ⁻¹ ∘ frobPC^m | PC^i) = #(R_E →ₐ[k'_E] k'_E)` (`block_count`).
Route: `block_euler` in the ambient `G' = range thetaE ⊔ π₁^geo`, `frobH1c_sub_true` (the block Frobenius is the
canonical one of `thetaE σ⁻¹`), and `lefschetz_cover` at `m = 1`, `L = k'_E`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh PerfectCx Representation
open scoped Pointwise

section BlockPt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p]

/-- Bookkeeping for `block_count` (no rewriting inside the large goal). -/
theorem sub_eq_of_tr {R : Type} [CommRing R] {c T T1 T2 H c' : R} (h1 : T = T1) (hcv : T2 - T1 = H) (h2 : T2 = c')
    (hc : c' = c) : c - T = H := by
  rw [h1, ← hc, ← h2]
  exact hcv

end BlockPt

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ZFin1 =====
section

/-!
# S4-Lefschetz, L6z (1): finiteness of cocycle modules, the group-theoretic part

* `HomLC D A`: locally constant homomorphisms `D → A`.
* `z1_eq_of_reps`: a cocycle on `Δ` is determined by its values on `Δ ∩ ker π` and on representatives of `π(Δ)`.
* `finite_Z1_regRep`: `Z¹(Δ, Λ[Gf])` is finite once `Hom_lc(Δ ∩ ker π, Λ)` is (`Λ`, `Gf` finite).
* `finite_Z1_inertia`: from a residue hypothesis (`Ldet`), every `Z¹(Γ ⊓ I_s, Λ[Gf])` is finite.
* `finite_Z1_triv`: `Z¹(Γ, Λ)` (trivial action) is finite once `H¹_c(Γ, {I_s}; Λ)` and all `Z¹(Γ ⊓ I_s, Λ)` are.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx

section Gen

variable {Λ : Type} [CommRing Λ] {G : Type} [Group G] [TopologicalSpace G]
  {A : Type} [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A)

/-- A cocycle on `Δ` is determined by its values on `Δ ∩ ker π` and on representatives of `π(Δ)`. -/
theorem z1_eq_of_reps {Gf : Type} [Group Gf] (π : G →* Gf) (Δ : Subgroup G) (R : Gf → Δ)
    (hR : ∀ g : Δ, π (R (π g) : G) = π g) (c1 c2 : Z1 ρ Δ)
    (hK : ∀ g : Δ, π g = 1 → (c1 : Δ → A) g = (c2 : Δ → A) g)
    (hRc : ∀ y, (c1 : Δ → A) (R y) = (c2 : Δ → A) (R y)) : c1 = c2 := by
  refine Subtype.ext (funext fun g => ?_)
  obtain ⟨r, hr⟩ : ∃ r, r = R (π g) := ⟨_, rfl⟩
  have hg : g = r * (r⁻¹ * g) := by group
  have hh : π ((r⁻¹ * g : Δ) : G) = 1 := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hr, hR g, inv_mul_cancel]
  have e1 := ((mem_Z1 _ _ _).1 c1.2).2 r (r⁻¹ * g)
  have e2 := ((mem_Z1 _ _ _).1 c2.2).2 r (r⁻¹ * g)
  rw [← hg] at e1 e2
  rw [e1, e2, hK _ hh, hr, hRc]

end Gen

section Triv

end Triv

end

end Lefschetz
end RamanujanPetersson


end


