-- Prove2me | Definitions.hex_c0.hex_f5.Def_RPLib_FX_RkF_012
-- name    : RPLib_FX_RkF_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:45:19.673595+00:00
-- url     : https://prove2.me/theorems/c0f558e2-40b6-5921-8216-f4f07ef71f61
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 012
-- statement:
--   File 012 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
--   * `S4.Def_RP_EtArith_B3_EmbW`: S4-EtArith-B3 (E), step EmbW: existence of a pro-chart point `w`
--   * `S4.Def_RP_FibBound_B_Dec`: S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_8f.hex_df.Def_RPLib_FX_RkF_002
import Definitions.hex_14.hex_ed.Def_RPLib_FX_RkF_004
import Definitions.hex_d1.hex_90.Def_RPLib_FX_RkF_005
import Definitions.hex_9b.hex_75.Def_RPLib_FX_RkF_006
import Definitions.hex_c8.hex_e1.Def_RPLib_FX_RkF_007

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 012

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
* `S4.Def_RP_EtArith_B3_EmbW`: S4-EtArith-B3 (E), step EmbW: existence of a pro-chart point `w`
* `S4.Def_RP_FibBound_B_Dec`: S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B3_EmbU =====
section

/-!
# S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified

`L0 ∈ unramSet A K`, `ψ0 : integralClosure A L0 → L̄` compatible with `A → B → L` (`hψ0`).
`Lpsi ψ0 = L(ψ0(O_{L0}))`:
* `normal_Lpsi` (roots of `minpoly A y` lie in `range ψ0`), `isSeparable_Lpsi` (SepT, needs the
  Dedekind localization `Rp` of `A` at `P = ker (A → B)`), `finiteDimensional_Lpsi` (`A` noetherian);
* `psiL`, `psiB`: `ψ0` into `Lpsi ψ0` and into `integralClosure B (Lpsi ψ0)`;
* **`isUnramifiedSub_Lpsi`**: inertia of `Gal(Lpsi/L)` is trivial (lift to `Gal(L0/K)`, which lands in
  an inertia group of `L0`, trivial);
* **`mem_unramSet_Lpsi`**: `Lpsi ψ0 ∈ unramSet B L`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson

section EmbU

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [Field L] [Algebra B L] [Algebra A B]
  (L0 : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L0] [IsGalois K L0]

variable (ψ0 : integralClosure A L0 →+* AlgebraicClosure L)
  (hψ0 : ∀ a, ψ0 (algebraMap A _ a) =
    algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)))

include hψ0

/-- `ψ0` into `integralClosure B (Lpsi ψ0)`. -/
def psiB : integralClosure A L0 →+* integralClosure B (Lpsi L0 ψ0) where
  toFun y := ⟨psiL L0 ψ0 y,
    (isIntegral_algHom_iff (valB L0 ψ0) fun _ _ h => Subtype.val_injective h).1
      (isIntegral_psi L0 ψ0 hψ0 y)⟩
  map_one' := Subtype.ext (map_one (psiL L0 ψ0))
  map_mul' x y := Subtype.ext (map_mul (psiL L0 ψ0) x y)
  map_zero' := Subtype.ext (map_zero (psiL L0 ψ0))
  map_add' x y := Subtype.ext (map_add (psiL L0 ψ0) x y)

theorem aeval_psiL (y : integralClosure A L0) :
    aeval (psiL L0 ψ0 y) ((minpoly A (y : L0)).map ((algebraMap B L).comp (algebraMap A B))) = 0 := by
  have h1 : (Lpsi L0 ψ0).val
      (aeval (psiL L0 ψ0 y) ((minpoly A (y : L0)).map ((algebraMap B L).comp (algebraMap A B)))) = 0 := by
    rw [← Polynomial.aeval_algHom_apply]
    exact aeval_psi_minpoly L0 ψ0 hψ0 y
  exact (map_eq_zero_iff _ (Lpsi L0 ψ0).val.toRingHom.injective).1 h1

/-- `Gal(Lpsi/L)` preserves `range psiL`. -/
theorem galAut_mem_range (τ : Lpsi L0 ψ0 ≃ₐ[L] Lpsi L0 ψ0) (y : integralClosure A L0) :
    τ (psiL L0 ψ0 y) ∈ (psiL L0 ψ0).range := by
  have h0 : aeval (τ (psiL L0 ψ0 y))
      ((minpoly A (y : L0)).map ((algebraMap B L).comp (algebraMap A B))) = 0 := by
    have h := Polynomial.aeval_algHom_apply τ.toAlgHom (psiL L0 ψ0 y)
      ((minpoly A (y : L0)).map ((algebraMap B L).comp (algebraMap A B)))
    rw [aeval_psiL L0 ψ0 hψ0, map_zero] at h
    exact h
  have h1 : aeval ((Lpsi L0 ψ0).val (τ (psiL L0 ψ0 y)))
      ((minpoly A (y : L0)).map ((algebraMap B L).comp (algebraMap A B))) = 0 := by
    rw [Polynomial.aeval_algHom_apply, h0, map_zero]
  obtain ⟨y', hy'⟩ := mem_range_of_aeval L0 ψ0 hψ0 y h1
  exact ⟨y', Subtype.ext hy'⟩

/-- **Unramified**: every inertia group of `Gal(Lpsi/L)` on `integralClosure B (Lpsi ψ0)` is trivial. -/
theorem isUnramifiedSub_Lpsi (hU : IsUnramifiedSub A K L0) : IsUnramifiedSub B L (Lpsi L0 ψ0) := by
  intro N hN
  rw [eq_bot_iff]
  intro τ hτ
  rw [Subgroup.mem_bot]
  haveI : IsFractionRing (integralClosure A L0) L0 :=
    integralClosure.isFractionRing_of_finite_extension K L0
  haveI := IsGaloisGroup.of_isFractionRing (L0 ≃ₐ[K] L0) A (integralClosure A L0) K L0
  have hA : ∀ a, τ.toRingEquiv (psiL L0 ψ0 (algebraMap A _ a)) = psiL L0 ψ0 (algebraMap A _ a) := by
    intro a
    have e : psiL L0 ψ0 (algebraMap A _ a) =
        algebraMap L (Lpsi L0 ψ0) (algebraMap B L (algebraMap A B a)) := Subtype.ext (hψ0 a)
    show τ (psiL L0 ψ0 (algebraMap A _ a)) = _
    rw [e, AlgEquiv.commutes]
  obtain ⟨g, hg⟩ := exists_lift_fin (A := A) (L0 ≃ₐ[K] L0) (psiL L0 ψ0) τ.toRingEquiv
    (fun y => galAut_mem_range L0 ψ0 hψ0 τ y) (fun y => galAut_mem_range L0 ψ0 hψ0 τ.symm y) hA
  have hg1 : g = 1 := by
    haveI : (N.comap (psiB L0 ψ0 hψ0)).IsPrime := Ideal.comap_isPrime _ _
    have hI := hU (N.comap (psiB L0 ψ0 hψ0)) inferInstance
    have hgI : g ∈ (N.comap (psiB L0 ψ0 hψ0)).inertia (L0 ≃ₐ[K] L0) := by
      refine AddSubgroup.mem_inertia.mpr fun y => ?_
      show psiB L0 ψ0 hψ0 (g • y - y) ∈ N
      have e : psiB L0 ψ0 hψ0 (g • y) = τ • psiB L0 ψ0 hψ0 y := Subtype.ext (hg y)
      rw [map_sub, e]
      exact AddSubgroup.mem_inertia.mp hτ _
    rw [hI] at hgI
    exact Subgroup.mem_bot.mp hgI
  have hfix : ∀ y, τ (psiL L0 ψ0 y) = psiL L0 ψ0 y := fun y => by
    have h := hg y
    rw [hg1, one_smul] at h
    exact h.symm
  have hext : (τ : Lpsi L0 ψ0 →ₐ[L] Lpsi L0 ψ0) = AlgHom.id L (Lpsi L0 ψ0) :=
    IntermediateField.adjoin_algHom_ext L (s := Set.range ψ0) fun x hx => by
      obtain ⟨y, rfl⟩ := hx
      exact hfix y
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hext x

end EmbU

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_EmbW =====
section

/-!
# S4-EtArith-B3 (E), step EmbW: existence of a pro-chart point `w`

`A → B` onto with kernel `P`, `A` a noetherian normal domain, `A_P` a DVR (consumers: `P = (f)` in
`k'[T₁, T₂]`).
* `exists_psi`: a ring map `ψ : O_A → L̄` compatible with `A → B → L` (a prime `Q₁` of `O_A` over `P`,
  then `IsAlgClosed.lift` of the integral `B`-domain `O_A ⧸ Q₁`);
* `psi_mem_maxUnram`: `ψ(O_A) ⊆ L_U = maxUnram B L` (each `x` lies in a finite level `L0`, and
  `L(ψ(O_{L0})) ∈ unramSet B L` by EmbU);
* `wOf`, **`exists_pullPt`**: a ring map `w : O_A → O_B` with `IsPullPt w` (the input of Act/Cont/Frob).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1

section EmbW

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
  [Algebra A B]

variable (P : Ideal A) [P.IsPrime] (hP : ∀ a, a ∈ P ↔ algebraMap A B a = 0)
  (Rp : Subalgebra A K) [IsLocalization P.primeCompl Rp] [IsLocalRing Rp] [IsDedekindDomain Rp]

/-- The point `w : O_A → O_B` from `ψ`. -/
def wOf (ψ : proChart A K A →+* AlgebraicClosure L)
    (hψ : ∀ a, ψ (algebraMap A _ a) =
      algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)))
    (hU : ∀ x, ψ x ∈ maxUnram B L) : proChart A K A →+* proChart B L B where
  toFun x := ⟨⟨ψ x, hU x⟩,
    (isIntegral_algHom_iff (valMU (B := B) (L := L)) fun _ _ h => Subtype.val_injective h).1
      (isIntegral_psi_O ψ hψ x)⟩
  map_one' := Subtype.ext (Subtype.ext (map_one ψ))
  map_mul' x y := Subtype.ext (Subtype.ext (map_mul ψ x y))
  map_zero' := Subtype.ext (Subtype.ext (map_zero ψ))
  map_add' x y := Subtype.ext (Subtype.ext (map_add ψ x y))

theorem isPullPt_wOf (ψ : proChart A K A →+* AlgebraicClosure L)
    (hψ : ∀ a, ψ (algebraMap A _ a) =
      algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)))
    (hU : ∀ x, ψ x ∈ maxUnram B L) : IsPullPt (wOf ψ hψ hU) := fun a =>
  Subtype.ext (Subtype.ext ((hψ a).trans (IsScalarTower.algebraMap_apply B L (AlgebraicClosure L) _).symm))

end EmbW

section Exists

end Exists

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_FibBound_B_Dec =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group

* **`stabilizer_eq_top_of_irreducible`** (general; `S/R` finite flat with Galois group `G`, `Q` maximal over
  maximal `p`): if `θ ∈ S` is a root mod `Q` of `F̄ = F mod p`, `F̄` irreducible and `|G| ≤ deg F`, then
  `Stab(Q) = G` (`|Stab| = e·f ≥ f ≥ deg F̄ ≥ |G|`).
* **`stabilizer_eq_top_S`**: the instance for `S = integralClosure Rp L0` (SepL setting), with `θ` from
  `integralClosure A L0` and `F ∈ A[T]`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson.EtArithB3
open scoped Pointwise

section General

end General

/-! Shortcut instances: elaborating `MulAction.stabilizer (L0 ≃ₐ[K] L0) Q` for
`Q : Ideal (integralClosure Rp L0)` can time out in typeclass search; the four instances below give the
search a direct path and are defeq to the ones it would find. -/
section Shortcut

end Shortcut

section Instance

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

variable [FiniteDimensional K L0] [IsGalois K L0] [IsDedekindDomain Rp]

/-- **`Stab(Q) = Gal(L0/K)`** for `S = integralClosure Rp L0`, from an irreducible residue polynomial. -/
theorem stabilizer_eq_top_S (p : Ideal Rp) [p.IsMaximal] (Q : Ideal (integralClosure Rp L0)) [Q.IsMaximal]
    [Q.LiesOver p] (F : A[X]) (hF : F.Monic) (hdeg : Module.finrank K L0 ≤ F.natDegree)
    (θ : integralClosure A L0) (hθ : aeval θ F = 0)
    (hirr : Irreducible ((F.map (algebraMap A Rp)).map (Ideal.Quotient.mk p))) :
    MulAction.stabilizer (L0 ≃ₐ[K] L0) Q = ⊤ := by
  have : Module.Finite Rp (integralClosure Rp L0) :=
    IsIntegralClosure.finite Rp K L0 (integralClosure Rp L0)
  have : FaithfulSMul Rp (integralClosure Rp L0) :=
    (faithfulSMul_iff_algebraMap_injective Rp _).2 (algebraMap_S_injective L0 Rp)
  have : Module.IsTorsionFree Rp (integralClosure Rp L0) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_S_injective L0 Rp)
  have := isGaloisGroup_S L0 Rp
  refine stabilizer_eq_top_of_irreducible (L0 ≃ₐ[K] L0) p Q (F.map (algebraMap A Rp)) (hF.map _) ?_
    (iO L0 Rp θ) ?_ hirr
  · rw [hF.natDegree_map, IsGalois.card_aut_eq_finrank]
    exact hdeg
  · rw [← mk_aeval_map L0 Rp p Q (iO L0 Rp θ) (F.map (algebraMap A Rp)), ← iO_aeval, hθ, map_zero, map_zero]

end Instance

end RamanujanPetersson.FibBoundB

end

end


