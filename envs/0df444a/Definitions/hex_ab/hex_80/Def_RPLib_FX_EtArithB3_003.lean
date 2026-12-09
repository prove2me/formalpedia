-- Prove2me | Definitions.hex_ab.hex_80.Def_RPLib_FX_EtArithB3_003
-- name    : RPLib_FX_EtArithB3_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:57:30.979155+00:00
-- url     : https://prove2.me/theorems/ab801565-c41a-5b0f-811e-4a14720dc2d9
-- title:
--   Arithmetic monodromy along closed immersions: i_* on pi_1, Frobenius, pull-back of F_V, library file 003
-- statement:
--   File 003 of the library for arithmetic monodromy along closed immersions (the map i_* on pi_1, Frobenius elements, pull-back of F_V): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
--   * `S4.Def_RP_EtArith_B3_SepD`: S4-EtArith-B3 (E), step SepD: trivial inertia gives Galois residue extensions
--   * `S4.Def_RP_EtArith_B3_SepL`: S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization
--
--   **Formalization note.** One file of a library formalizing arithmetic monodromy along a closed immersion $i\colon \operatorname{Spec} B \to \operatorname{Spec} A$ of normal noetherian domains ($B = A/P$ with $A_P$ a discrete valuation ring): a ring map $w\colon O_A \to O_B$ between the integral closures of $A$ and $B$ in their maximal unramified extensions extending $A \to B$ (`IsPullPt w`, existence `exists_pullPt`, via separability and unramifiedness of residue extensions), the induced homomorphism `iStar w hw : Pi1 B L →* Pi1 A K` onto the decomposition group of `ker w` (`iStar_spec`, `continuous_iStar`), the transport of Frobenius elements (`isFrobAt_iStar`, `isFrobPt_iStar`) and the pull-back of the lisse sheaf $F_V(\rho)$ along $i$ (`pull_FV_iso`: $i^* F_V(\rho) \cong F_V(\rho_2)$ with monodromy $\rho \circ i_*$). It builds on the Galois cover, étale fundamental group and étale sheaf libraries (`RPLib_FX_EtP1_*`, `RPLib_FX_EtPBC_*`, `RPLib_FX_EtArithB1_*`, ...). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 1, Exposé V (decomposition and inertia groups, functoriality of the fundamental group); P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1; SGA 4, Exposé VIII (pull-back of étale sheaves); J. Neukirch, Algebraic Number Theory, Chapter I, §9 (Hilbert ramification theory)

import Mathlib
import Definitions.hex_de.hex_f5.Def_RPLib_FX_EtArithB1_003

/-!
# Arithmetic monodromy along closed immersions (i_* on pi_1, Frobenius, pull-back of F_V), library file 003

Declarations of the formalization of arithmetic monodromy along a closed immersion Spec B → Spec A of
normal noetherian domains (B = A/P, A_P a discrete valuation ring): a point w : O_A → O_B of the
pro-charts over A → B (IsPullPt, exists_pullPt), the induced continuous map iStar w hw : Pi1 B L →* Pi1 A K
onto the decomposition group of ker w (iStar_spec, continuous_iStar), the transport of Frobenius elements
(isFrobAt_iStar, isFrobPt_iStar) and the pull-back of the lisse sheaf F_V along i (pull_FV_iso), re-hosted
declaration by declaration from the library modules below, on top of the Galois cover, étale fundamental
group and étale sheaf libraries RPLib_FX_EtP1_*, RPLib_FX_EtPBC* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
* `S4.Def_RP_EtArith_B3_SepD`: S4-EtArith-B3 (E), step SepD: trivial inertia gives Galois residue extensions
* `S4.Def_RP_EtArith_B3_SepL`: S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B3_Act =====
section

/-!
# S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart

`A` a normal domain (the chart of `A^2`), `K = Frac A`, `B` an `A`-algebra (the curve `C = Spec B ⊂ Spec A`),
`L = Frac B`, `O_A = proChart A K A`, `O_B = proChart B L B`, and `w : O_A → O_B` a ring map restricting to
`A → B` (`IsPullPt w`).
* `splits_minpoly`: `minpoly A b` splits in `O_A`; hence **`smul_mem_range`**: `σ • w b ∈ range w` for `σ ∈ π₁(B)`;
* `resAut w hw σ`: the induced automorphism of `O_A ⧸ ker w` over `A ⧸ (ker w).under A`;
* `exists_stab`: `Stab(Q) ↠ Aut((O_A ⧸ Q)/(A ⧸ Q ∩ A))` (profinite Mathlib theorem; local copy of CP4a's lemma);
* `exists_lift`, `lift_unique`: some unique `δ ∈ π₁(A)` has `w (δ • b) = σ • w b` (trivial inertia);
* **`iStar w hw : π₁(B) →* π₁(A)`** with `iStar_spec` and `iStar_smul_ker` (it lands in the decomposition group).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1

section Act

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B]

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]

/-- `O_A` is `π₁(A)`-invariant over `A` (copy of `CP4a.isInvariant_proChart` at `R0 = A`). -/
theorem isInvariant_O : Algebra.IsInvariant A (proChart A K A) (Pi1 A K) := by
  refine ⟨fun b hb => ?_⟩
  have hfix : ∀ σ : Pi1 A K, σ (b : maxUnram A K) = b := fun σ => congrArg Subtype.val (hb σ)
  obtain ⟨k, hk⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := K) (K := maxUnram A K) (b : maxUnram A K)).2 hfix
  have hint : IsIntegral A k := by
    have hb' : IsIntegral A (b : maxUnram A K) := b.2
    rw [← hk] at hb'
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K (maxUnram A K))
      (algebraMap K (maxUnram A K)).injective).1 hb'
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨a, Subtype.ext ?_⟩
  show algebraMap A (maxUnram A K) a = b
  rw [IsScalarTower.algebraMap_apply A K (maxUnram A K), ha]
  exact hk

/-- The decomposition group of `Q` surjects onto `Aut((O_A ⧸ Q)/(A ⧸ Q ∩ A))` (local copy of
`CP4a.exists_stab_of_algEquiv` at `R0 = A`, to keep the import chain short). -/
theorem exists_stab (Q : Ideal (proChart A K A)) [Q.IsPrime]
    (σ' : (proChart A K A ⧸ Q) ≃ₐ[A ⧸ Q.under A] (proChart A K A ⧸ Q)) :
    ∃ δ : Pi1 A K, δ • Q = Q ∧ ∀ b, Ideal.Quotient.mk Q (δ • b) = σ' (Ideal.Quotient.mk Q b) := by
  letI : TopologicalSpace (proChart A K A) := ⊥
  haveI : DiscreteTopology (proChart A K A) := ⟨rfl⟩
  haveI : ContinuousSMul (Pi1 A K) (proChart A K A) := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun x => ?_
    refine Subgroup.isOpen_mono (H₁ := fixElt A K (x : maxUnram A K)) (fun σ hσ => ?_) (fixElt_isOpen A K _)
    exact Subtype.ext hσ
  haveI := isInvariant_O (A := A) (K := K)
  obtain ⟨⟨δ, hδ⟩, hδσ⟩ :=
    Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Pi1 A K) (Q.under A) Q σ'
  refine ⟨δ, hδ, fun b => ?_⟩
  rw [← hδσ]
  rfl

end Act

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_SepD =====
section

/-!
# S4-EtArith-B3 (E), step SepD: trivial inertia gives Galois residue extensions

`S/R` a finite flat extension of domains with a finite Galois group `G` (`IsGaloisGroup G R S`), `Q ⊂ S`
maximal over `p ⊂ R`. No perfectness of the residue fields is assumed.
* `card_stabilizer_eq_mul`: `|Stab(Q)| = e · f` (Mathlib's fundamental identity and orbit–stabilizer);
* `card_stabilizer_eq_card_aut`: if the inertia group of `Q` is trivial, `|Stab(Q)| = |Aut((S/Q)/(R/p))|`;
* **`isGalois_quot_of_inertia_eq_bot`**: then `(S/Q)/(R/p)` is Galois (`|Aut| = e f ≥ f ≥ |Aut|`), in particular
  separable. This is the input that the residue extension of an unramified cover along a curve is separable.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArithB3

open Ideal
open scoped Pointwise

section SepD

variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
  [Module.Finite R S] [Module.Flat R S] (G : Type) [Group G] [Finite G] [MulSemiringAction G S]
  [IsGaloisGroup G R S]

/-- `|Stab(Q)| = e · f` for a prime `Q` over `p`. -/
theorem card_stabilizer_eq_mul (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p] :
    Nat.card (MulAction.stabilizer G Q) = p.ramificationIdxIn S * p.inertiaDegIn S := by
  have h1 := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p S G
  have h2 : (p.primesOver S).ncard * Nat.card (MulAction.stabilizer G Q) = Nat.card G := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver R S G p Q]
    simpa using Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G Q)
  have h0 : 0 < (p.primesOver S).ncard := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, zero_mul] at h2
    exact (Nat.card_pos (α := G)).ne' h2.symm
  exact Nat.eq_of_mul_eq_mul_left h0 (h2.trans h1.symm)

/-- With trivial inertia, `|Stab(Q)| = |Aut((S/Q)/(R/p))|`. -/
theorem card_stabilizer_eq_card_aut (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p]
    (hI : Q.inertia G = ⊥) :
    Nat.card (MulAction.stabilizer G Q) = Nat.card ((S ⧸ Q) ≃ₐ[R ⧸ p] (S ⧸ Q)) := by
  have hbot : Q.inertia (MulAction.stabilizer G Q) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    have hg' : (g : G) ∈ Q.inertia G := hg
    rw [hI, Subgroup.mem_bot] at hg'
    exact Subtype.ext hg'
  have h4 : Nat.card (Q.inertia (MulAction.stabilizer G Q)) = 1 := by
    rw [hbot]
    exact Subgroup.card_bot
  have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Q.inertia (MulAction.stabilizer G Q))
  rw [h4, mul_one] at h3
  rw [h3]
  exact Nat.card_congr (Ideal.Quotient.stabilizerQuotientInertiaEquiv G p Q).toEquiv

attribute [local instance] Ideal.Quotient.field in
/-- **Trivial inertia ⟹ Galois residue extension** (no perfectness assumption). -/
theorem isGalois_quot_of_inertia_eq_bot [FaithfulSMul R S] (p : Ideal R) [p.IsMaximal] (Q : Ideal S)
    [Q.IsMaximal] [Q.LiesOver p] [Module.Finite (R ⧸ p) (S ⧸ Q)] (hI : Q.inertia G = ⊥) :
    IsGalois (R ⧸ p) (S ⧸ Q) := by
  classical
  have hf : Module.finrank (R ⧸ p) (S ⧸ Q) = p.inertiaDegIn S := by
    rw [inertiaDegIn_eq_inertiaDeg p Q G, inertiaDeg_eq_of_isMaximal p Q]
  have he : p.ramificationIdxIn S ≠ 0 := ramificationIdxIn_ne_zero G
  have hle : Module.finrank (R ⧸ p) (S ⧸ Q) ≤ Nat.card ((S ⧸ Q) ≃ₐ[R ⧸ p] (S ⧸ Q)) := by
    rw [← card_stabilizer_eq_card_aut G p Q hI, card_stabilizer_eq_mul G p Q, hf]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)
  have hge : Nat.card ((S ⧸ Q) ≃ₐ[R ⧸ p] (S ⧸ Q)) ≤ Module.finrank (R ⧸ p) (S ⧸ Q) := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  exact IsGalois.of_card_aut_eq_finrank _ _ (le_antisymm hge hle)

end SepD

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_SepL =====
section

/-!
# S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization

`L0` a finite Galois subextension of `K̄/K` unramified over `A` (`IsUnramifiedSub A K L0`), `Rp` a
Dedekind subring of `K` containing `A` (in use: the localization of `A` at a height-one prime).
* `iO`: the inclusion `integralClosure A L0 → integralClosure Rp L0`, `Gal(L0/K)`-equivariant;
* `inertia_S_eq_bot`: every inertia group of `Gal(L0/K)` on `integralClosure Rp L0` is trivial;
* `isGaloisGroup_S`: `Gal(L0/K)` is a Galois group of `integralClosure Rp L0` over `Rp`;
* **`isGalois_quot_S`**: for `Q` maximal over a maximal `p ⊂ Rp`, the residue extension is Galois
  (SepD: finite flat with trivial inertia);
* `exists_sep_poly`: a lift `G' ∈ Rp[X]` of a separable residue polynomial with `G'(s) ∈ Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson
open scoped Pointwise

section SepL

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

instance isScalarTower_A_Rp_L0 : IsScalarTower A Rp L0 :=
  IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A K L0 a]
    rfl

/-- The inclusion of integral closures `integralClosure A L0 → integralClosure Rp L0`. -/
def iO : integralClosure A L0 →+* integralClosure Rp L0 where
  toFun x := ⟨(x : L0), IsIntegral.tower_top (A := Rp) x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coe_iO (x : integralClosure A L0) : ((iO L0 Rp x : integralClosure Rp L0) : L0) = x := rfl

theorem iO_smul (σ : L0 ≃ₐ[K] L0) (x : integralClosure A L0) : iO L0 Rp (σ • x) = σ • iO L0 Rp x :=
  rfl

theorem iO_algebraMap (a : A) :
    iO L0 Rp (algebraMap A (integralClosure A L0) a) =
      algebraMap Rp (integralClosure Rp L0) (algebraMap A Rp a) := by
  apply Subtype.ext
  rw [coe_iO]
  change algebraMap A L0 a = algebraMap Rp L0 (algebraMap A Rp a)
  exact IsScalarTower.algebraMap_apply A Rp L0 a

/-- Inertia groups on `integralClosure Rp L0` are trivial when `L0` is unramified over `A`. -/
theorem inertia_S_eq_bot (hU : IsUnramifiedSub A K L0) (Q : Ideal (integralClosure Rp L0))
    [Q.IsPrime] : Q.inertia (L0 ≃ₐ[K] L0) = ⊥ := by
  have hQ0 := hU (Q.comap (iO L0 Rp)) (Ideal.comap_isPrime _ _)
  rw [eq_bot_iff]
  intro σ hσ
  rw [← hQ0]
  refine AddSubgroup.mem_inertia.mpr fun x => ?_
  show iO L0 Rp (σ • x - x) ∈ Q
  rw [map_sub, iO_smul]
  exact AddSubgroup.mem_inertia.mp hσ _

end SepL

end RamanujanPetersson.EtArithB3

end

end


