-- Prove2me | Definitions.hex_a8.hex_00.Def_RPLib_FX_EtArithB3_005
-- name    : RPLib_FX_EtArithB3_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:59:45.854365+00:00
-- url     : https://prove2.me/theorems/a80036fc-3df9-56e6-bf7f-53248189a83e
-- title:
--   Arithmetic monodromy along closed immersions: i_* on pi_1, Frobenius, pull-back of F_V, library file 005
-- statement:
--   File 005 of the library for arithmetic monodromy along closed immersions (the map i_* on pi_1, Frobenius elements, pull-back of F_V): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
--   * `S4.Def_RP_EtArith_B3_Frob`: S4-EtArith-B3 (b) FROB and the geometric part
--   * `S4.Def_RP_EtArith_B3_PullA`: S4-EtArith-B3 (c), step PullA: the fibre representation of `i^* F_V` is `ρ ∘ resL ∘ i_*`
--   * `S4.Def_RP_EtArith_B3_PullB`: S4-EtArith-B3 (c), step PullB: `i^* F_V(Y, ρ) ≅ F_V(Y', ρ' )` with `piRep ρ' = piRep ρ ∘ i_*`
--   * `S4.Def_RP_EtArith_B3_Cont`: S4-EtArith-B3 (a), step Cont: `i_* : π₁(C) → π₁(A)` is continuous
--
--   **Formalization note.** One file of a library formalizing arithmetic monodromy along a closed immersion $i\colon \operatorname{Spec} B \to \operatorname{Spec} A$ of normal noetherian domains ($B = A/P$ with $A_P$ a discrete valuation ring): a ring map $w\colon O_A \to O_B$ between the integral closures of $A$ and $B$ in their maximal unramified extensions extending $A \to B$ (`IsPullPt w`, existence `exists_pullPt`, via separability and unramifiedness of residue extensions), the induced homomorphism `iStar w hw : Pi1 B L →* Pi1 A K` onto the decomposition group of `ker w` (`iStar_spec`, `continuous_iStar`), the transport of Frobenius elements (`isFrobAt_iStar`, `isFrobPt_iStar`) and the pull-back of the lisse sheaf $F_V(\rho)$ along $i$ (`pull_FV_iso`: $i^* F_V(\rho) \cong F_V(\rho_2)$ with monodromy $\rho \circ i_*$). It builds on the Galois cover, étale fundamental group and étale sheaf libraries (`RPLib_FX_EtP1_*`, `RPLib_FX_EtPBC_*`, `RPLib_FX_EtArithB1_*`, ...). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 1, Exposé V (decomposition and inertia groups, functoriality of the fundamental group); P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1; SGA 4, Exposé VIII (pull-back of étale sheaves); J. Neukirch, Algebraic Number Theory, Chapter I, §9 (Hilbert ramification theory)

import Mathlib
import Definitions.hex_c7.hex_8f.Def_RPLib_FX_EtArithB3_001
import Definitions.hex_03.hex_de.Def_RPLib_FX_EtArithB3_002
import Definitions.hex_ab.hex_80.Def_RPLib_FX_EtArithB3_003
import Definitions.hex_13.hex_eb.Def_RPLib_FX_EtArithB3_004

/-!
# Arithmetic monodromy along closed immersions (i_* on pi_1, Frobenius, pull-back of F_V), library file 005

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
* `S4.Def_RP_EtArith_B3_Frob`: S4-EtArith-B3 (b) FROB and the geometric part
* `S4.Def_RP_EtArith_B3_PullA`: S4-EtArith-B3 (c), step PullA: the fibre representation of `i^* F_V` is `ρ ∘ resL ∘ i_*`
* `S4.Def_RP_EtArith_B3_PullB`: S4-EtArith-B3 (c), step PullB: `i^* F_V(Y, ρ) ≅ F_V(Y', ρ' )` with `piRep ρ' = piRep ρ ∘ i_*`
* `S4.Def_RP_EtArith_B3_Cont`: S4-EtArith-B3 (a), step Cont: `i_* : π₁(C) → π₁(A)` is continuous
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

/-- **`π₁(B)` preserves the image of `w`**: `σ • w b` is a root of `minpoly A b`, which splits in `O_A`. -/
theorem smul_mem_range (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w) (σ : Pi1 B L)
    (b : proChart A K A) : σ • w b ∈ w.range := by
  have hb : IsIntegral A (b : maxUnram A K) := b.2
  refine mem_range_of_splits (splits_minpoly b) ((minpoly.monic hb).map _) w ?_
  let φ : proChart B L B →+* proChart B L B := MulSemiringAction.toRingHom (Pi1 B L) (proChart B L B) σ
  have hφ : φ.comp (algebraMap B (proChart B L B)) = algebraMap B (proChart B L B) :=
    RingHom.ext fun c => smul_algebraMap_B σ c
  have h1 : ((minpoly A (b : maxUnram A K)).map (algebraMap A B)).eval₂ (algebraMap B (proChart B L B))
      (w b) = 0 := by
    rw [eval_map_w w hw, aeval_minpoly_O, map_zero]
  have h2 := hom_eval₂ ((minpoly A (b : maxUnram A K)).map (algebraMap A B)) (algebraMap B (proChart B L B)) φ (w b)
  rw [hφ, h1, map_zero] at h2
  rw [eval_map, eval₂_map]
  have h3 : w.comp (algebraMap A (proChart A K A)) = (algebraMap B (proChart B L B)).comp (algebraMap A B) :=
    RingHom.ext fun a => hw a
  rw [h3, ← eval₂_map]
  exact h2.symm

/-- `σ ∈ π₁(B)` on the subring `range w`. -/
def rangeAut (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w) (σ : Pi1 B L) :
    w.range ≃+* w.range where
  toFun y := ⟨σ • (y : proChart B L B), by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 y.2
    rw [← hb]
    exact smul_mem_range w hw σ b⟩
  invFun y := ⟨σ⁻¹ • (y : proChart B L B), by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 y.2
    rw [← hb]
    exact smul_mem_range w hw σ⁻¹ b⟩
  left_inv y := Subtype.ext (inv_smul_smul σ _)
  right_inv y := Subtype.ext (smul_inv_smul σ _)
  map_mul' x y := Subtype.ext (smul_mul' σ (x : proChart B L B) y)
  map_add' x y := Subtype.ext (smul_add σ (x : proChart B L B) y)

/-- The automorphism of `O_A ⧸ ker w` induced by `σ ∈ π₁(B)`. -/
def resAut (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w) (σ : Pi1 B L) :
    (proChart A K A ⧸ RingHom.ker w) ≃ₐ[A ⧸ (RingHom.ker w).under A] (proChart A K A ⧸ RingHom.ker w) :=
  AlgEquiv.ofRingEquiv (f := ((RingHom.quotientKerEquivRange w).trans (rangeAut w hw σ)).trans
    (RingHom.quotientKerEquivRange w).symm) (fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
      apply Subtype.ext
      show σ • ((RingHom.quotientKerEquivRange w (Ideal.Quotient.mk _ (algebraMap A (proChart A K A) a)) :
          w.range) : proChart B L B) = _
      rw [quotientKerEquivRange_mk, hw, smul_algebraMap_B, ← hw]
      rfl)

theorem resAut_mk (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w) (σ : Pi1 B L)
    (b : proChart A K A) :
    ((RingHom.quotientKerEquivRange w (resAut w hw σ (Ideal.Quotient.mk _ b)) : w.range) : proChart B L B) =
      σ • w b := by
  show ((RingHom.quotientKerEquivRange w ((RingHom.quotientKerEquivRange w).symm
    (rangeAut w hw σ (RingHom.quotientKerEquivRange w (Ideal.Quotient.mk _ b)))) : w.range) : proChart B L B) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- **Lift**: `σ ∈ π₁(B)` lifts to `δ` in the decomposition group of `ker w`, `w ∘ δ = σ ∘ w`. -/
theorem exists_lift (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w) (σ : Pi1 B L) :
    ∃ δ : Pi1 A K, δ • RingHom.ker w = RingHom.ker w ∧ ∀ b, w (δ • b) = σ • w b := by
  haveI : (RingHom.ker w).IsPrime := RingHom.ker_isPrime w
  obtain ⟨δ, hδ, h⟩ := exists_stab (RingHom.ker w) (resAut w hw σ)
  refine ⟨δ, hδ, fun b => ?_⟩
  have h1 := congrArg (fun z => ((RingHom.quotientKerEquivRange w z : w.range) : proChart B L B)) (h b)
  rw [quotientKerEquivRange_mk, resAut_mk] at h1
  exact h1

variable (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

/-- The underlying map of `i_*`. -/
def iStarFun (σ : Pi1 B L) : Pi1 A K := (exists_lift w hw σ).choose

theorem iStarFun_spec (σ : Pi1 B L) (b : proChart A K A) : w (iStarFun w hw σ • b) = σ • w b :=
  (exists_lift w hw σ).choose_spec.2 b

/-- **`i_* : π₁(C) → π₁(A)`** through the point `w` (decomposition group of `ker w`). -/
def iStar : Pi1 B L →* Pi1 A K where
  toFun := iStarFun w hw
  map_one' := lift_unique w (iStarFun_spec w hw 1) (fun b => by rw [one_smul, one_smul])
  map_mul' σ τ := lift_unique w (iStarFun_spec w hw (σ * τ)) (fun b => by
    rw [mul_smul, iStarFun_spec, iStarFun_spec, mul_smul])

theorem iStar_spec (σ : Pi1 B L) (b : proChart A K A) : w (iStar w hw σ • b) = σ • w b :=
  iStarFun_spec w hw σ b

end Act

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_Frob =====
section

/-!
# S4-EtArith-B3 (b) FROB and the geometric part

`B` a quotient of `A` (`algebraMap A B` onto), `w : O_A → O_B` with `IsPullPt w`, `i_* = iStar w hw`.
* **`isFrobAt_iStar`**: a Frobenius `F` at `M' ⊂ O_B` over `m ⊂ B` goes to the Frobenius at `w⁻¹ M'` over
  `m ∩ A` (`#(A/(m ∩ A)) = #(B/m)`, `card_quot_comap`);
* **`isConj_iStar_of_isFrobAt`**: every Frobenius of `π₁(A)` at a prime over `m ∩ A` is conjugate to `i_* F`;
* `isFrobPt_iStar`: the same for `Lefschetz.IsFrobPt` (points `u : B → Ω` pull back to `u ∘ (A → B)`);
* **`iStar_mem_pi1geo`**: `i_*(π₁geo(C)) ⊆ π₁geo(A)` (`q = p^e`, `e > 0`, `char K = p`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1 Lefschetz

section Frob

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B] [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

theorem isFrobPt_iStar {Ω : Type} [Field Ω] (Fr : Ω →+* Ω) (u : B →+* Ω) {F : Pi1 B L}
    (hF : IsFrobPt B L Fr u F) : IsFrobPt A K Fr (u.comp (algebraMap A B)) (iStar w hw F) :=
  isFrobPt_iStar' w hw Fr u (iStar_spec w hw F) hF

end Frob

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_PullA =====
section

/-!
# S4-EtArith-B3 (c), step PullA: the fibre representation of `i^* F_V` is `ρ ∘ resL ∘ i_*`

`i = iSp : Spec B → Spec A` for `A → B` (in use: the closed immersion of a curve), `w` a pro-chart point
(`IsPullPt w`), `i_* = iStar w hw`, `F_V = FV (coverOf A K L1 hL1) Λ ρ`.
* `jL`, `gamB`: `O_{L1} → O_A → O_B → K_U(B) → κ(η_B)^sep`; `lB = Spec gamB` lifts the geometric point
  `sB = η̄_B ≫ i` of `Spec A` to the cover (`hlB`);
* `actOfL_galSpec`: `σ ∈ Gal(η_B)` acts on the lift through `resL (i_* (genToPi1 σ))` (cf. GalGen's `galFV_gen`);
* `pullConj`, `fibRep_conj`: generic conjugation lemmas for `pullStalkIso` (all heavy data abstracted, so kernel
  checks stay cheap); `ePullE_conj`, `ePullE_fib`: the same for `F_V` with the stalk isomorphism `E` abstracted;
* the stalk isomorphism is `pullStalkIso ≪≫ stalkFVAt sB lB hlB : (i^* F_V)_{η̄_B} ≅ (F_V)_{sB} ≅ V`;
* **`ePull_fibRep`**: it sends `fibRep (i^* F_V) g` to `piRep ρ (i_* g)` for all `g ∈ π₁(B)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec
  RamanujanPetersson.EtSheaves.EssSurj RamanujanPetersson.EtLpsi RamanujanPetersson.EtArithB1 GalCover
  RamanujanPetersson.CurveCoh RamanujanPetersson.EtPi1

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Gen

end Gen

section PullA

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] [CommRing B] [IsDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [IsIntegrallyClosed B] [Algebra A B]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)
  (L1 : IntermediateField K (AlgebraicClosure K)) (hL1 : L1 ∈ unramSet A K)

include hw in
theorem gamB_smul (σ : Gal (genPt B)) (b : (coverOf A K L1 hL1).B) :
    gamB w L1 hL1 (rh (coverOf A K L1 hL1) (resL A K L1 hL1 (iStar w hw (genToPi1 B L σ))) b) =
      σ (gamB w L1 hL1 b) := by
  have hj : jL L1 hL1 (rh (coverOf A K L1 hL1) (resL A K L1 hL1 (iStar w hw (genToPi1 B L σ))) b) =
      iStar w hw (genToPi1 B L σ) • jL L1 hL1 b :=
    Subtype.ext (resL_spec A K L1 hL1 _ ((show integralClosure A L1 from b) : L1))
  show genEmb B L ((w (jL L1 hL1 _) : maxUnram B L)) = σ (genEmb B L ((w (jL L1 hL1 b) : maxUnram B L)))
  rw [hj, iStar_spec]
  exact genEmb_genToPi1 B L σ _

/-- **`σ ∈ Gal(η_B)` moves the lift `lB` by `resL (i_* σ)`.** -/
theorem actOfL_galSpec (σ : Gal (genPt B)) :
    actOfL sB (lB w L1 hL1) (hlB w hw L1 hL1) (galSpec (genPt B) σ) (galSpec_sB σ) =
      resL A K L1 hL1 (iStar w hw (genToPi1 B L σ)) := by
  refine (actOfL_eq_iff _ _ _ _ _ _).2 ?_
  change Spec.map (CommRingCat.ofHom (σ : SeparableClosure (genField B) →+* SeparableClosure (genField B))) ≫
      Spec.map (CommRingCat.ofHom (gamB w L1 hL1)) =
    Spec.map (CommRingCat.ofHom (gamB w L1 hL1)) ≫
      Spec.map (CommRingCat.ofHom (rh (coverOf A K L1 hL1) (resL A K L1 hL1 (iStar w hw (genToPi1 B L σ)))))
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun b => ?_))
  exact (gamB_smul w hw L1 hL1 σ b).symm

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]
  (ρ : Representation Λ (coverOf A K L1 hL1).G V)

/-- `fibRep_conj` for `F_V` with the stalk isomorphism `E` at `sB` abstracted. -/
theorem ePullE_fib (E : ((sB (A := A) (B := B)).stalkF Λ).obj (FV (coverOf A K L1 hL1) Λ ρ) ≅ ModuleCat.of Λ V)
    (hE : ∀ (σ : Gal (genPt B)) (u : V), ((((geomPtAt (genPt B)).map (iSp (A := A) (B := B))).stalkAut Λ (galSpec (genPt B) σ)
      (map_aut (iSp (A := A) (B := B)) (geomPtAt (genPt B)) (galSpec_comp (genPt B) σ))).app (FV (coverOf A K L1 hL1) Λ ρ)).hom (E.inv.hom u) =
        E.inv.hom (piRep L1 hL1 Λ ρ (iStar w hw (genToPi1 B L σ)) u))
    (hlis : IsLisse Λ ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ))) (g : Pi1 B L) (v : stalk Λ ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ)) (genPt B)) :
    ((pullStalkIso (iSp (A := A) (B := B)) Λ (geomPtAt (genPt B))).app (FV (coverOf A K L1 hL1) Λ ρ) ≪≫ E).hom.hom (fibRep B L ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ)) hlis g v) =
      piRep L1 hL1 Λ ρ (iStar w hw g) (((pullStalkIso (iSp (A := A) (B := B)) Λ (geomPtAt (genPt B))).app (FV (coverOf A K L1 hL1) Λ ρ) ≪≫ E).hom.hom v) :=
  fibRep_conj Λ (FV (coverOf A K L1 hL1) Λ ρ) hlis ((pullStalkIso (iSp (A := A) (B := B)) Λ (geomPtAt (genPt B))).app (FV (coverOf A K L1 hL1) Λ ρ) ≪≫ E) (fun g x => piRep L1 hL1 Λ ρ (iStar w hw g) x)
    (fun σ y => ePullE_conj L1 hL1 Λ ρ σ E _ (hE σ) y) g v

theorem hSF_sB (σ : Gal (genPt B)) (u : V) :
    (((sB (A := A) (B := B)).stalkAut Λ (galSpec (genPt B) σ) (galSpec_sB σ)).app (FV (coverOf A K L1 hL1) Λ ρ)).hom ((stalkFVAt Λ ρ sB (lB w L1 hL1) (hlB w hw L1 hL1)).inv.hom u) =
      (stalkFVAt Λ ρ sB (lB w L1 hL1) (hlB w hw L1 hL1)).inv.hom (ρ (resL A K L1 hL1 (iStar w hw (genToPi1 B L σ))) u) := by
  have h := stalkAut_stalkFVAt Λ ρ sB (lB w L1 hL1) (hlB w hw L1 hL1) (galSpec (genPt B) σ) (galSpec_sB σ) u
  rw [actOfL_galSpec w hw L1 hL1 σ] at h
  exact h

theorem hSF_map (σ : Gal (genPt B)) (u : V) :
    ((((geomPtAt (genPt B)).map (iSp (A := A) (B := B))).stalkAut Λ (galSpec (genPt B) σ)
      (map_aut (iSp (A := A) (B := B)) (geomPtAt (genPt B)) (galSpec_comp (genPt B) σ))).app (FV (coverOf A K L1 hL1) Λ ρ)).hom
        ((stalkFVAt Λ ρ sB (lB w L1 hL1) (hlB w hw L1 hL1)).inv.hom u) = (stalkFVAt Λ ρ sB (lB w L1 hL1) (hlB w hw L1 hL1)).inv.hom (ρ (resL A K L1 hL1 (iStar w hw (genToPi1 B L σ))) u) :=
  hSF_sB w hw L1 hL1 Λ ρ σ u

/-- The `hE` hypothesis of `ePullE_conj` for `E = stalkFVAt` at the lift `lB`. -/
theorem hSF (σ : Gal (genPt B)) (u : V) :
    ((((geomPtAt (genPt B)).map (iSp (A := A) (B := B))).stalkAut Λ (galSpec (genPt B) σ)
      (map_aut (iSp (A := A) (B := B)) (geomPtAt (genPt B)) (galSpec_comp (genPt B) σ))).app (FV (coverOf A K L1 hL1) Λ ρ)).hom
        ((stalkFVAt Λ ρ sB (lB w L1 hL1) (hlB w hw L1 hL1)).inv.hom u) = (stalkFVAt Λ ρ sB (lB w L1 hL1) (hlB w hw L1 hL1)).inv.hom (piRep L1 hL1 Λ ρ (iStar w hw (genToPi1 B L σ)) u) := by
  rw [piRep_eq]
  exact hSF_map w hw L1 hL1 Λ ρ σ u

end PullA

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_PullB =====
section

/-!
# S4-EtArith-B3 (c), step PullB: `i^* F_V(Y, ρ) ≅ F_V(Y', ρ' )` with `piRep ρ' = piRep ρ ∘ i_*`

* `conjRep e ρ`: a representation transported along a linear equivalence `e`;
* `FVMap_congr`, `fvIsoOfEquiv`: `F_V ≅ F_W` for an equivariant linear equivalence `V ≃ W` (FVFull's `FVMap`);
* **`pull_FV_iso`** (B3 (c), FVRes pullIso along `i`): for `F_V = FV (coverOf A K L1 hL1) Λ ρ` with `V` finite,
  `i^* F_V ≅ FV (coverOf B L L2 hL2) Λ ρ2` for a finite unramified Galois `L2/L` and a representation `ρ2` on the
  SAME `V` with `piRep ρ2 = piRep ρ ∘ i_*` (EssSurj on `B`, transported along `PullA.ePull`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec
  RamanujanPetersson.EtSheaves.EssSurj RamanujanPetersson.EtLpsi GalCover
open RamanujanPetersson.CurveCoh (proChart)

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Conj

end Conj

section Iso

end Iso

section ToLE

end ToLE

section Pull

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] [CommRing B] [IsDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [IsIntegrallyClosed B] [IsNoetherianRing B] [Algebra A B]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)
  (L1 : IntermediateField K (AlgebraicClosure K)) (hL1 : L1 ∈ unramSet A K)
  (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V] [Module.Finite Λ V]
  (ρ : Representation Λ (coverOf A K L1 hL1).G V)

/-- `exists_pull_stalk_equiv` with the stalk isomorphism `E` at `sB` abstracted (keeps kernel checks cheap). -/
theorem exists_equiv_of_E (E : ((sB (A := A) (B := B)).stalkF Λ).obj (FV (coverOf A K L1 hL1) Λ ρ) ≅ ModuleCat.of Λ V)
    (hE : ∀ (σ : Gal (genPt B)) (u : V), ((((geomPtAt (genPt B)).map (iSp (A := A) (B := B))).stalkAut Λ (galSpec (genPt B) σ)
      (map_aut (iSp (A := A) (B := B)) (geomPtAt (genPt B)) (galSpec_comp (genPt B) σ))).app (FV (coverOf A K L1 hL1) Λ ρ)).hom (E.inv.hom u) =
        E.inv.hom (piRep L1 hL1 Λ ρ (iStar w hw (genToPi1 B L σ)) u))
    (hlis : IsLisse Λ ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ))) :
    ∃ e : stalk Λ ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ)) (genPt B) ≃ₗ[Λ] V,
      ∀ g y, e (fibRep B L ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ)) hlis g y) = piRep L1 hL1 Λ ρ (iStar w hw g) (e y) :=
  ⟨((pullStalkIso (iSp (A := A) (B := B)) Λ (geomPtAt (genPt B))).app (FV (coverOf A K L1 hL1) Λ ρ) ≪≫ E).toLinearEquiv,
    toLE_conj ((pullStalkIso (iSp (A := A) (B := B)) Λ (geomPtAt (genPt B))).app (FV (coverOf A K L1 hL1) Λ ρ) ≪≫ E) (fun g (y : stalk Λ ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ)) (genPt B)) => fibRep B L ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ)) hlis g y)
      (fun g x => piRep L1 hL1 Λ ρ (iStar w hw g) x) (ePullE_fib w hw L1 hL1 Λ ρ E hE hlis)⟩

/-- **`(i^* F_V)_{η̄_B} ≃ V`, intertwining `fibRep (i^* F_V)` with `piRep ρ ∘ i_*`.** -/
theorem exists_pull_stalk_equiv (hlis : IsLisse Λ ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ))) :
    ∃ e : stalk Λ ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ)) (genPt B) ≃ₗ[Λ] V,
      ∀ g y, e (fibRep B L ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ)) hlis g y) = piRep L1 hL1 Λ ρ (iStar w hw g) (e y) :=
  exists_equiv_of_E w hw L1 hL1 Λ ρ (stalkFVAt Λ ρ sB (lB w L1 hL1) (hlB w hw L1 hL1)) (hSF w hw L1 hL1 Λ ρ) hlis

/-- **`i^* F_V(Y, ρ) ≅ F_V(Y', ρ2)` with `piRep ρ2 = piRep ρ ∘ i_*`** (B3 (c), pullback of `F_V` along `i`). -/
theorem pull_FV_iso :
    ∃ (L2 : IntermediateField L (AlgebraicClosure L)) (hL2 : L2 ∈ unramSet B L)
      (ρ2 : Representation Λ (coverOf B L L2 hL2).G V),
      (∀ g, piRep L2 hL2 Λ ρ2 g = piRep L1 hL1 Λ ρ (iStar w hw g)) ∧
      Nonempty (((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ)) ≅ FV (coverOf B L L2 hL2) Λ ρ2) := by
  have hlis : IsLisse Λ ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ)) := (isLisse_FV Λ ρ).pull _
  obtain ⟨L2, hL2, ρ2', hpi, ⟨eF⟩⟩ := essSurj B L _ hlis
  haveI : Module.Finite Λ (stalk Λ ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ)) (genPt B)) := hlis.finite_stalkF _
  obtain ⟨e, he⟩ := exists_pull_stalk_equiv w hw L1 hL1 Λ ρ hlis
  have hc : ∀ g, e.toLinearMap ∘ₗ ρ2' g = conjRep e ρ2' g ∘ₗ e.toLinearMap := fun g => by
    ext v
    simp [conjRep_apply]
  refine ⟨L2, hL2, conjRep e ρ2', fun g => ?_, ⟨eF ≪≫ fvIsoOfEquiv L2 hL2 Λ ρ2' (conjRep e ρ2') e hc⟩⟩
  ext v
  rw [piRep_eq L2 hL2 Λ (conjRep e ρ2'), conjRep_apply, ← piRep_eq L2 hL2 Λ ρ2', hpi, he,
    LinearEquiv.apply_symm_apply]

end Pull

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_Cont =====
section

/-!
# S4-EtArith-B3 (a), step Cont: `i_* : π₁(C) → π₁(A)` is continuous

* `exists_open_res_eq_one`: for a finite unramified Galois level `L₀ ⊆ K_U` an open subgroup `V ⊆ π₁(B)` has
  `i_* σ|_{L₀} = 1` for `σ ∈ V` (witnesses `y_g` with `g • y_g - y_g ∉ Q₀` for `g ≠ 1`, `Q₀ = ker w ∩ O_{L₀}`,
  exist because the inertia at `Q₀` is trivial);
* `fixes_of_finiteDimensional`: hence for `E ⊆ K_U` finite over `K` some open `V` has `i_* V ⊆ Fix(E)`;
* **`continuous_iStar`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1 Lefschetz
open scoped Topology

section Cont

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B] [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

/-- At a finite unramified Galois level `L₀ ≤ K_U`, `i_* σ` restricts to `1` on `L₀` for `σ` in an open subgroup. -/
theorem exists_open_res_eq_one {L₀ : IntermediateField K (AlgebraicClosure K)} [IsGalois K L₀]
    (hL : L₀ ∈ unramSet A K) (hLU : L₀ ≤ maxUnram A K) :
    ∃ V : Subgroup (Pi1 B L), IsOpen (V : Set (Pi1 B L)) ∧ ∀ σ ∈ V, resPt A K hLU (iStar w hw σ) = 1 := by
  classical
  haveI : FiniteDimensional K L₀ := hL.1
  haveI : (RingHom.ker w).IsPrime := RingHom.ker_isPrime w
  let Q₀ : Ideal (integralClosure A L₀) := (RingHom.ker w).comap (jPt A K hLU)
  haveI hQ₀ : Q₀.IsPrime := Ideal.comap_isPrime _ _
  have hin := hL.2.2 Q₀ hQ₀
  have hy : ∀ g : L₀ ≃ₐ[K] L₀, g ≠ 1 → ∃ y : integralClosure A L₀, g • y - y ∉ Q₀ := by
    intro g hg
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have hg' : g ∈ Q₀.inertia (L₀ ≃ₐ[K] L₀) := hcon
    rw [hin, Subgroup.mem_bot] at hg'
    exact hg hg'
  choose! y hy' using hy
  let V : Subgroup (Pi1 B L) :=
    ⨅ g : L₀ ≃ₐ[K] L₀, fixElt B L ((w (jPt A K hLU (y g)) : proChart B L B) : maxUnram B L)
  refine ⟨V, ?_, fun σ hσ => ?_⟩
  · show IsOpen ((⨅ g : L₀ ≃ₐ[K] L₀, fixElt B L ((w (jPt A K hLU (y g)) : proChart B L B) : maxUnram B L) :
      Subgroup (Pi1 B L)) : Set (Pi1 B L))
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun g => fixElt_isOpen B L _
  · by_contra hne
    have hσg := (Subgroup.mem_iInf.1 hσ) (resPt A K hLU (iStar w hw σ))
    apply hy' _ hne
    show jPt A K hLU (resPt A K hLU (iStar w hw σ) • y (resPt A K hLU (iStar w hw σ)) -
      y (resPt A K hLU (iStar w hw σ))) ∈ RingHom.ker w
    rw [map_sub, jPt_smul, RingHom.mem_ker, map_sub, iStar_spec, sub_eq_zero]
    exact Subtype.ext hσg

end Cont

end RamanujanPetersson.EtArithB3

end

end


