-- Prove2me | Definitions.hex_b5.hex_e5.Def_RPLib_FX_EtArithB1_005
-- name    : RPLib_FX_EtArithB1_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:51:09.97696+00:00
-- url     : https://prove2.me/theorems/b5e5c8dc-2c33-56a5-9dae-70db1d3d3a43
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 005
-- statement:
--   File 005 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_EtArith_P_StkIso`: S4-EtArith-P, part Pa4: functoriality of the stalk maps along `σ`; `stalkTr` is an iso for iso squares
--   * `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
--   * `S4.Def_RP_EtArith_B1_GalTr`: S4-EtArith-B1 (8) FrobW, step F1: `Gal(Ω/K)` acts transitively on the primes of `integralClosure A Ω` over a prime
--   * `S4.Def_RP_EtArith_B1_GenTw`: S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--   * `S4.Def_RP_EtArith_B1_SpTwB`: S4-EtArith-B1 (8) FrobW, step F2b-4b: specialization intertwines the stalk transport with `Φ_η`
--   * `S4.Def_RP_EtArith_B1_KLink`: S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`
--   * `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
--   * `S4.Def_RP_EtArith_B1_ExtF`: S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`
--   * `S4.Def_RP_Lefschetz_PtTorsor`: S4-Lefschetz, L5a: points of an unramified Galois cover form a torsor
--   * `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
--   * `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_de.hex_f5.Def_RPLib_FX_EtArithB1_003
import Definitions.hex_62.hex_66.Def_RPLib_FX_EtArithB1_004

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 005

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_EtArith_P_StkIso`: S4-EtArith-P, part Pa4: functoriality of the stalk maps along `σ`; `stalkTr` is an iso for iso squares
* `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
* `S4.Def_RP_EtArith_B1_GalTr`: S4-EtArith-B1 (8) FrobW, step F1: `Gal(Ω/K)` acts transitively on the primes of `integralClosure A Ω` over a prime
* `S4.Def_RP_EtArith_B1_GenTw`: S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist
* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
* `S4.Def_RP_EtArith_B1_SpTwB`: S4-EtArith-B1 (8) FrobW, step F2b-4b: specialization intertwines the stalk transport with `Φ_η`
* `S4.Def_RP_EtArith_B1_KLink`: S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`
* `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
* `S4.Def_RP_EtArith_B1_ExtF`: S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`
* `S4.Def_RP_Lefschetz_PtTorsor`: S4-Lefschetz, L5a: points of an unramified Galois cover form a torsor
* `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
* `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_ResFld =====
section

/-!
# S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure

`B = integralClosure A Ω` for a field `Ω`, `𝔓` a prime of `B`, and `κ` an algebraically closed field with
`A → κ` onto and kernel `𝔓 ∩ A` (the geometric point of a closed point with algebraically closed residue field).
* `algebraMap_quot_surjective`: `A → B ⧸ 𝔓` is onto; `quotEquiv : κ ≃ₐ[A] B ⧸ 𝔓`.
* `galB_sub_mem`: an automorphism preserving `𝔓` acts trivially modulo `𝔓` (decomposition = inertia).
* `genLift P hκ hker w̄ : P.Ring →ₐ[A] Ω`: the lift of a `κ`-point of a standard etale algebra (C1 + C2a), with
  `genLift_fixed` (fixed by the decomposition group of `𝔓`) and `genLift_unique`.
* `exists_prime_over`: lying over for `A ⊆ Ω`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]

variable {κ : Type u} [Field κ] [Algebra A κ]

/-- HEADLINE (C2a): if `A` maps onto an algebraically closed field with kernel inside `𝔓`, then `A → B ⧸ 𝔓`
is onto. -/
theorem algebraMap_quot_surjective [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) ≤ 𝔓.comap (algebraMap A (integralClosure A Ω))) :
    Function.Surjective (algebraMap A (integralClosure A Ω ⧸ 𝔓)) := by
  haveI := RingHom.ker_isMaximal_of_surjective (algebraMap A κ) hκ
  letI : Field (A ⧸ RingHom.ker (algebraMap A κ)) := Ideal.Quotient.field _
  haveI : IsAlgClosed (A ⧸ RingHom.ker (algebraMap A κ)) :=
    IsAlgClosed.of_ringEquiv κ _ (RingHom.quotientKerEquivOfSurjective hκ).symm
  letI : Algebra (A ⧸ RingHom.ker (algebraMap A κ)) (integralClosure A Ω ⧸ 𝔓) :=
    Ideal.Quotient.algebraQuotientOfLEComap hker
  haveI : IsScalarTower A (A ⧸ RingHom.ker (algebraMap A κ)) (integralClosure A Ω ⧸ 𝔓) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral (A ⧸ RingHom.ker (algebraMap A κ)) (integralClosure A Ω ⧸ 𝔓) :=
    ⟨fun x => (quot_isIntegral 𝔓 x).tower_top⟩
  have h := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := A ⧸ RingHom.ker (algebraMap A κ)) (K := integralClosure A Ω ⧸ 𝔓)).2
  intro x
  obtain ⟨y, rfl⟩ := h x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨a, rfl⟩

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenSp =====
section

/-!
# (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points

`R` a ring, `t` a point of `Spec R` with `Om t` algebraically closed and `chi t : R → Om t` surjective (a closed
point over `k = k̄`), `Ω` a separably closed `R`-field, `𝔓` a prime of the integral closure of `R` in `Ω` over
`ker (chi t)`.

* `ResPt.psi_map`: `psi` is natural in the etale neighbourhood;
* `chartHom k`: the `R`-algebra map of a morphism `k : specE P₄ ⟶ specE P` of standard charts (`map_chartHom`);
* `gl t 𝔓 hκ hker P a'`: the generic lift `P.Ring →ₐ[R] Ω` of a fibre point `a'` of `specE R P.Ring`;
* `gl_map`: `gl` is natural along maps of standard charts; `gl_indep`: the induced `Spec Ω ⟶ W` does not depend
  on the standard chart;
* `genL W a : Spec Ω ⟶ W.left` (any chart computes it: `genL_eq`), natural in `W` (`genL_map`);
* for a geometric point `s` with `s.pt = Spec (algebraMap R s.Ω)` (`genL_w`): `spNat` the natural transformation
  `(geomPtAt t).point.fiber ⟶ s.point.fiber` and `spHom : s.point ⟶ (geomPtAt t).point`, the morphism of points
  whose `sheafFiber` is the specialization map `F_t̄ → F_s` (`spNat_left`: the lift of `a` is `genL W a`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.ResPt

open RamanujanPetersson.EtSheaves

end RamanujanPetersson.EtCompact.ResPt

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

section Chart

/-- (C2d-iii-a) `psiS` is natural along maps of standard charts. -/
theorem psiS_map (P P₄ : StandardEtalePair R) (k : specE R P₄.Ring ⟶ specE R P.Ring)
    (a₄ : (geomPtAt t).point.fiber.obj (specE R P₄.Ring)) (c : P.Ring) :
    psiS t P ((geomPtAt t).point.fiber.map k a₄) c = psiS t P₄ a₄ (chartHom k c) :=
  (congrArg (fun f => f.hom c) (psi_map t (V := specE R P₄.Ring) (V' := specE R P.Ring)
    (B := CommRingCat.of P₄.Ring) (B' := CommRingCat.of P.Ring) (𝟙 _) (𝟙 _) k
    (Spec.preimage (k.left : Spec (CommRingCat.of P₄.Ring) ⟶ Spec (CommRingCat.of P.Ring)))
    ((Category.id_comp _).trans ((Spec.map_preimage _).trans (Category.comp_id _).symm)) a₄)).symm

end Chart

section Lift

end Lift

section Sp

end Sp

end RamanujanPetersson.EtCompact.GenPt

end

end

-- ===== S4.Def_RP_EtCompact_SpGerm =====
section

/-!
# S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance

Generic part (any `R`, any point `t` with `Om t` algebraically closed, `s` a geometric point over `Spec R` with
`s.pt = Spec (algebraMap R s.Ω)`, `𝔓` a prime of `integralClosure R s.Ω` over `t`):

* `gl_fixed`, `genL_fixed`: an `R`-automorphism `σ` of `Ω` with `σ 𝔓 ⊆ 𝔓` fixes the generic lifts;
* `tau_w`: `Spec σ` is an automorphism of `s` over `Spec R`;
* `autHom_spHom`: `autHom (Spec σ) ≫ spHom = spHom` for such `σ`;
* `sheafFiber_spHom_fixed`: so the specialization map of stalks `F_t̄ → F_s` lands in the `σ`-invariants.

Instance (`A` a domain of finite type over `k = k̄`, `t` closed): `genS A = x̄0 ≫ gen A`, a prime `PP A t` over `t`,
`spT : genS ⟶ t̄` and `spEta : η̄ ⟶ t̄` (through `GPtIso.ptIso`), whose `sheafFiber` is `F_t̄ → F_η̄`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

section Fix

end Fix

section SpFix

end SpFix

section Inst

open RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

/-- A prime of `integralClosure A Ω` over `t` exists (lying over). -/
theorem exists_PP : ∃ 𝔓 : Ideal (integralClosure A (genS A).Ω), 𝔓.IsPrime ∧
    𝔓.comap (algebraMap A (integralClosure A (genS A).Ω)) = RingHom.ker (chi t).hom := by
  have : (RingHom.ker (chi t).hom).IsPrime := RingHom.ker_isPrime _
  exact exists_prime_over (genS_inj A) _

/-- A chosen prime `𝔓` of `integralClosure A Ω` over the closed point `t`. -/
def PP : Ideal (integralClosure A (genS A).Ω) := (exists_PP A t).choose

instance PP_isPrime : (PP A t).IsPrime := (exists_PP A t).choose_spec.1

theorem PP_ker : RingHom.ker (chi t).hom = (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω)) :=
  (exists_PP A t).choose_spec.2.symm

end Inst

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SpInv =====
section

/-!
# S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`

* `sepE A : Ω_η ≃+* Ω_genS`: the `IsSepClosure.equiv` underlying `etaS` (`eS_inv_left`).
* `conj A σ : Ω_genS ≃ₐ[A] Ω_genS` for `σ ∈ Gal(Ω_η/κ(η))`, `conjHom` (a group homomorphism).
* `stabPP A t`: the stabilizer of the prime `PP A t` over `t`; `II A t := (stabPP A t).comap (conjHom A)`.
* `autHom_etaS`: conjugation across `etaS`; `autHom_spEta`; **`sheafFiber_spEta_fixed`**, `galRep_spEta`:
  the image of the specialization map `F_t̄ → F_η̄` is fixed by `galRep σ` for every `σ ∈ II A t`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

section Conj

variable (A : Type) [CommRing A] [IsDomain A]

theorem sepE_algebraMap (r : (Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) :
    sepE A (algebraMap _ (SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))) r) =
      algebraMap (κ0 A) (SeparableClosure (κ0 A)) ((ptResidueIso (GenBr.genPt A)).hom.hom r) :=
  letI : Algebra ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) (SeparableClosure (κ0 A)) :=
    ((ptResidueIso (GenBr.genPt A)).hom ≫
      CommRingCat.ofHom (algebraMap (κ0 A) (SeparableClosure (κ0 A)))).hom.toAlgebra
  haveI : IsSepClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) (SeparableClosure (κ0 A)) :=
    ⟨inferInstance, sep_gen A⟩
  (IsSepClosure.equiv ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))
    (SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))
      (SeparableClosure (κ0 A))).commutes r

theorem conjR_fix (σ : Gal (GenBr.genPt A)) (y : κ0 A) :
    conjR A σ (algebraMap (κ0 A) (SeparableClosure (κ0 A)) y) = algebraMap (κ0 A) (SeparableClosure (κ0 A)) y := by
  obtain ⟨r, rfl⟩ : ∃ r, (ptResidueIso (GenBr.genPt A)).hom.hom r = y :=
    ⟨(ptResidueIso (GenBr.genPt A)).inv.hom y,
      congrArg (fun f => f.hom y) (ptResidueIso (GenBr.genPt A)).inv_hom_id⟩
  rw [conjR_apply, ← sepE_algebraMap, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

/-- `conjR` as an `A`-algebra automorphism of `Ω_genS`. -/
def conj (σ : Gal (GenBr.genPt A)) : (genS A).Ω ≃ₐ[A] (genS A).Ω :=
  AlgEquiv.ofRingEquiv (f := conjR A σ) (fun a => conjR_fix A σ (algebraMap A (κ0 A) a))

theorem conj_apply (σ : Gal (GenBr.genPt A)) (x : (genS A).Ω) : conj A σ x = sepE A (σ ((sepE A).symm x)) := rfl

theorem conj_left (σ : Gal (GenBr.genPt A)) :
    galSpec (GenBr.genPt A) σ ≫ Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) =
    Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) ≫
      Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) : (genS A).Ω →+* (genS A).Ω)) := by
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
  refine congrArg Spec.map ?_
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  exact ((sepE A).symm_apply_apply (σ ((sepE A).symm x))).symm

end Conj

section Stab

end Stab

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SepNbd =====
section

/-!
# S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element

`A` an integrally closed domain, `K` its fraction field, `Ω ⊇ K` separably closed and separable over `K`,
`B = integralClosure A Ω`, `P` a prime of `B`, `x ∈ P` such that every conjugate `y ≠ x` of `x` lies outside `P`.

* `SepNbd.deriv_notMem`: `f'(x) ∉ P` for `f = minpoly A x` (`f' (x) = ∏ (x - y)` over the other roots).
* `SepNbd.sepPair x`: the standard etale pair `(f, f')`.
* `GenPt.sepPt`: the fibre point `X ↦ x mod 𝔓` of `geomPtAt t` over `Spec (sepPair x).Ring`; `gl_sepPt_X`: its
  generic lift sends `X ↦ x`; `fix_of_genL`: an automorphism fixing the generic lift fixes `x`.
* `GenPt.conj_surj`: every `κ0 A`-automorphism of `Ω_genS` is a `conj σ`.
* **`GenPt.exists_sepNbd`** (C4c): for `m` in the generic stalk fixed by `II A t`, a standard etale neighbourhood
  `(specE A (sepPair x).Ring, sepPtA x hd)` of `t̄` whose specialized generic point `b` has `Stab(b) ⊆ Stab(m)`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SepNbd

open RamanujanPetersson.EtCompact.SpecLift

section Alg

end Alg

end RamanujanPetersson.EtCompact.SepNbd

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

section Nbd

end Nbd

section Conj

variable (A : Type) [CommRing A] [IsDomain A]

/-- **Every `κ0 A`-automorphism of `Ω_genS` is a `conj σ`.** -/
theorem conj_surj (τ : SeparableClosure (κ0 A) ≃ₐ[κ0 A] SeparableClosure (κ0 A)) :
    ∃ σ : Gal (GenBr.genPt A), ∀ y, conjR A σ y = τ y := by
  refine ⟨AlgEquiv.ofRingEquiv (f := (sepE A).trans (τ.toRingEquiv.trans (sepE A).symm)) (fun r => ?_),
    fun y => ?_⟩
  · change (sepE A).symm (τ (sepE A (algebraMap _ _ r))) = algebraMap _ _ r
    rw [sepE_algebraMap, AlgEquiv.commutes, ← sepE_algebraMap, RingEquiv.symm_apply_apply]
  · change sepE A ((sepE A).symm (τ (sepE A ((sepE A).symm y)))) = τ y
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

end Conj

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtArith_P_StkIso =====
section

/-!
# S4-EtArith-P, part Pa4: functoriality of the stalk maps along `σ`; `stalkTr` is an iso for iso squares

S4-EtPBC-C1's `ptMor s t σ hσ : t.point ⟶ s.point` and `stalkMor s t σ hσ = (ptMor ..).sheafFiber` are
functorial in `σ`:

* `ptMor_comp`, `ptMor_id`; `stalkMor_comp`, `stalkMor_id`, `stalkMor_congr`;
* `isIso_stalkMor`: `stalkMor` is an isomorphism when `σ` is;
* `isIso_stalkTr`: the stalk transport `SqMor.stalkTr` along a morphism of squares whose `σ` is an isomorphism
  is an isomorphism (e.g. `EtArithA.sigSqMor`, where `σ = σ_K(τ)`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1

universe u

section Pt

variable {S : Scheme.{u}} (s t w : GeomPt S)

variable (Λ : Type u) [CommRing Λ]

/-- **`stalkMor` along an isomorphism is an isomorphism.** -/
theorem isIso_stalkMor (σ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of s.Ω)) [IsIso σ]
    (hσ : σ ≫ s.pt = t.pt) : IsIso (stalkMor s t σ hσ Λ) := by
  have h' : inv σ ≫ t.pt = s.pt := by rw [← hσ, IsIso.inv_hom_id_assoc]
  refine ⟨stalkMor t s (inv σ) h' Λ, ?_, ?_⟩
  · rw [stalkMor_comp, stalkMor_congr s s Λ (IsIso.inv_hom_id σ) _ (Category.id_comp _), stalkMor_id]
  · rw [stalkMor_comp, stalkMor_congr t t Λ (IsIso.hom_inv_id σ) _ (Category.id_comp _), stalkMor_id]

theorem isIso_stalkMor_app (σ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of s.Ω)) [IsIso σ]
    (hσ : σ ≫ s.pt = t.pt) (G : EtSh Λ S) : IsIso ((stalkMor s t σ hσ Λ).app G) := by
  have := isIso_stalkMor s t Λ σ hσ
  infer_instance

end Pt

section Sq

variable {Λ : Type u} [CommRing Λ]
variable {P₁ S₁ P₂ S₂ : Scheme.{u}} {g₁ : P₁ ⟶ S₁} {g₂ : P₂ ⟶ S₂} {s₁ : GeomPt S₁} {s₂ : GeomPt S₂}
  (m : SqMor g₁ g₂ s₁ s₂)

/-- **The stalk transport along a square with `σ` an isomorphism is an isomorphism.** -/
theorem isIso_stalkTr [IsIso m.σ] (G : EtSh Λ S₁) : IsIso (m.stalkTr G) := by
  have := isIso_stalkMor_app s₁ (s₂.map m.eS) Λ m.σ m.wσ.symm G
  unfold SqMor.stalkTr isoInvN
  infer_instance

end Sq

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_StkFrob =====
section

/-!
# S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point

For a Weil sheaf `W = (G, φ : σ^* G ≅ G)` on `(Y, σ)` (`σ` covering `σ_K(τ)`) and a `K`-point `s`:

* `stalkTr_natural`: `SqMor.stalkTr` is natural in the sheaf;
* `mvSq τ σ s`: the morphism of `(𝟙_Y, ·)`-squares moving `s` to `movePt s` (`EtArithA.sigSqMor`);
* **`stkT W s : W_s ⟶ W_(movePt s)`**: stalk transport along `σ`, then `φ` (an isomorphism, natural in `W`);
* **`orbT W i s : W_s ⟶ W_(orbitPt s i)`**: the composite of the `stkT` along the orbit;
* **`arithPt W r s h : W_s ⟶ W_s`** for `s` over `F_(q^r)` (`h : IsPtOver r s`): the `r`-th iterate through
  `φ`, the arithmetic Frobenius of the closed point through `s` when `r = ptDeg s` (its inverse **`frobPt`** is the
  geometric one), with `Λ`-linear forms `arithPtL` / `frobPtL`;
* **`stkT_arithPt`**: moving `s` along the orbit conjugates `arithPt` (so its characteristic polynomial is that
  of the closed point, independent of the `K`-point chosen over it).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA

universe u

section Nat

end Nat

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K)
  {Y : Scheme.{u}} (σ : Y ≅ Y)

variable (W : WeilSh Λ σ)

instance isIso_stkT (s : Spec (CommRingCat.of K) ⟶ Y) : IsIso (stkT τ σ W s) := by
  have := isIso_mvSq_σ τ σ s
  have := isIso_stalkTr (Λ := Λ) (mvSq τ σ s) W.G
  unfold stkT
  infer_instance

instance isIso_orbT (i : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) : IsIso (orbT τ σ W i s) := by
  induction i generalizing s with
  | zero => rw [orbT_zero]; infer_instance
  | succ i ih => rw [orbT_succ]; have := ih (movePt (sigK τ) σ s); infer_instance

instance isIso_arithPt (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) :
    IsIso (arithPt τ σ W r s h) := by
  unfold arithPt
  infer_instance

/-- **`Λ`-linear arithmetic Frobenius** at a point over `F_(q^r)`. -/
def arithPtL (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) :
    ((kPt s).stalkF Λ).obj W.G ≃ₗ[Λ] ((kPt s).stalkF Λ).obj W.G :=
  (asIso (arithPt τ σ W r s h)).toLinearEquiv

theorem arithPtL_apply (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s)
    (v : ((kPt s).stalkF Λ).obj W.G) : arithPtL τ σ W r s h v = (arithPt τ σ W r s h).hom v := rfl

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_B1_GalTr =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F1: `Gal(Ω/K)` acts transitively on the primes of `integralClosure A Ω` over a prime

`A` an integrally closed domain with fraction field `K`, `Ω/K` Galois (e.g. `Ω = K^sep`, infinite). With the Krull
topology on `Gal(Ω/K)` (profinite) and the restriction action on `B = integralClosure A Ω` (discrete), `A = B^G`, so
Mathlib's `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite` applies:
* **`exists_galB_conj`**: two primes `P`, `Q` of `B` over the same prime of `A` are conjugate by an
  `A`-automorphism `σ` of `Ω`: `b ∈ P ↔ galB σ b ∈ Q` (EtCompact SpecLift's `galB`).
Used to compare the specialization morphisms `spHom t s 𝔓` for different primes `𝔓` over a closed point `t`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open RamanujanPetersson.EtCompact.SpecLift IntermediateField

noncomputable section

section GalTr

variable (A K Ω : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]

theorem galAct_continuous : letI := galAct A K Ω; letI : TopologicalSpace (integralClosure A Ω) := ⊥
    ContinuousSMul Gal(Ω/K) (integralClosure A Ω) := by
  letI := galAct A K Ω
  letI : TopologicalSpace (integralClosure A Ω) := ⊥
  haveI : DiscreteTopology (integralClosure A Ω) := ⟨rfl⟩
  refine ⟨continuous_prod_of_discrete_right.2 fun b => continuous_discrete_rng.2 fun c => ?_⟩
  haveI : FiniteDimensional K K⟮(b : Ω)⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (b : Ω))
  have hU := IntermediateField.fixingSubgroup_isOpen K⟮(b : Ω)⟯
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(g * ·) '' (K⟮(b : Ω)⟯.fixingSubgroup : Set Gal(Ω/K)), ?_, (Homeomorph.mulLeft g).isOpenMap _ hU,
    ⟨1, Subgroup.one_mem _, mul_one g⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  have hub : u (b : Ω) = b := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hu _
    (IntermediateField.mem_adjoin_simple_self K (b : Ω))
  show (g * u) • b = c
  have : (g * u) • b = g • b := Subtype.ext (by rw [galAct_coe, galAct_coe, AlgEquiv.mul_apply, hub])
  rw [this]
  exact hg

end GalTr

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_GenTw =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist

`σ := Spec τ` for a ring automorphism `τ` of `R`. For a chart `g : specE P ⟶ W` of `(W, a)` at `t₁`:
* `twChart τ P g : specE (twP τ P) ⟶ σ^* W` (the coefficient-twisted chart);
* `twPt`: the matching fibre point of `specE (twP τ P)` at `t₂` (through `θ : Ω_{t₁} →+* Ω_{t₂}`);
* **`genL_tw`**: `Spec τ̃ ≫ genL_{t₂,𝔓₂}(σ^* W, b) ≫ pr₁ = genL_{t₁,𝔓₁}(W, a)` for the fibre point `b` of `σ^* W`
  over `θ ≫ a`, when `τ̃ : Ω₂ ≃+* Ω₁` is `τ`-semilinear and `𝔓₂ = τ̃⁻¹ 𝔓₁`.
So the `σ`-transport of a specialization morphism at `t₂` is a specialization morphism at `t₁`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtPBC

universe u

variable {R : Type u} [CommRing R] (τ : R ≃+* R)

variable (t₁ t₂ : Spec (CommRingCat.of R)) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τ r))

/-- The ring map of the twisted fibre point. -/
def twPsi (P : StandardEtalePair R) (a' : (geomPtAt t₁).point.fiber.obj (specE R P.Ring)) :
    (twP τ P).Ring →+* Om t₂ :=
  letI := (chi t₁).hom.toAlgebra
  θ.comp ((psiS t₁ P a').toRingHom.comp ((twE τ P).symm : (twP τ P).Ring →+* P.Ring))

section Main

end Main

end RamanujanPetersson.EtArithB1

end

end

-- ===== S4.Def_RP_EtArith_B1_SpTwA =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres

For `τA : A ≃+* A` with Frobenius lift `s̃` (FibSig's `sLift`) and closed points `t₁, t₂` with a `τA`-semilinear
`θ : Ω_{t₁} → Ω_{t₂}` (so `σ(t̄₂) = t̄₁ ∘ Spec θ`, `σ = Spec τA`):
* `tauS`: the transport of `s̃⁻¹` to `Ω_genS` (`tauS_alg`: `τA⁻¹`-semilinear);
* `spEta_left`: the lift of a specialized fibre point is `Spec(sepE⁻¹) ≫ genL`;
* **`fib_tw`**: there is `g ∈ Gal(η)` with `sp_{t₂}(σ^*(θ ≫ a)) = σ^*(s̃ ≫ g ≫ sp_{t₁} a)` for every fibre point `a`
  of every étale `W` (the fibre form of `sp_{t₂} ∘ T = Φ_η ∘ g ∘ sp_{t₁}`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

section Tau

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))

/-- `sepE⁻¹ (a) = ι a` on `A`. -/
theorem sepE_symm_alg (a : A) : (sepE A).symm (algebraMap A (genS A).Ω a) = iotaG A a := by
  have h1 : Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (genPt A)))) ≫
      (genS A).pt = (geomPtAt (genPt A)).pt := by
    rw [← eS_inv_left]
    exact Over.w (eS A).inv
  have h2 : Spec.map (CommRingCat.ofHom (algebraMap A (genS A).Ω) ≫ CommRingCat.ofHom ((sepE A).symm :
      SeparableClosure (κ0 A) →+* SeparableClosure ((Spec (CommRingCat.of A)).residueField (genPt A)))) =
      Spec.map (CommRingCat.ofHom (iotaG A)) :=
    (Spec.map_comp _ _).trans ((congrArg (_ ≫ ·) (genS_pt A).symm).trans (h1.trans (specMap_iotaG A).symm))
  exact congrArg (fun f => f.hom a) (Spec.map_inj.mp h2)

end Tau

section Conj

end Conj

section Pts

end Pts

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_SpTwB =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-4b: specialization intertwines the stalk transport with `Φ_η`

For a Weil sheaf `(G, φ : σ^*G ≅ G)` on `Spec A` and closed points `t₁, t₂` with a `τA`-semilinear
`θ : Ω_{t₁} → Ω_{t₂}`:
* `stkTg`: the Weil stalk transport `G_{t̄₁} → G_{σ t̄₂} ≅ (σ^*G)_{t̄₂} → G_{t̄₂}` (stalkMor, pullStalkIso, `φ`);
* **`sp_stkTg`**: there is `g ∈ Gal(η)` (independent of `G`) with `sp_{t₂} ∘ T = Φ_η ∘ g ∘ sp_{t₁}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtSpecial

section Inv

end Inv

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (t₁ t₂ : Spec (CommRingCat.of A)) (ht₁ : IsClosed ({t₁} : Set (Spec (CommRingCat.of A))))
  (ht₂ : IsClosed ({t₂} : Set (Spec (CommRingCat.of A)))) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τA r)) (Λ : Type) [CommRing Λ]

/-- **The Weil stalk transport** `G_{t̄₁} → G_{t̄₂}` along `θ` (geometric-point form of EtArith-P's `stkT`). -/
def stkTg (G : EtSh Λ (Spec (CommRingCat.of A))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) :
    stalk Λ G t₁ ⟶ stalk Λ G t₂ :=
  (EtPBC.C1.stalkMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
      (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ) Λ).app G ≫
    (pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt t₂)).inv.app G ≫ ((geomPtAt t₂).stalkF Λ).map φG.hom

/-- **Germs under `stkTg`**. -/
theorem stkTg_germ (G : EtSh Λ (Spec (CommRingCat.of A))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)
    (W : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt t₁).point.fiber.obj W) (z : G.obj.obj (op W)) :
    (stkTg A τA t₁ t₂ θ hθ Λ G φG).hom (((geomPtAt t₁).point.toPresheafFiber W a G.obj).hom z) =
      ((geomPtAt t₂).point.toPresheafFiber ((etPull (EtArithA.specAut τA).hom).obj W)
        ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt t₂)).hom.app W
          ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
            (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a)) G.obj).hom
        ((φG.hom.hom.app (op ((etPull (EtArithA.specAut τA).hom).obj W))).hom
          (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z)) := by
  have h1 := EtPBC.C1.stalkMor_germ (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
    (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ) Λ G W a z
  have h2 := EtArithP.pullStalkIso_inv_germ (EtArithA.specAut τA).hom (geomPtAt t₂) G W
    ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
      (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a) z
  have h3 := EtArithP.stalkF_map_germ (geomPtAt t₂) φG.hom ((etPull (EtArithA.specAut τA).hom).obj W)
    ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt t₂)).hom.app W
      ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
        (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a))
    (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z)
  exact (congrArg (fun v => (((geomPtAt t₂).stalkF Λ).map φG.hom).hom
    (((pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt t₂)).inv.app G).hom v)) h1).trans
    ((congrArg (fun v => (((geomPtAt t₂).stalkF Λ).map φG.hom).hom v) h2).trans h3)

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_KLink =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`

For a `k`-point `x₀ : Spec k ⟶ Spec A` and `x₁ = movePt x₀` (so `x₁ ≫ σ = Spec τk ≫ x₀`), with separable residue
embeddings, the identifications `kPtStalkIso` carry EtArith-P's `stkT` to SpTwB's `stkTg` for the semilinear
`thK : Ω_{t₀} → Ω_{t₁}` read off from `Spec τk` (`kLink`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtArithP

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  (τk : k ≃+* k) (τA : A ≃+* A) (x₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
  (h₀ : PtSep x₀) (h₁ : PtSep (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))

theorem specMap_thK : Spec.map (CommRingCat.ofHom (thK k A τk τA x₀ h₀ h₁)) = fK k A τk τA x₀ h₀ h₁ :=
  Spec.map_preimage _

/-- `thK` is `τA`-semilinear over the residue maps. -/
theorem thK_chi (r : A) : thK k A τk τA x₀ h₀ h₁ ((chi (ptCtr x₀)).hom r) =
    (chi (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).hom (τA r) := by
  have h : Spec.map (chi (ptCtr x₀) ≫ CommRingCat.ofHom (thK k A τk τA x₀ h₀ h₁)) =
      Spec.map (CommRingCat.ofHom (τA : A →+* A) ≫
        chi (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))) :=
    (Spec.map_comp _ _).trans ((congrArg (· ≫ _) (specMap_thK k A τk τA x₀ h₀ h₁)).trans
      ((congrArg (_ ≫ ·) (Spec.map_preimage (geomPtAt (ptCtr x₀)).pt)).trans
        ((fK_w k A τk τA x₀ h₀ h₁).trans ((congrArg (· ≫ _)
          (Spec.map_preimage (geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).pt)).symm.trans
          (Spec.map_comp _ _).symm))))
  exact congrArg (fun f => f.hom r) (Spec.map_inj.mp h)

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_CurvC =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points

`B = integralClosure A Ω_genS`, `𝔓_t = PP A t` over a closed point `t` (`k` algebraically closed):
* `quot_surj`: `A → B/𝔓_t` is onto, so ring maps killing `𝔓_t` are fixed by their restriction to `A`
  (`ringHom_eq_of_PP`);
* `pre x : A →+* k` the ring map of a `k`-point, `ker_pre` (= `ker χ_{ptCtr x}`), `pre_movePt`
  (`pre (σx) ∘ τA = τk ∘ pre x`);
* **`redP x : B →+* k`**: kills `𝔓_{ptCtr x}` and restricts to `pre x` on `A` (`redP_PP`, `redP_alg`);
* **`redP_chain`**: for ring maps `γ_j` of `B` that are `τA`-semilinear on `A` and carry `𝔓_{x_j}` into
  `𝔓_{x_(j+1)}` along the orbit `x_j`, `redP x_n ∘ γ_(n-1) ∘ ⋯ ∘ γ_0 = τk^n ∘ redP x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtArithP

section Pt

variable (k : Type) [Field k] (A : Type) [CommRing A]

theorem ker_pre [IsSepClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) :
    RingHom.ker (pre k A x) = RingHom.ker (chi (ptCtr x)).hom := by
  ext a
  have h1 : (chi (ptCtr x)).hom a = algebraMap _ (Om (ptCtr x)) ((rho (ptCtr x)).hom a) :=
    congrArg (fun f => CommRingCat.Hom.hom f a) (chi_eq (ptCtr x))
  have h2 : pre k A x a = (ptRes x).hom ((rho (ptCtr x)).hom a) :=
    congrArg (fun f => CommRingCat.Hom.hom f a) (pre_spec k A x)
  rw [RingHom.mem_ker, RingHom.mem_ker, h1, h2, map_eq_zero_iff _ (ptRes x).hom.injective]
  exact ⟨fun h => by rw [h, map_zero],
    fun h => (injective_iff_map_eq_zero _).mp (algebraMap _ (Om (ptCtr x))).injective _ h⟩

end Pt

section Red

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

include k in
/-- **`A → B/𝔓_t` is onto** (`B` integral over `A`, `κ(t)^sep` algebraically closed). -/
theorem quot_surj (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
    (b : integralClosure A (genS A).Ω) :
    ∃ a : A, b - algebraMap A (integralClosure A (genS A).Ω) a ∈ PP A t := by
  have := isAlgClosed_Om k A t ht
  have hle : RingHom.ker (chi t).hom ≤ (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω)) :=
    (PP_ker A t).le
  let e := RingHom.quotientKerEquivOfSurjective (chi_surjective k A t ht)
  let f : Om t →+* integralClosure A (genS A).Ω ⧸ PP A t :=
    (Ideal.quotientMap (PP A t) (algebraMap A (integralClosure A (genS A).Ω)) hle).comp
      e.symm.toRingHom
  have hf : ∀ a, f ((chi t).hom a) = Ideal.Quotient.mk (PP A t) (algebraMap A _ a) := by
    intro a
    have h1 : e.symm ((chi t).hom a) = Ideal.Quotient.mk _ a := by
      rw [RingEquiv.symm_apply_eq]
      exact (RingHom.quotientKerEquivOfSurjective_apply_mk _ a).symm
    show Ideal.quotientMap _ _ hle (e.symm ((chi t).hom a)) = _
    rw [h1, Ideal.quotientMap_mk]
  have hcomp : f.comp (chi t).hom = (Ideal.Quotient.mk (PP A t)).comp (algebraMap A _) := RingHom.ext hf
  have hint : f.IsIntegral := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hp, hpb⟩ := integralClosure.isIntegral b
    refine ⟨p.map (chi t).hom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hpb, map_zero]
  obtain ⟨c, hc⟩ := (IsAlgClosed.ringHom_bijective_of_isIntegral f hint).2 (Ideal.Quotient.mk (PP A t) b)
  obtain ⟨a, rfl⟩ := chi_surjective k A t ht c
  rw [hf] at hc
  exact ⟨a, Ideal.Quotient.eq.mp hc.symm⟩

end Red

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_ExtF =====
section

/-!
# S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`

For `K` an `𝔽_q`-algebra and `φ ∈ π₁(A)` a Frobenius lift (`IsFrobLift A K q φ`, `q = #𝔽_q`):
* `SM M = {y ∈ K_U | y^(q^M) = y}` (`mem_SM`, finite: `finite_SM`); every `σ ∈ π₁` acts on it as a power of
  Frobenius (`exists_pow_on_SM`, from Mathlib's `bijective_frobeniusAlgHom_pow`);
* `frobLift_pow_apply`: `φ^j y = y^(q^j)` on constants;
* **`dense_geo_frob`**: `closure (π₁^geo ⊔ ⟨φ⟩) = π₁` (infinite Galois correspondence);
* `OM M = Fix(K(SM M))`: open (`isOpen_OM`), contains `π₁^geo` (`geo_le_OM`), and **`deg_dvd`**:
  `φ^n ∈ OM M → M ∣ n` (a primitive `(q^M - 1)`-th root of unity in `K_U`, `Kummer.exists_zeta`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArithB1.ExtF

open RamanujanPetersson.CurveCoh RamanujanPetersson.Kummer Polynomial

section Gen

end Gen

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (Fq : Type) [Field Fq] [Fintype Fq]
  [Algebra Fq K]

theorem isOpen_OM {M : ℕ} (hM : 0 < M) : IsOpen (OM A K Fq M : Set (Pi1 A K)) := by
  have : Finite (SM A K Fq M : Set (maxUnram A K)) := finite_SM A K Fq hM
  have : FiniteDimensional K (IntermediateField.adjoin K (SM A K Fq M : Set (maxUnram A K))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact IntermediateField.fixingSubgroup_isOpen _

end RamanujanPetersson.EtArithB1.ExtF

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

variable [Finite G] [SMulCommClass G A B] [Algebra.IsInvariant A B G]

/-- **Transitivity**: two ring homs `B → Ω` agreeing on `A` differ by an element of `G` (finite residue ring). -/
theorem hom_smul_trans (w w' : B →+* Ω) (hww : w.comp (algebraMap A B) = w'.comp (algebraMap A B))
    [Finite (B ⧸ RingHom.ker w')] : ∃ g : G, ∀ b, w' b = w (g • b) := by
  classical
  have hQ : (RingHom.ker w).IsPrime := RingHom.ker_isPrime w
  have hQ' : (RingHom.ker w').IsPrime := RingHom.ker_isPrime w'
  have hww' : ∀ a : A, w (algebraMap A B a) = w' (algebraMap A B a) := fun a => RingHom.congr_fun hww a
  have hund : (RingHom.ker w).under A = (RingHom.ker w').under A := by
    ext a
    show w (algebraMap A B a) = 0 ↔ w' (algebraMap A B a) = 0
    rw [hww']
  obtain ⟨g0, hg0⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G (RingHom.ker w) (RingHom.ker w') hund
  -- `w'' = w ∘ g0⁻¹` has kernel `ker w'`
  let w'' : B →+* Ω := w.comp (MulSemiringAction.toRingHom G B g0⁻¹)
  have hw'' : ∀ b, w'' b = w (g0⁻¹ • b) := fun b => rfl
  have hker : ∀ b, b ∈ RingHom.ker w' → w'' b = 0 := by
    intro b hb
    rw [hg0, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hb
    rw [hw'']
    exact hb
  -- the residue field `κ = B ⧸ ker w'` and the two embeddings
  let P : Ideal A := (RingHom.ker w').under A
  have : (RingHom.ker w').LiesOver P := ⟨rfl⟩
  have : IsDomain (B ⧸ RingHom.ker w') := Ideal.Quotient.isDomain _
  letI : Field (B ⧸ RingHom.ker w') := (Finite.isField_of_domain (B ⧸ RingHom.ker w')).toField
  letI : Fintype (B ⧸ RingHom.ker w') := Fintype.ofFinite _
  let ι' : B ⧸ RingHom.ker w' →+* Ω := Ideal.Quotient.lift (RingHom.ker w') w' fun b hb => RingHom.mem_ker.1 hb
  let ι'' : B ⧸ RingHom.ker w' →+* Ω := Ideal.Quotient.lift (RingHom.ker w') w'' hker
  have hι'' : Function.Injective ι'' := ι''.injective
  have hι' : Function.Injective ι' := ι'.injective
  choose τ0 hτ0 using mem_range_of_finite ι'' ι'
  let τr : (B ⧸ RingHom.ker w') →+* (B ⧸ RingHom.ker w') :=
    { toFun := τ0
      map_one' := hι'' (by rw [hτ0, map_one, map_one])
      map_mul' := fun x y => hι'' (by rw [hτ0, map_mul, map_mul, hτ0, hτ0])
      map_zero' := hι'' (by rw [hτ0, map_zero, map_zero])
      map_add' := fun x y => hι'' (by rw [hτ0, map_add, map_add, hτ0, hτ0]) }
  have hτr : ∀ x, ι'' (τr x) = ι' x := hτ0
  let τa : (B ⧸ RingHom.ker w') →ₐ[A ⧸ P] (B ⧸ RingHom.ker w') :=
    { τr with
      commutes' := by
        intro r
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        refine hι'' ?_
        show ι'' (τr (Ideal.Quotient.mk _ (algebraMap A B a))) = ι'' (Ideal.Quotient.mk _ (algebraMap A B a))
        rw [hτr]
        show w' (algebraMap A B a) = w (g0⁻¹ • algebraMap A B a)
        rw [smul_algebraMap, hww'] }
  have hτinj : Function.Injective τa := fun x y hxy =>
    hι' (by rw [← hτr, ← hτr]; exact congrArg ι'' hxy)
  let τ : (B ⧸ RingHom.ker w') ≃ₐ[A ⧸ P] (B ⧸ RingHom.ker w') :=
    AlgEquiv.ofBijective τa ⟨hτinj, Finite.injective_iff_surjective.1 hτinj⟩
  obtain ⟨⟨g1, hg1⟩, hτ⟩ := Ideal.Quotient.stabilizerHom_surjective G P (RingHom.ker w') τ
  refine ⟨g0⁻¹ * g1, fun b => ?_⟩
  have h1 : τ (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (g1 • b) := by
    rw [← hτ]
    rfl
  have h2 : ι' (Ideal.Quotient.mk _ b) = ι'' (τa (Ideal.Quotient.mk _ b)) := (hτr _).symm
  calc w' b = ι' (Ideal.Quotient.mk _ b) := rfl
    _ = ι'' (τ (Ideal.Quotient.mk _ b)) := h2
    _ = ι'' (Ideal.Quotient.mk _ (g1 • b)) := by rw [h1]
    _ = w ((g0⁻¹ * g1) • b) := by rw [mul_smul]; rfl

end PtTorsor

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

end PtProGen

section PtPro

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

theorem resPt_apply {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L]
    (σ : Pi1 A K) (y : L) : ((resPt A K hLU σ y : L) : AlgebraicClosure K) =
      ((σ (IntermediateField.inclusion hLU y) : maxUnram A K) : AlgebraicClosure K) := by
  letI : Algebra L (maxUnram A K) := (IntermediateField.inclusion hLU).toAlgebra
  haveI : IsScalarTower K L (maxUnram A K) := IsScalarTower.of_algHom (IntermediateField.inclusion hLU)
  exact congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ L y)

theorem resPt_surjective {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L] :
    Function.Surjective (resPt A K hLU) := by
  letI : Algebra L (maxUnram A K) := (IntermediateField.inclusion hLU).toAlgebra
  haveI : IsScalarTower K L (maxUnram A K) := IsScalarTower.of_algHom (IntermediateField.inclusion hLU)
  exact AlgEquiv.restrictNormalHom_surjective (maxUnram A K)

/-- The inclusion of the integral closure of `A` in `L ≤ K_U` into the pro-chart over `A`. -/
def jPt {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) :
    integralClosure A L →+* proChart A K A :=
  (((IntermediateField.inclusion hLU).restrictScalars A).mapIntegralClosure).toRingHom

theorem jPt_val {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) (b : integralClosure A L) :
    (((jPt A K hLU b : maxUnram A K)) : AlgebraicClosure K) = ((b : L) : AlgebraicClosure K) := rfl

theorem jPt_algebraMap {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) (a : A) :
    jPt A K hLU (algebraMap A _ a) = algebraMap A _ a :=
  AlgHom.commutes (((IntermediateField.inclusion hLU).restrictScalars A).mapIntegralClosure) a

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

variable {A K}

theorem fix_of_resPt_eq_one {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L]
    {σ : Pi1 A K} (hσ : resPt A K hLU σ = 1) (y : maxUnram A K) (hy : (y : AlgebraicClosure K) ∈ L) :
    σ y = y := by
  have h1 := resPt_apply A K hLU σ ⟨(y : AlgebraicClosure K), hy⟩
  rw [hσ, AlgEquiv.one_apply] at h1
  have h2 : IntermediateField.inclusion hLU ⟨(y : AlgebraicClosure K), hy⟩ = y := Subtype.ext rfl
  rw [h2] at h1
  exact Subtype.ext h1.symm

theorem pi_eq_of_resPt_eq {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L]
    {Gf : Type} [Group Gf] (π : Pi1 A K →* Gf) (hker : ∀ σ, resPt A K hLU σ = 1 → π σ = 1) {x y : Pi1 A K}
    (h : resPt A K hLU x = resPt A K hLU y) : π x = π y := by
  have h1 := hker (x⁻¹ * y) (by rw [map_mul, map_inv, h, inv_mul_cancel])
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1

end PtCovLevel

section KStar

end KStar

end

end Lefschetz
end RamanujanPetersson


end


