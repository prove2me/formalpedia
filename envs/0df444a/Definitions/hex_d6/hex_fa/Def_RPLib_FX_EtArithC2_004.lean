-- Prove2me | Definitions.hex_d6.hex_fa.Def_RPLib_FX_EtArithC2_004
-- name    : RPLib_FX_EtArithC2_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T21:15:06.937996+00:00
-- url     : https://prove2.me/theorems/d6fa71f8-1312-51b1-82b5-376f660b7ffa
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 004
-- statement:
--   File 004 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B1_GalConj`: S4-EtArith-B1, PI1-SIGMA (ii) part 1: conjugation by a semilinear automorphism, `Gal(η) → π₁` side
--   * `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--   * `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
--   * `S4.Def_RP_EtArith_C2_FrPull`: S4-EtArith-C2 I1a: Frobenius at a puncture, seen on the generic stalk of the open part
--   * `S4.Def_RP_EtArith_C2_JG`: S4-EtArith-C2 T4b: the pro-chart of `A'` inside the generic integral closure of `AK` (generic)
--   * `S4.Def_RP_EtArith_C2_PushSt`: S4-EtArith-C2 I1a: `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` through the specialization map
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_a7.hex_a5.Def_RPLib_FX_Lisse2D_063

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 004

Declarations of the formalization of the trace formula for a lisse Weil sheaf G of Λ-modules on
U = A^1 minus the zeros of a polynomial over the algebraic closure of a finite field, in fundamental-group
(cone complex) form: the sum over U(F_{q^m}) of the traces of Frobenius on the stalks of G equals the
alternating trace of Frobenius on the compactly supported cochain complex of the monodromy representation
(trace_formula_U), and of the Frobenius-equivariant identification of the stalk of j_* G at a puncture with
the inertia invariants of the generic stalk (kEquivH_arithPt), re-hosted declaration by declaration from
the library modules below, on top of the étale sheaf, compact support, proper base change, Weil sheaf and
closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_*,
RPLib_FX_EtArithB1_*, RPLib_FX_EtArithB2_*, RPLib_FX_EtArithB3_* and RPLib_FX_EtArithC1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B1_GalConj`: S4-EtArith-B1, PI1-SIGMA (ii) part 1: conjugation by a semilinear automorphism, `Gal(η) → π₁` side
* `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
* `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
* `S4.Def_RP_EtArith_C2_FrPull`: S4-EtArith-C2 I1a: Frobenius at a puncture, seen on the generic stalk of the open part
* `S4.Def_RP_EtArith_C2_JG`: S4-EtArith-C2 T4b: the pro-chart of `A'` inside the generic integral closure of `AK` (generic)
* `S4.Def_RP_EtArith_C2_PushSt`: S4-EtArith-C2 I1a: `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` through the specialization map
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B1_GalConj =====
section

/-!
# S4-EtArith-B1, PI1-SIGMA (ii) part 1: conjugation by a semilinear automorphism, `Gal(η) → π₁` side

* `adAut t u ht : Aut_R(E) ≃* Aut_R(E)`, `g ↦ t g t⁻¹`, for a ring automorphism `t` of `E` that is semilinear over a
  ring automorphism `u` of `R` (`t ∘ algebraMap = algebraMap ∘ u`).
* For `s : K_U ≃+* K_U` semilinear over `τK : K ≃+* K` (e.g. `σ̃ = sigT φ`, which extends `Frob_K^m ⊗ id`):
  `adPi = adAut s τK` on `π₁(Spec A)`; **`sLift`**: an extension of `s` to `Ω = κ(η)^sep` along `genEmb`
  (`sLift_genEmb`), semilinear over `tauG = fracIso ∘ τK ∘ fracIso⁻¹` (`sLift_algebraMap`);
  `adGal = adAut sLift tauG` on `Gal(η)`, and **`genToPi1_adGal`**: `genToPi1 (adGal g) = adPi (genToPi1 g)`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open EtSheaves EtSheaves.GenBr

noncomputable section

section AdAut

variable {R E : Type} [Field R] [Field E] [Algebra R E] (t : E ≃+* E) (u : R ≃+* R)
  (ht : ∀ c : R, t (algebraMap R E c) = algebraMap R E (u c))

include ht in
theorem symm_algebraMap_of_semilinear (c : R) : t.symm (algebraMap R E c) = algebraMap R E (u.symm c) := by
  rw [RingEquiv.symm_apply_eq, ht, RingEquiv.apply_symm_apply]

/-- `g ↦ t g t⁻¹` (underlying function). -/
def adAutFun (g : E ≃ₐ[R] E) : E ≃ₐ[R] E :=
  AlgEquiv.ofRingEquiv (f := t.symm.trans (g.toRingEquiv.trans t)) (fun c => by
    show t (g (t.symm (algebraMap R E c))) = algebraMap R E c
    rw [symm_algebraMap_of_semilinear t u ht, g.commutes, ht, RingEquiv.apply_symm_apply])

theorem adAutFun_apply (g : E ≃ₐ[R] E) (x : E) : adAutFun t u ht g x = t (g (t.symm x)) := rfl

/-- **Conjugation by a semilinear automorphism** `t`: `Aut_R(E) ≃* Aut_R(E)`, `g ↦ t g t⁻¹`. -/
def adAut : (E ≃ₐ[R] E) ≃* (E ≃ₐ[R] E) where
  toFun := adAutFun t u ht
  invFun := adAutFun t.symm u.symm (symm_algebraMap_of_semilinear t u ht)
  left_inv g := AlgEquiv.ext fun x => by
    rw [adAutFun_apply, adAutFun_apply, RingEquiv.symm_symm, RingEquiv.symm_apply_apply,
      RingEquiv.symm_apply_apply]
  right_inv g := AlgEquiv.ext fun x => by
    rw [adAutFun_apply, adAutFun_apply, RingEquiv.symm_symm, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply]
  map_mul' g h := AlgEquiv.ext fun x => by
    rw [AlgEquiv.mul_apply, adAutFun_apply, adAutFun_apply, adAutFun_apply, RingEquiv.symm_apply_apply]
    rfl

theorem adAut_apply (g : E ≃ₐ[R] E) (x : E) : adAut t u ht g x = t (g (t.symm x)) := rfl

theorem adAut_symm_apply (g : E ≃ₐ[R] E) (x : E) : (adAut t u ht).symm g x = t.symm (g (t x)) := rfl

end AdAut

section Gen

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))

/-- **`Ad(s)` on `π₁(Spec A)`**: `g ↦ s g s⁻¹` for `s` semilinear over `τK`. -/
abbrev adPi : Pi1 A K ≃* Pi1 A K := adAut s τK hs

omit [IsFractionRing A K] in
/-- `Ω = κ(η)^sep` is a separable closure of `K_U` for any embedding `j` that is `e`-semilinear on `K`. -/
theorem isSepClosure_of (j : maxUnram A K →+* SeparableClosure (genField A)) (e : K ≃+* genField A)
    (hj : ∀ c : K, j (algebraMap K (maxUnram A K) c) =
      algebraMap (genField A) (SeparableClosure (genField A)) (e c)) :
    @IsSepClosure (maxUnram A K) _ (SeparableClosure (genField A)) _ j.toAlgebra := by
  letI : Algebra (maxUnram A K) (SeparableClosure (genField A)) := j.toAlgebra
  letI : Algebra K (SeparableClosure (genField A)) := (j.comp (algebraMap K (maxUnram A K))).toAlgebra
  haveI : IsScalarTower K (maxUnram A K) (SeparableClosure (genField A)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsSeparable K (SeparableClosure (genField A)) :=
    Algebra.IsSeparable.of_equiv_equiv (A₁ := genField A) (B₁ := SeparableClosure (genField A)) e.symm
      (RingEquiv.refl _) (RingHom.ext fun y => by
        show j (algebraMap K (maxUnram A K) (e.symm y)) = algebraMap (genField A) _ y
        rw [hj, RingEquiv.apply_symm_apply])
  exact ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K (maxUnram A K) _⟩

include hs in
theorem genEmb_s_algebraMap (c : K) :
    (genEmb A K).comp s.toRingHom (algebraMap K (maxUnram A K) c) =
      algebraMap (genField A) (SeparableClosure (genField A)) ((τK.trans (fracIso A K)) c) := by
  show genEmb A K (s (algebraMap K (maxUnram A K) c)) = _
  rw [hs, genEmb_algebraMap]
  rfl

/-- `Ω` over `K_U` through `genEmb` (local use only). -/
abbrev algE : Algebra (maxUnram A K) (SeparableClosure (genField A)) := (genEmb A K).toAlgebra

/-- `Ω` over `K_U` through `genEmb ∘ s` (local use only). -/
abbrev algS : Algebra (maxUnram A K) (SeparableClosure (genField A)) := ((genEmb A K).comp s.toRingHom).toAlgebra

/-- `s̃` as an algebra isomorphism `(Ω, genEmb) ≃ (Ω, genEmb ∘ s)` over `K_U`. -/
def sLiftAlg : @AlgEquiv (maxUnram A K) (SeparableClosure (genField A)) (SeparableClosure (genField A)) _ _ _
    (algE A K) (algS A K s) :=
  @IsSepClosure.equiv (maxUnram A K) _ (SeparableClosure (genField A)) (SeparableClosure (genField A)) _ _
    (algS A K s)
    (isSepClosure_of A K ((genEmb A K).comp s.toRingHom) (τK.trans (fracIso A K))
      (genEmb_s_algebraMap A K s τK hs))
    (algE A K)
    (isSepClosure_of A K (genEmb A K) (fracIso A K) (genEmb_algebraMap A K))

/-- **`s̃`**: an extension of `s` to `Ω = κ(η)^sep` along `genEmb`. -/
def sLift : SeparableClosure (genField A) ≃+* SeparableClosure (genField A) :=
  @AlgEquiv.toRingEquiv (maxUnram A K) (SeparableClosure (genField A)) (SeparableClosure (genField A)) _ _ _
    (algE A K) (algS A K s) (sLiftAlg A K s τK hs)

/-- **`s̃` extends `s`**. -/
theorem sLift_genEmb (x : maxUnram A K) : sLift A K s τK hs (genEmb A K x) = genEmb A K (s x) :=
  @AlgEquiv.commutes (maxUnram A K) (SeparableClosure (genField A)) (SeparableClosure (genField A)) _ _ _
    (algE A K) (algS A K s) (sLiftAlg A K s τK hs) x

theorem sLift_symm_genEmb (x : maxUnram A K) :
    (sLift A K s τK hs).symm (genEmb A K x) = genEmb A K (s.symm x) := by
  rw [RingEquiv.symm_apply_eq, sLift_genEmb, RingEquiv.apply_symm_apply]

/-- `τK` transported to `κ(η)`. -/
def tauG : genField A ≃+* genField A := (fracIso A K).symm.trans (τK.trans (fracIso A K))

/-- `s̃` is semilinear over `tauG`. -/
theorem sLift_algebraMap (y : genField A) :
    sLift A K s τK hs (algebraMap (genField A) (SeparableClosure (genField A)) y) =
      algebraMap (genField A) (SeparableClosure (genField A)) (tauG A K τK y) := by
  obtain ⟨c, rfl⟩ := (fracIso A K).surjective y
  rw [← genEmb_algebraMap, sLift_genEmb, hs, genEmb_algebraMap]
  show _ = algebraMap (genField A) _ (fracIso A K (τK ((fracIso A K).symm (fracIso A K c))))
  rw [RingEquiv.symm_apply_apply]

/-- **`Ad(s̃)` on `Gal(η)`**. -/
abbrev adGal : Gal (genPt A) ≃* Gal (genPt A) :=
  adAut (sLift A K s τK hs) (tauG A K τK) (sLift_algebraMap A K s τK hs)

/-- **`genToPi1 (s̃ g s̃⁻¹) = s (genToPi1 g) s⁻¹`.** -/
theorem genToPi1_adGal (g : Gal (genPt A)) :
    genToPi1 A K (adGal A K s τK hs g) = adPi A K s τK hs (genToPi1 A K g) := by
  refine AlgEquiv.ext fun x => (genEmb A K).injective ?_
  rw [genEmb_genToPi1, adAut_apply, adAut_apply, sLift_symm_genEmb, ← genEmb_genToPi1, sLift_genEmb]

end Gen

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_FibSig =====
section

/-!
# S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`

`A` a domain with fraction field `K`, `τA : A ≃+* A`, `σ = specAut τA` on `Spec A`, `τK` the extension of `τA` to
`K` (`hτ`), `s : K_U ≃+* K_U` semilinear over `τK` (e.g. `σ̃ = sigT φ` of PI1-SIGMA (i)), `s̃ = sLift` its extension
to `Ω = κ(η)^sep`. Then `Spec s̃` is an isomorphism of geometric points `η̄ ≅ σ ∘ η̄` (`sigSp_comp`), and
* **`eG G : (σ^*G)_η̄ ≅ G_η̄`** (`pullStalkIso` then `stalkMor` along `Spec s̃⁻¹`), natural in `G` (`eG_natural`);
* **`galRep_eG`**: `eG (g · v) = (s̃⁻¹ g s̃) · eG v` for `g ∈ Gal(η)`;
* **`fibRep_eG`** (PI1-SIGMA (ii)): `eG (fibRep (σ^*G) h v) = fibRep G (s⁻¹ h s) (eG v)` for `h ∈ π₁(Spec A)`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open AlgebraicGeometry CategoryTheory EtSheaves EtSheaves.GenBr

noncomputable section

section Pt

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- The ring map `ι : A → Ω` of the geometric generic point `η̄`. -/
def iotaG : A →+* SeparableClosure (genField A) :=
  (algebraMap (genField A) (SeparableClosure (genField A))).comp (Plumb.toGen A)

omit [Field K] [Algebra A K] [IsFractionRing A K] in
theorem specMap_iotaG : Spec.map (CommRingCat.ofHom (iotaG A)) = (geomPtAt (genPt A)).pt := by
  letI := Plumb.genAlgA A
  have h : iotaG A = algebraMap A (SeparableClosure (genField A)) :=
    RingHom.ext fun a => (Plumb.genAlgA_apply A a).symm
  rw [h]
  exact Plumb.spec_algebraMap A

theorem iotaG_eq (a : A) : iotaG A a = genEmb A K (algebraMap K (maxUnram A K) (algebraMap A K a)) := by
  rw [genEmb_algebraMap, UnramMain.fracIso_algebraMap']
  rfl

omit [Field K] [Algebra A K] [IsFractionRing A K] in
theorem specMap_comp' {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : S →+* T) (g : R →+* S) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom g) = Spec.map (CommRingCat.ofHom (f.comp g)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

variable (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))

include hτ in
theorem sLift_iotaG (a : A) : sLift A K s τK hs (iotaG A a) = iotaG A (τA a) := by
  rw [iotaG_eq A K, iotaG_eq A K, sLift_genEmb, hs, hτ]

/-- `Spec s̃`. -/
def sigSp : Spec (CommRingCat.of (SeparableClosure (genField A))) ⟶
    Spec (CommRingCat.of (SeparableClosure (genField A))) :=
  Spec.map (CommRingCat.ofHom (sLift A K s τK hs : SeparableClosure (genField A) →+* SeparableClosure (genField A)))

/-- `Spec s̃⁻¹`. -/
def sigSpInv : Spec (CommRingCat.of (SeparableClosure (genField A))) ⟶
    Spec (CommRingCat.of (SeparableClosure (genField A))) :=
  Spec.map (CommRingCat.ofHom ((sLift A K s τK hs).symm :
    SeparableClosure (genField A) →+* SeparableClosure (genField A)))

include hτ in
theorem sigSp_comp_aux :
    Spec.map (CommRingCat.ofHom (sLift A K s τK hs : SeparableClosure (genField A) →+* SeparableClosure (genField A)))
        ≫ Spec.map (CommRingCat.ofHom (iotaG A)) =
      Spec.map (CommRingCat.ofHom (iotaG A)) ≫ Spec.map (CommRingCat.ofHom (τA : A →+* A)) := by
  rw [specMap_comp', specMap_comp']
  congr 2
  exact RingHom.ext fun a => sLift_iotaG A K τA s τK hs hτ a

theorem sigSp_sigSpInv : sigSp A K s τK hs ≫ sigSpInv A K s τK hs = 𝟙 _ := by
  rw [sigSp, sigSpInv, specMap_comp', ← Spec.map_id]
  congr 2
  exact RingHom.ext fun x => (sLift A K s τK hs).apply_symm_apply x

theorem sigSpInv_sigSp : sigSpInv A K s τK hs ≫ sigSp A K s τK hs = 𝟙 _ := by
  rw [sigSp, sigSpInv, specMap_comp', ← Spec.map_id]
  congr 2
  exact RingHom.ext fun x => (sLift A K s τK hs).symm_apply_apply x

/-- `s̃` intertwines `g` and `s̃⁻¹ g s̃` on `Spec Ω`. -/
theorem sigSpInv_galSpec (g : Gal (genPt A)) :
    sigSpInv A K s τK hs ≫ galSpec (genPt A) g =
      galSpec (genPt A) ((adGal A K s τK hs).symm g) ≫ sigSpInv A K s τK hs := by
  rw [sigSpInv, galSpec, galSpec, specMap_comp', specMap_comp']
  congr 2
  refine RingHom.ext fun x => ?_
  show (sLift A K s τK hs).symm (g x) =
    (sLift A K s τK hs).symm (g (sLift A K s τK hs ((sLift A K s τK hs).symm x)))
  rw [RingEquiv.apply_symm_apply]

end Pt

section Fib

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]

omit [IsIntegrallyClosed A] [IsNoetherianRing A] in
theorem adPi_symm_genToPi1 (g : Gal (genPt A)) :
    (adPi A K s τK hs).symm (genToPi1 A K g) = genToPi1 A K ((adGal A K s τK hs).symm g) := by
  rw [MulEquiv.symm_apply_eq, ← genToPi1_adGal, MulEquiv.apply_symm_apply]

end Fib

end

end EtArithB1
end RamanujanPetersson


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

/-- **`τ̃ = sepE ∘ s̃⁻¹ ∘ sepE⁻¹`** on `Ω_genS`. -/
def tauS : (genS A).Ω ≃+* (genS A).Ω :=
  (sepE A).symm.trans ((sLift A K s τK hs).symm.trans (sepE A))

theorem tauS_symm_apply (x : (genS A).Ω) :
    (tauS A K s τK hs).symm x = sepE A (sLift A K s τK hs ((sepE A).symm x)) := rfl

include hτ in
theorem tauS_alg (a : A) :
    tauS A K s τK hs (algebraMap A (genS A).Ω (τA a)) = algebraMap A (genS A).Ω a := by
  change sepE A ((sLift A K s τK hs).symm ((sepE A).symm (algebraMap A (genS A).Ω (τA a)))) = _
  rw [sepE_symm_alg, ← sLift_iotaG A K τA s τK hs hτ a, RingEquiv.symm_apply_apply, ← sepE_symm_alg]
  exact RingEquiv.apply_symm_apply (sepE A) _

/-- `Spec(sepE⁻¹) ≫ Spec(τ̃⁻¹) = Spec s̃ ≫ Spec(sepE⁻¹)`. -/
theorem specMap_tauS_symm :
    Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (genPt A)))) ≫
      Spec.map (CommRingCat.ofHom ((tauS A K s τK hs).symm : (genS A).Ω →+* (genS A).Ω)) =
    sigSp A K s τK hs ≫ Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (genPt A)))) := by
  rw [sigSp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  change (sepE A).symm (sepE A (sLift A K s τK hs ((sepE A).symm x))) = sLift A K s τK hs ((sepE A).symm x)
  exact RingEquiv.symm_apply_apply _ _

end Tau

section Conj

end Conj

section Pts

end Pts

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_CurvB =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements

`FrobW`/`FrobCp` with the Galois elements of each step kept: along the orbit `x_j` of a `k`-point there are
`g_j ∈ Gal(η)` with `g_j(𝔓_{x_j}) = τ̃(𝔓_{x_(j+1)})` (`galB (conj g_j)`, prime condition) such that
`spK x_i ∘ orbT i x = (Φ_η g_(i-1)) ⋯ (Φ_η g_0) ∘ spK x` (`spK_orbT'`), hence at a point over `F_(q^r)` the
arithmetic Frobenius is conjugate by `spKL x` to the word `wordL (Φ_η · ρ(g_j)) r` (`spKL_conj_arithPt'`,
`charpoly_word`). `wordL f n = f (n-1) ⋯ f 0`, `map_wordL`, `wordL_succ'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

/-- `wordL f n = f (n-1) * ⋯ * f 0`. -/
def wordL {M : Type*} [Monoid M] (f : ℕ → M) : ℕ → M
  | 0 => 1
  | n + 1 => f n * wordL f n

theorem wordL_zero {M : Type*} [Monoid M] (f : ℕ → M) : wordL f 0 = 1 := rfl

theorem wordL_succ {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) : wordL f (n + 1) = f n * wordL f n := rfl

theorem wordL_succ' {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) :
    wordL f (n + 1) = wordL (fun j => f (j + 1)) n * f 0 := by
  induction n with
  | zero => simp [wordL]
  | succ n ih => rw [wordL_succ, ih, wordL_succ, mul_assoc]

theorem map_wordL {M N : Type*} [Monoid M] [Monoid N] (ψ : M →* N) (f : ℕ → M) (n : ℕ) :
    ψ (wordL f n) = wordL (fun j => ψ (f j)) n := by
  induction n with
  | zero => exact map_one ψ
  | succ n ih => rw [wordL_succ, map_mul, ih, wordL_succ]

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_C2_FrPull =====
section

/-!
# S4-EtArith-C2 I1a: Frobenius at a puncture, seen on the generic stalk of the open part

For an étale equivariant `g : Spec B ⟶ Spec A` with `g η_B = η_A` (e.g. `U = Spec k[T]_g ⊆ A¹`), a Weil sheaf
`(G, φ_G)` on `Spec A` (not necessarily lisse, e.g. `j_* (G|U)` or any `H` on `A¹`) and its pullback
`(g^*G, phiB)` (EtArith-B1 PullB0), with `P = pullGenIso : (g^*G)_η̄_B ≅ G_η̄_A`:
* `wordL_conj`: words of intertwined endomorphisms are intertwined;
* **`pull_phiG`**: `P ∘ (Φ_B ∘ ρ_B(σ)) = (Φ_A ∘ ρ_A(h · galTrX σ)) ∘ P` (B1 `phi_pull_g`, `pullGenIso_galRep`);
* **`spPull_arithPt`**: at a `k`-point `x` of `Spec A` over `F_(q^r)` (`x` need not lie in the image of `g`: a
  puncture), `P⁻¹ ∘ sp_x ∘ Frob_x = w_B ∘ P⁻¹ ∘ sp_x` with `w_B = wordL (Φ_B ∘ ρ_B(σ_j)) r` a word in the Weil
  action of `g^*G` on its own generic stalk, and EtArith-B1's prime conditions `StepCond` for `h · galTrX σ_j`
  (`galTrX` onto, e.g. open immersions: B1 `galTrX_surjective`); **`spPull_eigen`**: eigenvectors go to
  eigenvectors;
* **`spPull_fixed`**: `P⁻¹ ∘ sp_t` lands in the vectors fixed by every `σ` with `galTrX σ ∈ II A t` (inertia).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtArithB1 RamanujanPetersson.EtCompact.GalTrE RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GenTr

theorem wordL_conj {Λ : Type} [CommRing Λ] {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N]
    [Module Λ N] (P : M →ₗ[Λ] N) (f : ℕ → Module.End Λ M) (f' : ℕ → Module.End Λ N)
    (h : ∀ j v, P (f j v) = f' j (P v)) : ∀ n v, P (wordL f n v) = wordL f' n (P v)
  | 0, _ => rfl
  | n + 1, v => by
    rw [wordL_succ, wordL_succ, Module.End.mul_apply, Module.End.mul_apply, h, wordL_conj P f f' h n v]

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_EtArith_C2_JG =====
section

/-!
# S4-EtArith-C2 T4b: the pro-chart of `A'` inside the generic integral closure of `AK` (generic)

For B1's generic Sig layer (`A' ⊆ F`, `AK ⊆ FK` with `ι : K_U(AK) ≃ K_U(A')`, EtPi1Geo's `iota`/`cmp`):
`jG = sepE ∘ genEmb ∘ ι⁻¹ : K_U(A') → Ω_genS(AK)` and its restriction
`jBG : proChart A' → B = integralClosure AK Ω_genS`, with
* `jBG_alg`: on `A'` it is `A' → AK → B`;
* `jBG_cmp`: `jBG (cmp(g) • b) = galB (conj g) (jBG b)` for `g ∈ Gal(η)` (through `genToPi1`);
* `jBG_phi`: `jBG (φ • b) = twB (jBG b)` for any `s = ι⁻¹ ∘ φ ∘ ι` (`twB` = `τ̃⁻¹` on `B`, `τ̃ = tauS s`).
This is B1's `CurvD` (`jA1`, `jB`) for an arbitrary instance of the Sig layer (used for `U = A¹ ∖ Z(g)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArithC2

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtArithB1

variable (p : ℕ) [Fact p.Prime] (A' F FK AK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra.IsAlgebraic F FK] [CommRing AK] [Algebra A' AK] [Algebra AK FK] [IsScalarTower A' AK FK]
  [Algebra.IsIntegral A' AK] [IsDomain AK] [IsFractionRing AK FK]
  (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})

/-- **`J : K_U(A') → Ω_genS(AK)`**: `ι⁻¹`, `genEmb`, `sepE`. -/
def jG : maxUnram A' F →+* (genS AK).Ω :=
  (sepE AK).toRingHom.comp ((genEmb AK FK).comp
    ((iota p A' F FK AK hgen).symm : maxUnram A' F →+* maxUnram AK FK))

theorem jG_apply (y : maxUnram A' F) :
    jG p A' F FK AK hgen y = sepE AK (genEmb AK FK ((iota p A' F FK AK hgen).symm y)) := rfl

theorem jG_cmp (q : ℕ) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x)
    (σ : Gal (genPt AK)) (y : maxUnram A' F) :
    jG p A' F FK AK hgen ((cmp p A' F FK AK q hgen hq hcl (genToPi1 AK FK σ) : Pi1 A' F) y) =
      conj AK σ (jG p A' F FK AK hgen y) := by
  rw [jG_apply, cmp_apply, AlgEquiv.symm_apply_apply, genEmb_genToPi1, conj_apply, jG_apply,
    RingEquiv.symm_apply_apply]

theorem iota_symm_alg (a : A') :
    (iota p A' F FK AK hgen).symm (algebraMap A' (maxUnram A' F) a) =
      algebraMap FK (maxUnram AK FK) (algebraMap AK FK (algebraMap A' AK a)) := by
  apply Subtype.ext
  rw [coe_iota_symm]
  show iotaK F FK (algebraMap A' (AlgebraicClosure F) a) = algebraMap FK (AlgebraicClosure FK) _
  rw [IsScalarTower.algebraMap_apply A' F (AlgebraicClosure F), AlgEquiv.commutes,
    ← IsScalarTower.algebraMap_apply A' AK FK, IsScalarTower.algebraMap_apply A' F FK,
    ← IsScalarTower.algebraMap_apply F FK (AlgebraicClosure FK)]

theorem jG_alg (a : A') :
    jG p A' F FK AK hgen (algebraMap A' (maxUnram A' F) a) = algebraMap AK (genS AK).Ω (algebraMap A' AK a) := by
  rw [jG_apply, iota_symm_alg, ← iotaG_eq AK FK, ← sepE_symm_alg]
  exact RingEquiv.apply_symm_apply (sepE AK) _

theorem jG_phi (φ : Pi1 A' F) (s : maxUnram AK FK ≃+* maxUnram AK FK)
    (hsφ : ∀ y, s y = (iota p A' F FK AK hgen).symm (φ (iota p A' F FK AK hgen y))) (τK : FK ≃+* FK)
    (hs : ∀ c : FK, s (algebraMap FK (maxUnram AK FK) c) = algebraMap FK (maxUnram AK FK) (τK c))
    (y : maxUnram A' F) :
    jG p A' F FK AK hgen (φ y) = (tauS AK FK s τK hs).symm (jG p A' F FK AK hgen y) := by
  rw [tauS_symm_apply, jG_apply, jG_apply, RingEquiv.symm_apply_apply, sLift_genEmb, hsφ,
    AlgEquiv.apply_symm_apply]

/-- **`jBG : proChart A' → integralClosure AK Ω_genS`.** -/
def jBG : proChart A' F A' →+* integralClosure AK (genS AK).Ω :=
  ((jG p A' F FK AK hgen).comp (integralClosure A' (maxUnram A' F)).val.toRingHom).codRestrict
    (integralClosure AK (genS AK).Ω) fun b =>
      IsIntegral.map_of_comp_eq (algebraMap A' AK) (jG p A' F FK AK hgen)
        (RingHom.ext fun a => (jG_alg p A' F FK AK hgen a).symm) b.2

theorem jBG_coe (b : proChart A' F A') :
    ((jBG p A' F FK AK hgen b : integralClosure AK (genS AK).Ω) : (genS AK).Ω) =
      jG p A' F FK AK hgen (b : maxUnram A' F) := rfl

theorem jBG_alg (a : A') :
    jBG p A' F FK AK hgen (algebraMap A' (proChart A' F A') a) =
      algebraMap AK (integralClosure AK (genS AK).Ω) (algebraMap A' AK a) :=
  Subtype.ext (jG_alg p A' F FK AK hgen a)

theorem jBG_cmp (q : ℕ) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x)
    (σ : Gal (genPt AK)) (b : proChart A' F A') :
    jBG p A' F FK AK hgen ((cmp p A' F FK AK q hgen hq hcl (genToPi1 AK FK σ) : Pi1 A' F) • b) =
      galB (conj AK σ) (jBG p A' F FK AK hgen b) :=
  Subtype.ext (jG_cmp p A' F FK AK hgen q hq hcl σ b)

end RamanujanPetersson.EtArithC2

end

end

-- ===== S4.Def_RP_EtArith_C2_PushSt =====
section

/-!
# S4-EtArith-C2 I1a: `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` through the specialization map

For `j : U = Spec A ⟶ P¹` an open immersion, `s` a closed point, the chart `p1Chart k s : A¹ ⟶ P¹` with
`x = p1Pt k s` over `s`, `V = A¹ ×_{P¹} U` with `fst : V ⟶ A¹`, `snd : V ⟶ U`, and `G` lisse on `U`:
* `pushC j s G = fst_* snd^* G`: `j_* G` on the chart `A¹` (`res (p1Chart k s) (j_* G) ≅ pushC` by `pushResBC`);
* `eC`: the gluing `G|_V ≅ (pushC)|_V` (counit of `res ⊣ push` for `fst`), so that `spP1` of C2 SpIP applies;
* `betaC : (j_* G)_s̄ ≅ (pushC)_x̄` (`resTrIso`, `pushResBC`), and **`spP1_betaC`**: `spP1 ∘ betaC` is EtCompact's
  `stalkEquivInert'`;
* **`pushStEquiv : (pushC)_x̄ ≃ₗ (G_η̄)^{I_s}`** with **`pushStEquiv_apply`**: its underlying map is `spP1`
  (specialization `x ⇝ η` followed by `genP1`), and `spP1_pushC_bijective`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert RamanujanPetersson.EtCompact.SpPr

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)

theorem isoLE_symm_apply {M N : ModuleCat.{0} Λ} (i : M ≅ N) (y : N) : i.toLinearEquiv.symm y = i.inv.hom y := rfl

end RamanujanPetersson.EtArithC2

end


end


