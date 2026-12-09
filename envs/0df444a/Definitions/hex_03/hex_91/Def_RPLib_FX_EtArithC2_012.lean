-- Prove2me | Definitions.hex_03.hex_91.Def_RPLib_FX_EtArithC2_012
-- name    : RPLib_FX_EtArithC2_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T22:16:20.835415+00:00
-- url     : https://prove2.me/theorems/03915b53-a351-506d-b27d-1dbfaf85c258
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 012
-- statement:
--   File 012 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--   * `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
--   * `S4.Def_RP_EtArith_B1_SpTwB`: S4-EtArith-B1 (8) FrobW, step F2b-4b: specialization intertwines the stalk transport with `Φ_η`
--   * `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
--   * `S4.Def_RP_EtArith_B1_CurvA`: S4-EtArith-B1 (8) Curve, step C1: the twisted specialization for an explicit `g`
--   * `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
--   * `S4.Def_RP_EtArith_C2_SpFr`: S4-EtArith-C2 I2c: Frobenius equivariance of specialization (any sheaf, not only lisse ones)
--   * `S4.Def_RP_EtArith_C2_PushFr`: S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_6b.hex_55.Def_RPLib_FX_EtArithC2_001
import Definitions.hex_7a.hex_7b.Def_RPLib_FX_EtArithC2_002
import Definitions.hex_4d.hex_f7.Def_RPLib_FX_EtArithC2_003
import Definitions.hex_d6.hex_fa.Def_RPLib_FX_EtArithC2_004
import Definitions.hex_b6.hex_2d.Def_RPLib_FX_EtArithC2_005
import Definitions.hex_91.hex_1f.Def_RPLib_FX_EtArithC2_007
import Definitions.hex_75.hex_1e.Def_RPLib_FX_EtArithC2_008

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 012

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

* `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
* `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
* `S4.Def_RP_EtArith_B1_SpTwB`: S4-EtArith-B1 (8) FrobW, step F2b-4b: specialization intertwines the stalk transport with `Φ_η`
* `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
* `S4.Def_RP_EtArith_B1_CurvA`: S4-EtArith-B1 (8) Curve, step C1: the twisted specialization for an explicit `g`
* `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
* `S4.Def_RP_EtArith_C2_SpFr`: S4-EtArith-C2 I2c: Frobenius equivariance of specialization (any sheaf, not only lisse ones)
* `S4.Def_RP_EtArith_C2_PushFr`: S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly
-/

set_option autoImplicit false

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

variable (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))

include hτ in
/-- **`Spec s̃ : η̄ ⟶ σ ∘ η̄`** over `Spec A`. -/
theorem sigSp_comp : sigSp A K s τK hs ≫ (geomPtAt (genPt A)).pt = (sigPt A τA).pt := by
  show _ = (geomPtAt (genPt A)).pt ≫ (EtArithA.specAut τA).hom
  rw [← specMap_iotaG, EtArithA.specAut_hom]
  exact sigSp_comp_aux A K τA s τK hs hτ

include hτ in
theorem sigSpInv_comp : sigSpInv A K s τK hs ≫ (sigPt A τA).pt = (geomPtAt (genPt A)).pt := by
  have h := congrArg (fun p => sigSpInv A K s τK hs ≫ p) (sigSp_comp A K τA s τK hs hτ)
  refine h.symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun p => p ≫ (geomPtAt (genPt A)).pt) (sigSpInv_sigSp A K s τK hs)).trans ?_
  exact Category.id_comp _

variable (Λ : Type) [CommRing Λ]

/-- **The stalk functors at `σ ∘ η̄` and `η̄` are isomorphic** (along `Spec s̃`). -/
def stkIso : (sigPt A τA).stalkF Λ ≅ (geomPtAt (genPt A)).stalkF Λ where
  hom := EtPBC.C1.stalkMor (sigPt A τA) (geomPtAt (genPt A)) (sigSpInv A K s τK hs)
    (sigSpInv_comp A K τA s τK hs hτ) Λ
  inv := EtPBC.C1.stalkMor (geomPtAt (genPt A)) (sigPt A τA) (sigSp A K s τK hs)
    (sigSp_comp A K τA s τK hs hτ) Λ
  hom_inv_id :=
    (EtArithP.stalkMor_comp (sigPt A τA) (geomPtAt (genPt A)) (sigPt A τA) Λ (sigSpInv A K s τK hs)
      (sigSpInv_comp A K τA s τK hs hτ) (sigSp A K s τK hs) (sigSp_comp A K τA s τK hs hτ)).trans
      ((EtArithP.stalkMor_congr (sigPt A τA) (sigPt A τA) Λ (sigSp_sigSpInv A K s τK hs) _
        (Category.id_comp _)).trans (EtArithP.stalkMor_id (sigPt A τA) Λ))
  inv_hom_id :=
    (EtArithP.stalkMor_comp (geomPtAt (genPt A)) (sigPt A τA) (geomPtAt (genPt A)) Λ (sigSp A K s τK hs)
      (sigSp_comp A K τA s τK hs hτ) (sigSpInv A K s τK hs) (sigSpInv_comp A K τA s τK hs hτ)).trans
      ((EtArithP.stalkMor_congr (geomPtAt (genPt A)) (geomPtAt (genPt A)) Λ (sigSpInv_sigSp A K s τK hs) _
        (Category.id_comp _)).trans (EtArithP.stalkMor_id (geomPtAt (genPt A)) Λ))

/-- `stkIso` intertwines the actions of `g` and `s̃⁻¹ g s̃`. -/
theorem stalkAut_stkIso (g : Gal (genPt A)) :
    (sigPt A τA).stalkAut Λ (galSpec (genPt A) g)
        (EtLpsi.map_aut (EtArithA.specAut τA).hom (geomPtAt (genPt A)) (galSpec_comp (genPt A) g)) ≫
      (stkIso A K τA s τK hs hτ Λ).hom =
      (stkIso A K τA s τK hs hτ Λ).hom ≫ (geomPtAt (genPt A)).stalkAut Λ
        (galSpec (genPt A) ((adGal A K s τK hs).symm g)) (galSpec_comp (genPt A) _) := by
  exact (EtArithP.stalkMor_comp (sigPt A τA) (sigPt A τA) (geomPtAt (genPt A)) Λ (galSpec (genPt A) g)
      (EtLpsi.map_aut (EtArithA.specAut τA).hom (geomPtAt (genPt A)) (galSpec_comp (genPt A) g))
      (sigSpInv A K s τK hs) (sigSpInv_comp A K τA s τK hs hτ)).trans
    ((EtArithP.stalkMor_congr (sigPt A τA) (geomPtAt (genPt A)) Λ (sigSpInv_galSpec A K s τK hs g) _ _).trans
      (EtArithP.stalkMor_comp (sigPt A τA) (geomPtAt (genPt A)) (geomPtAt (genPt A)) Λ (sigSpInv A K s τK hs)
        (sigSpInv_comp A K τA s τK hs hτ) (galSpec (genPt A) ((adGal A K s τK hs).symm g))
        (galSpec_comp (genPt A) _)).symm)

/-- `σ^* ⋙ (-)_η̄ ≅ (-)_η̄`. -/
def eNat : pull (EtArithA.specAut τA).hom Λ ⋙ (geomPtAt (genPt A)).stalkF Λ ≅ (geomPtAt (genPt A)).stalkF Λ :=
  pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt (genPt A)) ≪≫ stkIso A K τA s τK hs hτ Λ

/-- **`eG : (σ^*G)_η̄ ≅ G_η̄`**. -/
def eG (G : EtSh Λ (Spec (CommRingCat.of A))) :
    stalk Λ ((pull (EtArithA.specAut τA).hom Λ).obj G) (genPt A) ≅ stalk Λ G (genPt A) :=
  (eNat A K τA s τK hs hτ Λ).app G

theorem eG_hom (G : EtSh Λ (Spec (CommRingCat.of A))) :
    (eG A K τA s τK hs hτ Λ G).hom =
      (pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt (genPt A))).hom.app G ≫
        (stkIso A K τA s τK hs hτ Λ).hom.app G := rfl

/-- **`eG (g · v) = (s̃⁻¹ g s̃) · eG v`** for `g ∈ Gal(η)`. -/
theorem galRep_eG (G : EtSh Λ (Spec (CommRingCat.of A))) (g : Gal (genPt A))
    (v : stalk Λ ((pull (EtArithA.specAut τA).hom Λ).obj G) (genPt A)) :
    (eG A K τA s τK hs hτ Λ G).hom.hom (galRep Λ ((pull (EtArithA.specAut τA).hom Λ).obj G) (genPt A) g v) =
      galRep Λ G (genPt A) ((adGal A K s τK hs).symm g) ((eG A K τA s τK hs hτ Λ G).hom.hom v) := by
  have h1 := EtLpsi.stalkAut_pullStalkIso (Λ := Λ) (EtArithA.specAut τA).hom (geomPtAt (genPt A))
    (galSpec_comp (genPt A) g) G
  have h2 := congrArg (fun t => NatTrans.app t G) (stalkAut_stkIso A K τA s τK hs hτ Λ g)
  simp only [NatTrans.comp_app] at h2
  have key : ((geomPtAt (genPt A)).stalkAut Λ (galSpec (genPt A) g) (galSpec_comp (genPt A) g)).app
        ((pull (EtArithA.specAut τA).hom Λ).obj G) ≫ (eG A K τA s τK hs hτ Λ G).hom =
      (eG A K τA s τK hs hτ Λ G).hom ≫ ((geomPtAt (genPt A)).stalkAut Λ
        (galSpec (genPt A) ((adGal A K s τK hs).symm g)) (galSpec_comp (genPt A) _)).app G := by
    rw [eG_hom, ← Category.assoc, h1, Category.assoc, h2, Category.assoc]
  exact congrArg (fun m => m.hom v) key

end Pt

section Fib

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]

/-- **PI1-SIGMA (ii)**: `fibRep (σ^*G) h ≅ fibRep G (s⁻¹ h s)` through `eG`, for `h ∈ π₁(Spec A)`. -/
theorem fibRep_eG (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) (h : Pi1 A K)
    (v : stalk Λ ((pull (EtArithA.specAut τA).hom Λ).obj G) (genPt A)) :
    (eG A K τA s τK hs hτ Λ G).hom.hom
        (EssSurj.fibRep A K ((pull (EtArithA.specAut τA).hom Λ).obj G) (IsLisse.pull _ hG) h v) =
      EssSurj.fibRep A K G hG ((adPi A K s τK hs).symm h) ((eG A K τA s τK hs hτ Λ G).hom.hom v) := by
  obtain ⟨g, rfl⟩ := genToPi1_surjective A K h
  rw [EssSurj.fibRep_genToPi1, adPi_symm_genToPi1, EssSurj.fibRep_genToPi1]
  exact galRep_eG A K τA s τK hs hτ Λ G g v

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

end Tau

section Conj

end Conj

section Pts

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

variable (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (t₁ t₂ : Spec (CommRingCat.of A)) (ht₁ : IsClosed ({t₁} : Set (Spec (CommRingCat.of A))))
  (ht₂ : IsClosed ({t₂} : Set (Spec (CommRingCat.of A)))) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τA r))

/-- The `σ`-twisted prime `τ̃(𝔓_{t₂})` over `t₁`. -/
abbrev P1 : Ideal (integralClosure A (genS A).Ω) :=
  twIdeal τA (tauS A K s τK hs) (tauS_alg A K τA s τK hs hτ) (PP A t₂)

include hθ in
theorem P1_ker : RingHom.ker (chi t₁).hom = (P1 A K τA s τK hs hτ t₂).comap (algebraMap A (integralClosure A (genS A).Ω)) :=
  ker_tw τA (tauS A K s τK hs) (tauS_alg A K τA s τK hs hτ) (PP A t₂) (chi t₁).hom (chi t₂).hom θ hθ (PP_ker A t₂)

include hθ in
/-- An `A`-automorphism of `Ω_genS` carrying `𝔓_{t₁}` to `τ̃(𝔓_{t₂})` is a `conj g`. -/
theorem exists_conj_P1 : ∃ g : Gal (genPt A), ∀ b, b ∈ PP A t₁ ↔ galB (conj A g) b ∈ P1 A K τA s τK hs hτ t₂ :=
  @exists_conj_of_primes A _ _ _ (PP A t₁) (P1 A K τA s τK hs hτ t₂) (PP_isPrime A t₁)
    (twIdeal_isPrime τA (tauS A K s τK hs) (tauS_alg A K τA s τK hs hτ) (PP A t₂))
    ((PP_ker A t₁).symm.trans (P1_ker A K τA s τK hs hτ t₁ t₂ θ hθ))

end Pts

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_Phi =====
section

/-!
# S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`

FibSig's setting (`σ = specAut τA` on `Spec A`, `s` semilinear over `τK`, `eG : (σ^*G)_η̄ ≅ G_η̄`), and a lisse
sheaf `G` with a Weil structure `φG : σ^*G ≅ G` (the fields of EtArith-A's `WeilSh`):
* **`phiIso` / `PhiU`**: `Φ_η := φ_η̄ ∘ e_G⁻¹ ∈ GL(G_η̄)`; `rhoU = ρ_geo` (`fibRep`) with values in `GL(G_η̄)`;
* **`phi_fibRep`**: `Φ_η ρ_geo(g) = ρ_geo(s g s⁻¹) Φ_η`, i.e. `Φ ρ(g) Φ⁻¹ = ρ(Ad(σ̃) g)` (`PhiU_conj`);
* **`GamGeo = ρ_geo(π₁)`, `GamG = ⟨GamGeo, Φ_η⟩`**: `GamGeo_normal` (normal in `GamG`), `mem_GamG_iff`
  (`GamG = GamGeo · Φ_η^ℤ`), `isCyclic_GamG_quot` (`GamG / GamGeo` cyclic, generated by `Φ_η`);
* instance links: `adPi_sigTA1/2` (`Ad(s)` for `s = sigTA1/2 φ` is `adSigA1/2 φ` of PI1-SIGMA (i)).
Group theory (`supZpow`, `mem_sup_zpowers_iff`, `normal_sup_zpowers`, `isCyclic_sup_zpowers_quot`,
`mem_normalizer_range`) is generic.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open AlgebraicGeometry CategoryTheory EtSheaves EtSheaves.GenBr

noncomputable section

section Grp

end Grp

section Phi

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  (G : EtSh Λ (Spec (CommRingCat.of A))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)

/-- **The Weil Frobenius `Φ_η := φ_η̄ ∘ e_G⁻¹`** on the generic geometric stalk. -/
def phiIso : stalk Λ G (genPt A) ≅ stalk Λ G (genPt A) :=
  (eG A K τA s τK hs hτ Λ G).symm ≪≫ ((geomPtAt (genPt A)).stalkF Λ).mapIso φG

theorem phiIso_hom_apply (v : stalk Λ G (genPt A)) :
    (phiIso A K τA s τK hs hτ Λ G φG).hom.hom v =
      EtCompact.gs A φG.hom ((eG A K τA s τK hs hτ Λ G).inv.hom v) := rfl

/-- **`Φ_η ∈ GL(G_η̄)`**. -/
def PhiU : (Module.End Λ (stalk Λ G (genPt A)))ˣ where
  val := (phiIso A K τA s τK hs hτ Λ G φG).hom.hom
  inv := (phiIso A K τA s τK hs hτ Λ G φG).inv.hom
  val_inv := LinearMap.ext fun v => modIso_hom_inv (phiIso A K τA s τK hs hτ Λ G φG) v
  inv_val := LinearMap.ext fun v => modIso_inv_hom (phiIso A K τA s τK hs hτ Λ G φG) v

theorem coe_PhiU : ((PhiU A K τA s τK hs hτ Λ G φG : (Module.End Λ (stalk Λ G (genPt A)))ˣ) :
    Module.End Λ (stalk Λ G (genPt A))) = (phiIso A K τA s τK hs hτ Λ G φG).hom.hom := rfl

variable [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- **`Φ_η ρ_geo(s⁻¹ h s) = ρ_geo(h) Φ_η`**. -/
theorem phi_fibRep_symm (hG : IsLisse Λ G) (h : Pi1 A K) (v : stalk Λ G (genPt A)) :
    (phiIso A K τA s τK hs hτ Λ G φG).hom.hom (EssSurj.fibRep A K G hG ((adPi A K s τK hs).symm h) v) =
      EssSurj.fibRep A K G hG h ((phiIso A K τA s τK hs hτ Λ G φG).hom.hom v) := by
  have h1 := fibRep_eG A K τA s τK hs hτ Λ G hG h ((eG A K τA s τK hs hτ Λ G).inv.hom v)
  rw [modIso_hom_inv (eG A K τA s τK hs hτ Λ G) v] at h1
  rw [phiIso_hom_apply, phiIso_hom_apply, ← h1, modIso_inv_hom]
  exact EtCompact.fibRep_natural A K (IsLisse.pull _ hG) hG φG.hom h _

/-- **`Φ_η ρ_geo(g) = ρ_geo(s g s⁻¹) Φ_η`**. -/
theorem phi_fibRep (hG : IsLisse Λ G) (g : Pi1 A K) (v : stalk Λ G (genPt A)) :
    (phiIso A K τA s τK hs hτ Λ G φG).hom.hom (EssSurj.fibRep A K G hG g v) =
      EssSurj.fibRep A K G hG (adPi A K s τK hs g) ((phiIso A K τA s τK hs hτ Λ G φG).hom.hom v) := by
  have h1 := phi_fibRep_symm A K τA s τK hs hτ Λ G φG hG (adPi A K s τK hs g) v
  rwa [MulEquiv.symm_apply_apply] at h1

/-- **`Φ_η ρ(g) Φ_η⁻¹ = ρ(Ad(s) g)`** in `GL(G_η̄)`. -/
theorem PhiU_conj (hG : IsLisse Λ G) (g : Pi1 A K) :
    PhiU A K τA s τK hs hτ Λ G φG * rhoU A K Λ G hG g =
      rhoU A K Λ G hG (adPi A K s τK hs g) * PhiU A K τA s τK hs hτ Λ G φG :=
  Units.ext (LinearMap.ext fun v => phi_fibRep A K τA s τK hs hτ Λ G φG hG g v)

end Phi

section Links

open Polynomial

end Links

section Links2

open Polynomial

end Links2

end

end EtArithB1
end RamanujanPetersson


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

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  (G : EtSh Λ (Spec (CommRingCat.of A)))

theorem eG_inv_apply (v : stalk Λ G (genPt A)) :
    (eG A K τA s τK hs hτ Λ G).inv.hom v =
      ((pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt (genPt A))).inv.app G).hom
        (((EtPBC.C1.stalkMor (geomPtAt (genPt A)) (sigPt A τA) (sigSp A K s τK hs)
          (sigSp_comp A K τA s τK hs hτ) Λ).app G).hom v) := rfl

end Inv

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (t₁ t₂ : Spec (CommRingCat.of A)) (ht₁ : IsClosed ({t₁} : Set (Spec (CommRingCat.of A))))
  (ht₂ : IsClosed ({t₂} : Set (Spec (CommRingCat.of A)))) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τA r)) (Λ : Type) [CommRing Λ]

omit [Algebra k A] [Algebra.FiniteType k A] [IsIntegrallyClosed A] in
/-- **Germs under `Φ_η ∘ g`**. -/
theorem phi_galRep_germ (G : EtSh Λ (Spec (CommRingCat.of A)))
    (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (g : Gal (genPt A))
    (W : (Spec (CommRingCat.of A)).Etale) (b : (geomPtAt (genPt A)).point.fiber.obj W) (z : G.obj.obj (op W)) :
    (phiIso A K τA s τK hs hτ Λ G φG).hom.hom
        (galRep Λ G (genPt A) g (((geomPtAt (genPt A)).point.toPresheafFiber W b G.obj).hom z)) =
      ((geomPtAt (genPt A)).point.toPresheafFiber ((etPull (EtArithA.specAut τA).hom).obj W)
        ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt (genPt A))).hom.app W
          ((EtPBC.C1.ptMor (geomPtAt (genPt A)) (sigPt A τA) (sigSp A K s τK hs)
            (sigSp_comp A K τA s τK hs hτ)).hom.app W ((EtSheaves.galAct (genPt A) g).app W b))) G.obj).hom
        ((φG.hom.hom.app (op ((etPull (EtArithA.specAut τA).hom).obj W))).hom
          (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z)) := by
  have h0 := EtSheaves.galRep_germ (Λ := Λ) (F := G) (x := genPt A) (σ := g) (U := W) (a := b) (z := z)
  have h1 := EtPBC.C1.stalkMor_germ (geomPtAt (genPt A)) (sigPt A τA) (sigSp A K s τK hs)
    (sigSp_comp A K τA s τK hs hτ) Λ G W ((EtSheaves.galAct (genPt A) g).app W b) z
  have h2 := EtArithP.pullStalkIso_inv_germ (EtArithA.specAut τA).hom (geomPtAt (genPt A)) G W
    ((EtPBC.C1.ptMor (geomPtAt (genPt A)) (sigPt A τA) (sigSp A K s τK hs)
      (sigSp_comp A K τA s τK hs hτ)).hom.app W ((EtSheaves.galAct (genPt A) g).app W b)) z
  have h3 := EtArithP.stalkF_map_germ (geomPtAt (genPt A)) φG.hom ((etPull (EtArithA.specAut τA).hom).obj W)
    ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt (genPt A))).hom.app W
      ((EtPBC.C1.ptMor (geomPtAt (genPt A)) (sigPt A τA) (sigSp A K s τK hs)
        (sigSp_comp A K τA s τK hs hτ)).hom.app W ((EtSheaves.galAct (genPt A) g).app W b)))
    (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z)
  exact (congrArg (fun v => (phiIso A K τA s τK hs hτ Λ G φG).hom.hom v) h0.symm).trans
    ((congrArg (fun v => (((geomPtAt (genPt A)).stalkF Λ).map φG.hom).hom
      (((pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt (genPt A))).inv.app G).hom v)) h1).trans
    ((congrArg (fun v => (((geomPtAt (genPt A)).stalkF Λ).map φG.hom).hom v) h2).trans h3))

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

end Pt

section Red

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

theorem exists_redP (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A)))) :
    ∃ red : integralClosure A (genS A).Ω →+* k, (∀ b ∈ PP A (ptCtr x), red b = 0) ∧
      ∀ a, red (algebraMap A _ a) = pre k A x a := by
  let q := Ideal.quotientMap (PP A (ptCtr x)) (algebraMap A (integralClosure A (genS A).Ω)) le_rfl
  have hq : Function.Bijective q := by
    refine ⟨Ideal.quotientMap_injective, fun y => ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := quot_surj k A (ptCtr x) hc b
    exact ⟨Ideal.Quotient.mk _ a, by rw [Ideal.quotientMap_mk]; exact (Ideal.Quotient.eq.mpr ha).symm⟩
  let e := RingEquiv.ofBijective q hq
  have hker : ∀ a ∈ (PP A (ptCtr x)).comap (algebraMap A (integralClosure A (genS A).Ω)), pre k A x a = 0 :=
    fun a ha => by rw [← RingHom.mem_ker, ker_pre, PP_ker]; exact ha
  let xb := Ideal.Quotient.lift _ (pre k A x) hker
  refine ⟨xb.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk _)), fun b hb => ?_, fun a => ?_⟩
  · show xb (e.symm (Ideal.Quotient.mk _ b)) = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem (I := PP A (ptCtr x))).mpr hb, map_zero, map_zero]
  · have h1 : e.symm (Ideal.Quotient.mk _ (algebraMap A _ a)) = Ideal.Quotient.mk _ a := by
      rw [RingEquiv.symm_apply_eq]
      show Ideal.Quotient.mk _ (algebraMap A _ a) = q (Ideal.Quotient.mk _ a)
      rw [Ideal.quotientMap_mk]
    show xb (e.symm (Ideal.Quotient.mk _ (algebraMap A _ a))) = _
    rw [h1]
    rfl

/-- **The residue map at a `k`-point**: `B → k`, killing `𝔓_{ptCtr x}`, `pre x` on `A`. -/
def redP (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A)))) : integralClosure A (genS A).Ω →+* k :=
  (exists_redP k A x hc).choose

theorem redP_PP (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A)))) (b : integralClosure A (genS A).Ω)
    (hb : b ∈ PP A (ptCtr x)) : redP k A x hc b = 0 :=
  (exists_redP k A x hc).choose_spec.1 b hb

theorem redP_alg (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A)))) (a : A) :
    redP k A x hc (algebraMap A _ a) = pre k A x a :=
  (exists_redP k A x hc).choose_spec.2 a

theorem redP_congr {x x' : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)} (h : x = x')
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A))))
    (hc' : IsClosed ({ptCtr x'} : Set (Spec (CommRingCat.of A)))) : redP k A x hc = redP k A x' hc' := by
  subst h
  rfl

/-- **One step**: `redP y' ∘ γ = τk ∘ redP y` for `γ` `τA`-semilinear with `γ 𝔓_y ⊆ 𝔓_y'`. -/
theorem redP_step (τk : k ≃+* k) (τA : A ≃+* A) (y y' : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hc : IsClosed ({ptCtr y} : Set (Spec (CommRingCat.of A))))
    (hc' : IsClosed ({ptCtr y'} : Set (Spec (CommRingCat.of A))))
    (hpre : ∀ a, pre k A y' (τA a) = τk (pre k A y a))
    (γ : integralClosure A (genS A).Ω →+* integralClosure A (genS A).Ω)
    (hγA : ∀ a, γ (algebraMap A _ a) = algebraMap A _ (τA a))
    (hγP : ∀ b ∈ PP A (ptCtr y), γ b ∈ PP A (ptCtr y')) (b : integralClosure A (genS A).Ω) :
    redP k A y' hc' (γ b) = τk (redP k A y hc b) := by
  have h := ringHom_eq_of_PP k A (ptCtr y) hc ((redP k A y' hc').comp γ) ((τk : k →+* k).comp (redP k A y hc))
    (fun b hb => by rw [RingHom.comp_apply, redP_PP k A y' hc' _ (hγP b hb)])
    (fun b hb => by rw [RingHom.comp_apply, redP_PP k A y hc b hb, map_zero])
    (fun a => by rw [RingHom.comp_apply, RingHom.comp_apply, hγA, redP_alg, redP_alg, hpre]; rfl)
  exact RingHom.congr_fun h b

/-- **Along the orbit**: `redP x_n ∘ γ_(n-1) ∘ ⋯ ∘ γ_0 = τk^n ∘ redP x`. -/
theorem redP_chain (τk : k ≃+* k) (τA : A ≃+* A) (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hC : ∀ j, IsClosed ({ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j)} :
      Set (Spec (CommRingCat.of A))))
    (γ : ℕ → integralClosure A (genS A).Ω →+* integralClosure A (genS A).Ω)
    (hγA : ∀ j a, γ j (algebraMap A _ a) = algebraMap A _ (τA a))
    (N : ℕ) (hγP : ∀ j < N, ∀ b ∈ PP A (ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j)),
      γ j b ∈ PP A (ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x (j + 1)))) :
    ∀ n ≤ N, ∀ b : integralClosure A (genS A).Ω,
    redP k A (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x n) (hC n) (chainF (fun j => ⇑(γ j)) n b) =
      ((τk : k →+* k) ^ n) (redP k A x (hC 0) b) := by
  intro n
  induction n with
  | zero => intro _ b; rfl
  | succ n ih =>
    intro hn b
    rw [chainF_succ, redP_step k A τk τA _ _ (hC n) (hC (n + 1)) (pre_orbitPt k A τk τA x n) (γ n) (hγA n)
      (hγP n hn), ih (Nat.le_of_succ_le hn), pow_succ']
    rfl

end Red

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_CurvA =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C1: the twisted specialization for an explicit `g`

`fib_tw` / `sp_stkTg` with the Galois element given: any `g ∈ Gal(η)` with `g(𝔓_{t₁}) = τ̃(𝔓_{t₂})`
(`b ∈ 𝔓_{t₁} ↔ g•b ∈ P1`) satisfies `sp_{t₂} ∘ T = Φ_η ∘ g ∘ sp_{t₁}` (`fib_tw_of`, `sp_stkTg_of`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtSpecial

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (t₁ t₂ : Spec (CommRingCat.of A)) (ht₁ : IsClosed ({t₁} : Set (Spec (CommRingCat.of A))))
  (ht₂ : IsClosed ({t₂} : Set (Spec (CommRingCat.of A)))) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τA r)) (Λ : Type) [CommRing Λ]

include hθ hτ in
/-- `fib_tw` for a given `g` with `g(𝔓_{t₁}) = τ̃(𝔓_{t₂})`. -/
theorem fib_tw_of (g : Gal (genPt A))
    (hg : ∀ b, b ∈ PP A t₁ ↔ galB (conj A g) b ∈ P1 A K τA s τK hs hτ t₂) :
    ∀ (W : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt t₁).point.fiber.obj W),
    (spEta k A t₂ ht₂).hom.app ((etPull (EtArithA.specAut τA).hom).obj W)
      ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt t₂)).hom.app W
        ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
          (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a)) =
    (fiberMapIso (EtArithA.specAut τA).hom (geomPtAt (genPt A))).hom.app W
      ((EtPBC.C1.ptMor (geomPtAt (genPt A)) (sigPt A τA) (sigSp A K s τK hs) (sigSp_comp A K τA s τK hs hτ)).hom.app W
        ((EtSheaves.galAct (genPt A) g).app W ((spEta k A t₁ ht₁).hom.app W a))) := by
  have := isAlgClosed_Om k A t₁ ht₁
  have := isAlgClosed_Om k A t₂ ht₂
  intro W a
  apply fiber_ext
  apply pullback.hom_ext
  · have hb := EtArithP.liftOf_ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
      (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ) W a
    have key := genL_tw τA t₁ t₂ θ hθ (P1 A K τA s τK hs hτ t₂) (PP A t₂) (chi_surjective k A t₁ ht₁)
      (P1_ker A K τA s τK hs hτ t₁ t₂ θ hθ) (chi_surjective k A t₂ ht₂) (PP_ker A t₂) (tauS A K s τK hs)
      (tauS_alg A K τA s τK hs hτ)
      (fun b b' h => mem_twIdeal_iff τA (tauS A K s τK hs) (tauS_alg A K τA s τK hs hτ) (PP A t₂) b b' h) W a _ hb
    have hc := genL_conj t₁ (PP A t₁) (chi_surjective k A t₁ ht₁) (PP_ker A t₁) (P1 A K τA s τK hs hτ t₂)
      (P1_ker A K τA s τK hs hτ t₁ t₂ θ hθ) (conj A g) hg W a
    have key' : genL t₂ (PP A t₂) (chi_surjective k A t₂ ht₂) (PP_ker A t₂)
        ((etPull (EtArithA.specAut τA).hom).obj W)
        ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt t₂)).hom.app W
          ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
            (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a)) ≫
        pullback.fst W.hom (EtArithA.specAut τA).hom =
        Spec.map (CommRingCat.ofHom ((tauS A K s τK hs).symm : (genS A).Ω →+* (genS A).Ω)) ≫
          genL t₁ (P1 A K τA s τK hs hτ t₂) (chi_surjective k A t₁ ht₁) (P1_ker A K τA s τK hs hτ t₁ t₂ θ hθ) W a :=
      specMap_cancel _ key
    have eL := spEta_left k A t₂ ht₂ ((etPull (EtArithA.specAut τA).hom).obj W)
      ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt t₂)).hom.app W
        ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
          (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a))
    have eR := (EtArithP.liftOf_fMI_hom_fst (EtArithA.specAut τA).hom (geomPtAt (genPt A)) W _).trans
      ((EtArithP.liftOf_ptMor (geomPtAt (genPt A)) (sigPt A τA) (sigSp A K s τK hs)
        (sigSp_comp A K τA s τK hs hτ) W _).trans
        (congrArg (sigSp A K s τK hs ≫ ·) ((EtSheaves.galAct_left (genPt A) g W _).trans
          (congrArg (galSpec (genPt A) g ≫ ·) (spEta_left k A t₁ ht₁ W a)))))
    refine Eq.trans ?_ eR.symm
    rw [eL]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (key'.trans (congrArg (_ ≫ ·) hc.symm))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (specMap_tauS_symm A K s τK hs)).trans
      ((Category.assoc _ _ _).trans (congrArg (sigSp A K s τK hs ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ genL t₁ (PP A t₁) (chi_surjective k A t₁ ht₁) (PP_ker A t₁) W a)
          (conj_left A g).symm).trans (Category.assoc _ _ _))))))
  · exact (Over.w _).trans (Over.w _).symm

include hθ hτ in
/-- `sp_stkTg` for a given `g` with `g(𝔓_{t₁}) = τ̃(𝔓_{t₂})`. -/
theorem sp_stkTg_of (g : Gal (genPt A))
    (hg : ∀ b, b ∈ PP A t₁ ↔ galB (conj A g) b ∈ P1 A K τA s τK hs hτ t₂) :
    ∀ (G : EtSh Λ (Spec (CommRingCat.of A)))
    (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (x : stalk Λ G t₁),
    (spMap k A t₂ ht₂ G).hom ((stkTg A τA t₁ t₂ θ hθ Λ G φG).hom x) =
      (phiIso A K τA s τK hs hτ Λ G φG).hom.hom (galRep Λ G (genPt A) g ((spMap k A t₁ ht₁ G).hom x)) := by
  have hg := fib_tw_of k A K τA s τK hs hτ t₁ t₂ ht₁ ht₂ θ hθ g hg
  intro G φG x
  obtain ⟨j, z, rfl⟩ := EtPBC.C1.exists_germ (geomPtAt t₁) G.obj x
  refine (congrArg (spMap k A t₂ ht₂ G).hom (stkTg_germ A τA t₁ t₂ θ hθ Λ G φG j.1 j.2 z)).trans
    ((spMap_germ k A t₂ ht₂ G _ _ _).trans (Eq.trans ?_
      (congrArg (fun v => (phiIso A K τA s τK hs hτ Λ G φG).hom.hom (galRep Λ G (genPt A) g v))
        (spMap_germ k A t₁ ht₁ G j.1 j.2 z)).symm))
  refine Eq.trans ?_ (phi_galRep_germ A K τA s τK hs hτ Λ G φG g j.1 _ z).symm
  exact congrArg (fun p => ((geomPtAt (genPt A)).point.toPresheafFiber ((etPull (EtArithA.specAut τA).hom).obj j.1)
    p G.obj).hom ((φG.hom.hom.app (op ((etPull (EtArithA.specAut τA).hom).obj j.1))).hom
      (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z))) (hg j.1 j.2)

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtArithP

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsNoetherianRing A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K]
  [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (τk : k ≃+* k) (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)

variable (hG : IsLisse Λ G)

/-- The prime condition of step `j` along the orbit of `x`. -/
def StepCond (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) (gs : ℕ → Gal (genPt A)) (j : ℕ) : Prop :=
  ∀ b, b ∈ PP A (ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j)) ↔
    galB (conj A (gs j)) b ∈ P1 A K τA s τK hs hτ (ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x (j + 1)))

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_C2_SpFr =====
section

/-!
# S4-EtArith-C2 I2c: Frobenius equivariance of specialization (any sheaf, not only lisse ones)

For a Weil sheaf `(G, φ_G)` on `Spec A` (`A` a finite type domain over `k = k̄`; no lisse-ness) and a `k`-point `x`
over `F_(q^r)` (`IsPtOver r x`) whose orbit points are separated and closed:
* `phiG g = Φ_η ∘ ρ(g)` for `g ∈ Gal(η)` (`Φ_η = phiIso`, EtArith-B1's Weil action on `G_η̄`);
* **`spK_orbT_gen`**: `sp_{x_i} ∘ orbT i x = phiG g_(i-1) ⋯ phiG g_0 ∘ sp_x` with B1's prime conditions `StepCond`;
* **`spK_arithPt_gen`**: `sp_x ∘ Frob_x = w ∘ sp_x` with `w = wordL (phiG ∘ g) r` (EtArith-P's arithmetic
  Frobenius `arithPtL`); **`spK_eigen`**: `sp_x` maps `c`-eigenvectors of `Frob_x` to `c`-eigenvectors of `w`.
This is B1's `spK_orbT'` / `spKL_conj_arithPt'` without the lisse hypothesis (`sp_x` need not be bijective).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB1

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsNoetherianRing A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K]
  [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (τk : k ≃+* k) (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)

/-- `Φ_η ∘ ρ(g)` on `G_η̄`. -/
def phiG (g : Gal (genPt A)) : Module.End Λ (stalk Λ G (genPt A)) :=
  (phiIso A K τA s τK hs hτ Λ G φG).hom.hom ∘ₗ galRep Λ G (genPt A) g

theorem phiG_apply (g : Gal (genPt A)) (v : stalk Λ G (genPt A)) :
    phiG A K τA s τK hs hτ Λ G φG g v = (phiIso A K τA s τK hs hτ Λ G φG).hom.hom (galRep Λ G (genPt A) g v) :=
  rfl

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_EtArith_C2_PushFr =====
section

/-!
# S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly

Setting of C2 SpIP: `j : U = Spec A ⟶ P¹` open, `s` closed with chart `A¹ = Spec k[X]` and `p1Pt k s`, `H` on the
chart, `G` lisse on `U`, `e : G|_V ≅ H|_V`; now `H` carries a Weil structure `φH` for `σ = specAut τA` on `A¹`, and
`x : Spec k ⟶ A¹` is a `k`-point over `F_(q^r)` centred at `p1Pt k s`.
* `kSt : H_{kPt x} ≅ H_{p1Pt k s}` (`kPtStalkIso`), `spP1_kSt`: `spP1 ∘ kSt = genP1 ∘ sp_x` (B1 `spK`);
* `frobGen = genP1 ∘ Φ_H ∘ genP1⁻¹` on `G_η̄` and `genP1_phiG`: `genP1 ∘ (Φ_H ρ_H(g)) = frobGen ρ_G(θ g) ∘ genP1`
  (`θ = thetaP1 j s`, so the geometric part acts through `Gal(η_U)` and `π₁(U)`);
* **`spP1_arithPt`**: `spP1 (Frob_x y) = w (spP1 y)`, `w = ∏_{i<r} frobGen ∘ ρ_G(θ g_i)`, with EtArith-B1's
  Frobenius conditions `StepCond` for the `g_i` at `x` (any `H`, I2 + Frobenius);
* **I1 for `j_* G`** (`H = pushC j s G`, `e = eC`, any Weil structure `φ` on it): `pushKEquiv :
  (j_* G)_{kPt x} ≃ₗ (G_η̄)^{I_s}` (bijective: C2 PushSt) and **`pushSt_arithPt`**: it carries `Frob_x` to `w`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtSpecial RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtArithP

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  (H : EtSh Λ (A1 k)) (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
  (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)

variable (K0 : Type) [Field K0] [Algebra (Polynomial k) K0] [IsFractionRing (Polynomial k) K0]
  (τA : Polynomial k ≃+* Polynomial k) (s0 : maxUnram (Polynomial k) K0 ≃+* maxUnram (Polynomial k) K0)
  (τK : K0 ≃+* K0)
  (hs0 : ∀ c : K0, s0 (algebraMap K0 (maxUnram (Polynomial k) K0) c) =
    algebraMap K0 (maxUnram (Polynomial k) K0) (τK c))
  (hτ : ∀ a : Polynomial k, τK (algebraMap (Polynomial k) K0 a) = algebraMap (Polynomial k) K0 (τA a))
  (τk : k ≃+* k) (φH : (pull (EtArithA.specAut τA).hom Λ).obj H ≅ H)

/-- **The Frobenius of `H` on `G_η̄`**: `genP1 ∘ Φ_H ∘ genP1⁻¹` (`Φ_H` = EtArith-B1 `phiIso` on `H_η̄`). -/
def frobGen : Module.End Λ (stalk Λ G (GenBr.genPt A)) :=
  (genP1 j s H G e).hom.hom ∘ₗ (EtArithB1.phiIso (Polynomial k) K0 τA s0 τK hs0 hτ Λ H φH).hom.hom ∘ₗ
    (genP1 j s H G e).inv.hom

/-- **`genP1 ∘ (Φ_H ∘ ρ_H(g)) = (frobGen ∘ ρ_G(θ g)) ∘ genP1`.** -/
theorem genP1_phiG (g : Gal (GenBr.genPt (Polynomial k))) (m : stalk Λ H (GenBr.genPt (Polynomial k))) :
    (genP1 j s H G e).hom.hom (phiG (Polynomial k) K0 τA s0 τK hs0 hτ Λ H φH g m) =
      frobGen j s H G e K0 τA s0 τK hs0 hτ φH
        (galRep Λ G (GenBr.genPt A) (thetaP1 j s g) ((genP1 j s H G e).hom.hom m)) := by
  rw [phiG_apply, frobGen, LinearMap.comp_apply, LinearMap.comp_apply, ← genP1_galRep, iso_inv_hom_apply]

/-- The Frobenius word on `G_η̄`: `∏_{i<r} frobGen ∘ ρ_G(θ g_i)`. -/
abbrev frobWord (gs : ℕ → Gal (GenBr.genPt (Polynomial k))) (r : ℕ) : Module.End Λ (stalk Λ G (GenBr.genPt A)) :=
  EtArithB1.wordL (fun i => frobGen j s H G e K0 τA s0 τK hs0 hτ φH ∘ₗ
    galRep Λ G (GenBr.genPt A) (thetaP1 j s (gs i))) r

/-! ### I1 for `j_* G` -/

end RamanujanPetersson.EtArithC2

end


end


