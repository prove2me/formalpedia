-- Prove2me | Definitions.hex_4b.hex_94.Def_RPLib_FX_EtArithB1_010
-- name    : RPLib_FX_EtArithB1_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:56:04.036073+00:00
-- url     : https://prove2.me/theorems/4b9443e3-0996-5463-96a2-fe79b13820cd
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 010
-- statement:
--   File 010 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
--   * `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
--   * `S4.Def_RP_EtArith_B1_GenTw`: S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--   * `S4.Def_RP_Lefschetz_UnrMax`: S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`
--   * `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
--   * `S4.Def_RP_EtArith_B1_SpTwB`: S4-EtArith-B1 (8) FrobW, step F2b-4b: specialization intertwines the stalk transport with `Φ_η`
--   * `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
--   * `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_47.hex_71.Def_RPLib_FX_EtArithB1_008
import Definitions.hex_2e.hex_3f.Def_RPLib_FX_EtArithB1_009

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 010

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
* `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
* `S4.Def_RP_EtArith_B1_GenTw`: S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist
* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
* `S4.Def_RP_Lefschetz_UnrMax`: S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`
* `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
* `S4.Def_RP_EtArith_B1_SpTwB`: S4-EtArith-B1 (8) FrobW, step F2b-4b: specialization intertwines the stalk transport with `Φ_η`
* `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
* `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lefschetz_UnrIn =====
section

/-!
# S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field

`UnrIn A K Ω L`: `L` is a finite Galois subextension of `Ω/K` whose inertia groups on the integral closure of `A`
vanish. For `Ω = K̄` (`AlgebraicClosure K`) this is `unramSet A K` (`unramSet_eq_unrIn`, by `rfl`). The predicate is
transported along any `K`-isomorphism `ι : Ω₁ ≃ₐ[K] Ω₂` (`unrIn_map_iff`), and membership in `K_U` is membership
in one unramified `L` (`mem_maxUnram_iff`), so `y ∈ K_U ↔ ∃ L, UnrIn A K Ω₂ L ∧ ι y ∈ L` (`mem_maxUnram_iff_of_equiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

/-! ### Inertia transport along an equivariant ring isomorphism and a group isomorphism -/

section InertiaTransport2

end InertiaTransport2

/-! ### `UnrIn` and its transport -/

section UnrIn

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

variable {A K} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂] [Algebra A Ω₁]
  [Algebra A Ω₂] [IsScalarTower A K Ω₁] [IsScalarTower A K Ω₂]

theorem unrIn_map_iff (ι : Ω₁ ≃ₐ[K] Ω₂) (L : IntermediateField K Ω₁) :
    UnrIn A K Ω₂ (L.map (ι : Ω₁ →ₐ[K] Ω₂)) ↔ UnrIn A K Ω₁ L := by
  refine ⟨fun h => ?_, fun h => unrIn_of_algEquiv (L.equivMap (ι : Ω₁ →ₐ[K] Ω₂)) h⟩
  have h' := unrIn_of_algEquiv ((L.map (ι : Ω₁ →ₐ[K] Ω₂)).equivMap (ι.symm : Ω₂ →ₐ[K] Ω₁)) h
  rwa [map_map_symm] at h'

/-- Unramified subextensions containing a point correspond under `ι`. -/
theorem exists_unrIn_iff (ι : Ω₁ ≃ₐ[K] Ω₂) (y : Ω₁) :
    (∃ L : IntermediateField K Ω₁, UnrIn A K Ω₁ L ∧ y ∈ L) ↔
      (∃ L : IntermediateField K Ω₂, UnrIn A K Ω₂ L ∧ ι y ∈ L) := by
  constructor
  · rintro ⟨L, hL, hy⟩
    exact ⟨L.map (ι : Ω₁ →ₐ[K] Ω₂), (unrIn_map_iff ι L).2 hL, ⟨y, hy, rfl⟩⟩
  · rintro ⟨L, hL, hy⟩
    refine ⟨L.map (ι.symm : Ω₂ →ₐ[K] Ω₁), ?_, ⟨ι y, hy, by simp⟩⟩
    exact (unrIn_map_iff ι.symm L).2 hL

end UnrIn

/-! ### Membership in `K_U` -/

section MemMax

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- `y ∈ K_U` iff `ι y` lies in some `A`-unramified finite Galois subextension of `Ω/K`. -/
theorem mem_maxUnram_iff_of_equiv {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
    (ι : AlgebraicClosure K ≃ₐ[K] Ω) (y : AlgebraicClosure K) :
    y ∈ maxUnram A K ↔ ∃ L : IntermediateField K Ω, UnrIn A K Ω L ∧ ι y ∈ L := by
  rw [mem_maxUnram_iff, ← exists_unrIn_iff ι y]
  rfl

end MemMax

end

end Lefschetz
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

variable (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))

theorem sigSpInv_sigSp : sigSpInv A K s τK hs ≫ sigSp A K s τK hs = 𝟙 _ := by
  rw [sigSp, sigSpInv, specMap_comp', ← Spec.map_id]
  congr 2
  exact RingHom.ext fun x => (sLift A K s τK hs).symm_apply_apply x

include hτ in
theorem sigSpInv_comp : sigSpInv A K s τK hs ≫ (sigPt A τA).pt = (geomPtAt (genPt A)).pt := by
  have h := congrArg (fun p => sigSpInv A K s τK hs ≫ p) (sigSp_comp A K τA s τK hs hτ)
  refine h.symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun p => p ≫ (geomPtAt (genPt A)).pt) (sigSpInv_sigSp A K s τK hs)).trans ?_
  exact Category.id_comp _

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

section Main

variable {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂] [Algebra R Ω₁] [Algebra R Ω₂]
  (𝔓₁ : Ideal (integralClosure R Ω₁)) [𝔓₁.IsPrime] (𝔓₂ : Ideal (integralClosure R Ω₂)) [𝔓₂.IsPrime]
  [IsAlgClosed (Om t₁)] [IsAlgClosed (Om t₂)]
  (hκ₁ : Function.Surjective (chi t₁).hom)
  (hker₁ : RingHom.ker (chi t₁).hom = 𝔓₁.comap (algebraMap R (integralClosure R Ω₁)))
  (hκ₂ : Function.Surjective (chi t₂).hom)
  (hker₂ : RingHom.ker (chi t₂).hom = 𝔓₂.comap (algebraMap R (integralClosure R Ω₂)))
  (τt : Ω₂ ≃+* Ω₁) (hτt : ∀ r, τt (algebraMap R Ω₂ (τ r)) = algebraMap R Ω₁ r)
  (h𝔓 : ∀ (b : integralClosure R Ω₂) (b' : integralClosure R Ω₁), (b' : Ω₁) = τt b → (b ∈ 𝔓₂ ↔ b' ∈ 𝔓₁))

include hθ hτt h𝔓 in
theorem gl_tw (P : StandardEtalePair R) (a' : (geomPtAt t₁).point.fiber.obj (specE R P.Ring)) (c : P.Ring) :
    τt (gl t₂ 𝔓₂ hκ₂ hker₂ (twP τ P) (twPt τ t₁ t₂ θ hθ P a') (twE τ P c)) = gl t₁ 𝔓₁ hκ₁ hker₁ P a' c := by
  let _ : Algebra R (Om t₁) := (chi t₁).hom.toAlgebra
  let _ : Algebra R (Om t₂) := (chi t₂).hom.toAlgebra
  exact genLift_tw τ P τt hτt 𝔓₁ 𝔓₂ h𝔓 hκ₁ hker₁ hκ₂ hker₂ θ hθ (psiS t₁ P a')
    (psiS t₂ (twP τ P) (twPt τ t₁ t₂ θ hθ P a')) (psiS_twPt τ t₁ t₂ θ hθ P a') c

include hθ hτt h𝔓 in
/-- **The generic lift under the base twist `σ = Spec τ`**: `Spec τ̃ ≫ genL_{t₂}(σ^* W, b) ≫ pr₁ = genL_{t₁}(W, a)`
for the fibre point `b` of `σ^* W` lying over `θ ≫ a`. -/
theorem genL_tw (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t₁).point.fiber.obj W)
    (b : ((geomPtAt t₂).map (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).point.fiber.obj W)
    (hb : (((geomPtAt t₂).map (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).liftOf b).left =
      Spec.map (CommRingCat.ofHom θ) ≫ ((geomPtAt t₁).liftOf a).left) :
    Spec.map (CommRingCat.ofHom (τt : Ω₂ →+* Ω₁)) ≫
        genL t₂ 𝔓₂ hκ₂ hker₂ ((etPull (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).obj W)
          ((fiberMapIso (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂)).hom.app W b) ≫
        pullback.fst W.hom (Spec.map (CommRingCat.ofHom (τ : R →+* R))) =
      genL t₁ 𝔓₁ hκ₁ hker₁ W a := by
  obtain ⟨P, g, a', h⟩ := exists_std t₁ W a
  have hag : ((geomPtAt t₁).liftOf a).left = ((geomPtAt t₁).liftOf a').left ≫ g.left := by
    rw [← h]
    rfl
  have h'' : (geomPtAt t₂).point.fiber.map (twChart τ P g) (twPt τ t₁ t₂ θ hθ P a') =
      (fiberMapIso (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂)).hom.app W b := by
    apply fiber_ext
    apply pullback.hom_ext
    · have e1 := left_fiberMapIso_inv (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂) W
        ((fiberMapIso (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂)).hom.app W b)
      have e3 : (((geomPtAt t₂).map (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).liftOf b).left =
          ((geomPtAt t₂).liftOf ((fiberMapIso (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂)).hom.app
            W b)).left ≫ pullback.fst W.hom (Spec.map (CommRingCat.ofHom (τ : R →+* R))) :=
        (congrArg (fun z => (((geomPtAt t₂).map (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).liftOf z).left)
          (fiberMapIso_inv_hom (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂) W b)).symm.trans e1
      refine Eq.trans ?_ e3
      refine Eq.trans ?_ hb.symm
      change (((geomPtAt t₂).liftOf (twPt τ t₁ t₂ θ hθ P a')).left ≫ (twChart τ P g).left) ≫
        pullback.fst W.hom _ = _
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (twChart_fst τ P g)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.left) (twPt_left τ t₁ t₂ θ hθ P a')).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hag.symm)))))
    · exact (Over.w _).trans (Over.w _).symm
  rw [genL_eq t₂ 𝔓₂ hκ₂ hker₂ _ _ (twP τ P) (twChart τ P g) (twPt τ t₁ t₂ θ hθ P a') h'',
    genL_eq t₁ 𝔓₁ hκ₁ hker₁ W a P g a' h]
  have key : Spec.map (CommRingCat.ofHom (τt : Ω₂ →+* Ω₁)) ≫
      Spec.map (CommRingCat.ofHom (gl t₂ 𝔓₂ hκ₂ hker₂ (twP τ P) (twPt τ t₁ t₂ θ hθ P a')).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (twE τ P : P.Ring →+* (twP τ P).Ring)) =
      Spec.map (CommRingCat.ofHom (gl t₁ 𝔓₁ hκ₁ hker₁ P a').toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => gl_tw τ t₁ t₂ θ hθ 𝔓₁ 𝔓₂ hκ₁ hker₁ hκ₂ hker₂ τt hτt h𝔓 P a' c)
  refine (congrArg (Spec.map (CommRingCat.ofHom (τt : Ω₂ →+* Ω₁)) ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (twChart_fst τ P g)))).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ g.left) key)
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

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

-- ===== S4.Def_RP_Lefschetz_UnrMax =====
section

/-!
# S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`

* `unram_normalClosure`: the normal closure `M` of `P` is unramified as soon as every automorphism of `K̄` with
  inertial restriction to `M` fixes `P` (conjugates of an inertia element are inertial at translated primes).
* `le_maxUnram_of_unrIn` (D2): for `E ⊆ K_U` finite over `K`, every finite Galois `L'/E` unramified over `A` lies in
  `K_U` (take `N ⊇ E` in `unramSet`, `M` = normal closure of `L' ⊔ N`).
* `mem_maxUnram_iff_of_sub`: `y ∈ maxUnram A E ↔ ι y ∈ maxUnram A K` for any `ι : Ē ≃ₐ[E] K̄` (D1 + D2).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

section Max

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- (D2) For `E ⊆ K_U` finite over `K`, a finite Galois `L'/E` unramified over `A` lies in `K_U`. -/
theorem le_maxUnram_of_unrIn (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (hE : E ≤ maxUnram A K) (L' : IntermediateField E (AlgebraicClosure K))
    (hL' : UnrIn A E (AlgebraicClosure K) L') : ∀ z ∈ L', z ∈ maxUnram A K := by
  obtain ⟨N, hN, hEN⟩ := exists_unramSet_ge A K E hE
  have := hN.1
  have := hN.2.1
  have := hL'.1
  have := hL'.2.1
  have : FiniteDimensional K L' := Module.Finite.trans E L'
  have : FiniteDimensional K (L'.restrictScalars K) := inferInstanceAs (FiniteDimensional K L')
  have hsepP : L'.restrictScalars K ⊔ N ≤ separableClosure K (AlgebraicClosure K) :=
    sup_le (le_sepCl_of_unrIn A K hN hEN L') (le_separableClosure K _ N)
  have : Algebra.IsSeparable K (IntermediateField.normalClosure K ↥(L'.restrictScalars K ⊔ N) (AlgebraicClosure K)) := by
    rw [← le_separableClosure_iff]
    exact (IntermediateField.normalClosure_mono _ _ hsepP).trans
      (separableClosure.normalClosure_eq_self K _).le
  have hLM : ∀ x ∈ L', x ∈ IntermediateField.normalClosure K ↥(L'.restrictScalars K ⊔ N) (AlgebraicClosure K) := fun x hx =>
    IntermediateField.le_normalClosure _ ((le_sup_left : L'.restrictScalars K ≤ L'.restrictScalars K ⊔ N)
      ((IntermediateField.mem_restrictScalars K).2 hx))
  have hNM : N ≤ IntermediateField.normalClosure K ↥(L'.restrictScalars K ⊔ N) (AlgebraicClosure K) :=
    le_sup_right.trans (IntermediateField.le_normalClosure _)
  have hM : IntermediateField.normalClosure K ↥(L'.restrictScalars K ⊔ N) (AlgebraicClosure K) ∈ unramSet A K := by
    refine ⟨inferInstance, ⟨⟩, unram_normalClosure A K _ ?_⟩
    intro Q hQ ρ hρ
    have hfN := fix_of_unram A K hNM hN.2.2 Q ρ hρ
    have hfL := fix_of_unrIn A K L' hL' hLM Q ρ (fun x hx => hfN x (hEN hx)) hρ
    have hfix : ρ ∈ (L'.restrictScalars K ⊔ N).fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup_sup]
      exact ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
          hfL x ((IntermediateField.mem_restrictScalars K).1 hx),
        (IntermediateField.mem_fixingSubgroup_iff _ _).2 hfN⟩
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hfix
  intro z hz
  exact (mem_maxUnram_iff A K z).2 ⟨_, hM, hLM z hz⟩

end Max

end

end Lefschetz
end RamanujanPetersson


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

include k in
/-- Ring maps on `B` killing `𝔓_t` are determined on `A`. -/
theorem ringHom_eq_of_PP {L : Type*} [CommRing L] (t : Spec (CommRingCat.of A))
    (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A)))) (f₁ f₂ : integralClosure A (genS A).Ω →+* L)
    (h₁ : ∀ b ∈ PP A t, f₁ b = 0) (h₂ : ∀ b ∈ PP A t, f₂ b = 0)
    (hA : ∀ a, f₁ (algebraMap A _ a) = f₂ (algebraMap A _ a)) : f₁ = f₂ := by
  ext b
  obtain ⟨a, ha⟩ := quot_surj k A t ht b
  have e1 := h₁ _ ha
  have e2 := h₂ _ ha
  rw [map_sub, sub_eq_zero] at e1 e2
  rw [e1, e2, hA]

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


