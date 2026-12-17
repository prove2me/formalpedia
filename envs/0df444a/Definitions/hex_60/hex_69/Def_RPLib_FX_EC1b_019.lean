-- Prove2me | Definitions.hex_60.hex_69.Def_RPLib_FX_EC1b_019
-- name    : RPLib_FX_EC1b_019
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:00:07.253486+00:00
-- url     : https://prove2.me/theorems/60699fda-df02-5c17-8c0c-5efc56ed4dfd
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 019
-- statement:
--   File 019 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
--   * `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
--   * `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
--   * `S4.Def_RP_EtArith_C1_SigE`: S4-EtArith-C1, R3b (SigE): the generic-stalk comparison `Θ` for `e^*` over `σ = specAut τA`
--   * `S4.Def_RP_EtArith_C1_SigR`: S4-EtArith-C1, R3b-2 (SigR): the relative class of `σ^* S` is the `(adPi⁻¹, ψ)`-twist (boundary as `BdSig`)
--   * `S4.Def_RP_EtArith_C1_ArA1`: S4-EtArith-C1, R5c (ArA1): B1's arithmetic representation on `π₁(R_fin, 𝔽_q(T))`
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_91.hex_1f.Def_RPLib_FX_EtArithC2_007
import Definitions.hex_45.hex_b0.Def_RPLib_FX_EC1b_002
import Definitions.hex_92.hex_e6.Def_RPLib_FX_EC1b_004
import Definitions.hex_b7.hex_54.Def_RPLib_FX_EC1b_007
import Definitions.hex_6c.hex_8f.Def_RPLib_FX_EC1b_008
import Definitions.hex_1e.hex_f6.Def_RPLib_FX_EC1b_010

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 019

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
* `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
* `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
* `S4.Def_RP_EtArith_C1_SigE`: S4-EtArith-C1, R3b (SigE): the generic-stalk comparison `Θ` for `e^*` over `σ = specAut τA`
* `S4.Def_RP_EtArith_C1_SigR`: S4-EtArith-C1, R3b-2 (SigR): the relative class of `σ^* S` is the `(adPi⁻¹, ψ)`-twist (boundary as `BdSig`)
* `S4.Def_RP_EtArith_C1_ArA1`: S4-EtArith-C1, R5c (ArA1): B1's arithmetic representation on `π₁(R_fin, 𝔽_q(T))`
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

variable (Λ : Type) [CommRing Λ]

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

-- ===== S4.Def_RP_EtArith_B1_ExtH =====
section

/-!
# S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)

For a lisse Weil sheaf `(G, φ_G)` on `A^1_k` (resp. `A^2_k`), `Λ` finite and a Frobenius lift
`φ ∈ π₁(A^1_{𝔽_q})` (resp. `A^2`), with the Weil structure taken along `σ̃ = sigTA1 φ` (resp. `sigTA2 φ`):
**`rhoArA1`** (resp. `rhoArA2`) `: π₁(A^1_{𝔽_q}) →* GL(G_η̄)` is the unique hom with open kernel with
`ρ ∘ cmp = ρ_geo` (`rhoArA1_cmp`) and `ρ(φ) = Φ_η` (`rhoArA1_phi`); `isOpen_ker_rhoArA1`,
`rhoArA1_unique`. Generic inputs: `isOpen_ker_rhoU`, `finite_units_stalk`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPi1Geo

section Gen

end Gen

section A1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ)
  (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of k[X])))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G)

theorem phiA1_conj (g : Pi1 k[X] FK) :
    PhiU k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ G φG * rhoU k[X] FK Λ G hG g =
      rhoU k[X] FK Λ G hG ((adSigA1 p Fq k FK φ).toMulEquiv g) *
        PhiU k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ G φG := by
  rw [PhiU_conj, adPi_sigTA1]
  rfl

/-- **The arithmetic monodromy representation** `π₁(A^1_{𝔽_q}) →* GL(G_η̄)` of `(G, φ_G)` (finite `Λ`). -/
def rhoArA1 : Pi1 Fq[X] (RatFunc Fq) →* (Module.End Λ (stalk Λ G (genPt k[X])))ˣ :=
  haveI := finite_units_stalk k[X] Λ G hG
  ExtG.extRep (cmpA1 p Fq k FK) φ (adSigA1 p Fq k FK φ).toMulEquiv (cmpA1_adSigA1 p Fq k FK φ)
    (rhoU k[X] FK Λ G hG) (PhiU k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ G φG)
    (phiA1_conj p Fq k FK φ τA τK hs hτ Λ G φG hG) (isOpen_ker_rhoU k[X] FK Λ G hG)
    (ExtF.OM Fq[X] (RatFunc Fq) Fq) (fun _ hM => ExtF.isOpen_OM _ _ Fq hM)
    (fun _ hM => ExtF.geo_le_OM _ _ Fq hM) (degA1 p Fq φ hφ) (ExtF.dense_geo_frob _ _ Fq hφ)

/-- `ρ ∘ cmp = ρ_geo`. -/
theorem rhoArA1_cmp (g : Pi1 k[X] FK) :
    rhoArA1 p Fq k FK φ hφ τA τK hs hτ Λ G φG hG (cmpA1 p Fq k FK g) = rhoU k[X] FK Λ G hG g :=
  haveI := finite_units_stalk k[X] Λ G hG
  ExtG.extRep_cmp _ _ _ _ _ _ _ _ _ _ _ _ _ g

/-- `ρ(φ) = Φ_η`. -/
theorem rhoArA1_phi :
    rhoArA1 p Fq k FK φ hφ τA τK hs hτ Λ G φG hG φ = PhiU k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ G φG :=
  haveI := finite_units_stalk k[X] Λ G hG
  ExtG.extRep_phi _ _ _ _ _ _ _ _ _ _ _ _ _

end A1

section A2

end A2

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_C1_SigE =====
section

/-!
# S4-EtArith-C1, R3b (SigE): the generic-stalk comparison `Θ` for `e^*` over `σ = specAut τA`

`j : Spec A ⟶ Y` an open immersion, `e : Y ≅ Y` with `j ≫ e = σ ≫ j` (`σ = specAut τA`):
* `resPullSig : e^* ⋙ res_j ≅ res_j ⋙ σ^*` (`pullIsoRes`, `pullCompIso'`);
* `Th X : (res_j e^* X)_η̄ ≅ (res_j X)_η̄` (`resPullSig`, then B1's `eG`);
* `Th_natural` (in `X`) and **`Th_fibRep`**: `Θ (fibRep h v) = fibRep (adPi⁻¹ h) (Θ v)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithB1

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  {Y : Scheme.{0}} (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j] (e : Y ≅ Y)
  (hU : j ≫ e.hom = (EtArithA.specAut τA).hom ≫ j)

/-- **`Θ (fibRep h v) = fibRep (adPi⁻¹ h) (Θ v)`**. -/
theorem Th_fibRep [IsIntegrallyClosed A] [IsNoetherianRing A] (X : EtSh Λ Y) (hX : IsLisse Λ ((res j Λ).obj X))
    (hX' : IsLisse Λ ((res j Λ).obj ((pull e.hom Λ).obj X))) (h : Pi1 A K)
    (v : stalk Λ ((res j Λ).obj ((pull e.hom Λ).obj X)) (genPt A)) :
    (Th A K τA s τK hs hτ Λ j e hU X).hom.hom (EssSurj.fibRep A K _ hX' h v) =
      EssSurj.fibRep A K _ hX ((adPi A K s τK hs).symm h) ((Th A K τA s τK hs hτ Λ j e hU X).hom.hom v) := by
  change (eG A K τA s τK hs hτ Λ ((res j Λ).obj X)).hom.hom
      (gs A ((resPullSig A τA Λ j e hU).hom.app X) (EssSurj.fibRep A K _ hX' h v)) = _
  rw [fibRep_natural A K hX' (IsLisse.pull _ hX), fibRep_eG]
  rfl

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_SigR =====
section

/-!
# S4-EtArith-C1, R3b-2 (SigR): the relative class of `σ^* S` is the `(adPi⁻¹, ψ)`-twist (boundary as `BdSig`)

`c = P1.cptOf j`, `d = P1.cptOfSig τ j σ hU` (`σ = specAut τA`), `W` a Weil sheaf on `(U, σ)`, `X₁ = c.ext (cut univ W.G)`.
For `S₀ : 0 → X₁ → X₂ → Λ → 0` and `S₁ : 0 → X₁ → eP^* X₂ → Λ → 0` with first map `trW⁻¹ ≫ eP^* f`:
* `psiM`/`psiW`: `ψ = a ∘ (res trW) ∘ Θ_{X₁}⁻¹ ∘ a⁻¹` on `G_η̄`;
* `sigR_hi` (`Θ_{X₂}⁻¹ ∘ i₀ = i₁ ∘ ψ`), `sigR_hρ` (`Θ_{X₂}⁻¹ (ρ₀ (adPi⁻¹ g) v) = ρ₁ g (Θ_{X₂}⁻¹ v)`);
* **`relE_sig`**: under `BdSig` (`w'₁ b = Θ_{X₂}⁻¹ (ρ₀ (h_b) w'₀ (τ_b))`), `relE (cE S₁)` is the class of
  `twP adPi⁻¹ ψ ρ τ_B h_B (relPair of cE S₀)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA

variable {k : Type} [Field k] [IsAlgClosed k] (τ : k ≃+* k)
  (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (hU : j ≫ (sigP1 τ).hom = (specAut τA).hom ≫ j) (W : WeilSh Λ (P1.cptOfSig τ j (specAut τA) hU).eX)

variable {X₂ : EtSh Λ (CurveHn.P1.cptOf j).P}
  (f : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G) ⟶ X₂) (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P)
  (zero : f ≫ g = 0) (hS0 : (ShortComplex.mk f g zero).ShortExact)
  {f1 : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G) ⟶ (pull (sigP1 τ).hom Λ).obj X₂}
  {g1 : (pull (sigP1 τ).hom Λ).obj X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P} {zero1 : f1 ≫ g1 = 0}
  (hS1 : (ShortComplex.mk f1 g1 zero1).ShortExact)

/-- **`Θ_{X₂}⁻¹ (ρ₀ (adPi⁻¹ g) v) = ρ₁ g (Θ_{X₂}⁻¹ v)`.** -/
theorem sigR_hρ [IsIntegrallyClosed A] [IsNoetherianRing A] (hG : IsLisse Λ W.G) (g' : Pi1 A K)
    (v : stalk Λ ((res j Λ).obj X₂) (genPt A)) :
    (Th A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂).inv.hom (EssSurj.fibRep A K _ ((cE j f g zero hS0).hP hG)
      ((EtArithB1.adPi A K s τK hs).symm g') v) =
      EssSurj.fibRep A K _ ((cE j f1 g1 zero1 hS1).hP hG) g' ((Th A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂).inv.hom v) := by
  have h1 := Th_fibRep A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂ ((cE j f g zero hS0).hP hG)
    ((cE j f1 g1 zero1 hS1).hP hG) g' ((Th A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂).inv.hom v)
  have hv : (Th A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂).hom.hom
      ((Th A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂).inv.hom v) = v := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]
  rw [hv] at h1
  rw [← h1, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id, ModuleCat.hom_id, LinearMap.id_apply]

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_ArA1 =====
section

/-!
# S4-EtArith-C1, R5c (ArA1): B1's arithmetic representation on `π₁(R_fin, 𝔽_q(T))`

For a lisse Weil sheaf `(G, φ_G)` on `A¹_k` (finite `Λ`) and a Frobenius lift `φ ∈ π₁(A¹_{𝔽_q})`:
* **`rhoR`**: `rhoArA1 ∘ pi1Congr⁻¹`, a representation of `π₁(R_fin, 𝔽_q(T))` on `G_η̄`;
* `rhoR_phiG`, **`rhoR_comp`**: `rhoR ∘ phiG = fibRep` (`ρ ∘ cmp = ρ_geo`);
* **`rhoR_Psi`**: `rhoR (pi1Congr φ) = Φ_η` (`(phiIso ..).hom`);
* **`hα_A1`**: `cmpR (Ad(σ̃)⁻¹ x) = Ψ⁻¹ (cmpR x) Ψ` for `Ψ = pi1Congr φ` (from PI1-SIGMA (i) `cmpA1_adSigA1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtArithB1
  RamanujanPetersson.EtPi1Geo RamanujanPetersson.Lefschetz Polynomial Places

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ)
  (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of k[X])))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G)

/-- **B1's arithmetic representation on `π₁(R_fin, 𝔽_q(T))`**: `rhoArA1 ∘ pi1Congr⁻¹`. -/
def rhoR : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (stalk Λ G (genPt k[X])) :=
  (Units.coeHom (Module.End Λ (stalk Λ G (genPt k[X])))).comp
    ((rhoArA1 p Fq k FK φ hφ τA τK hs hτ Λ G φG hG).comp
      (pi1Congr (hU Fq)).symm.toMulEquiv.toMonoidHom)

theorem rhoR_apply (g : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) :
    rhoR p Fq k FK φ hφ τA τK hs hτ Λ G φG hG g =
      (rhoArA1 p Fq k FK φ hφ τA τK hs hτ Λ G φG hG ((pi1Congr (hU Fq)).symm g) :
        Module.End Λ (stalk Λ G (genPt k[X]))) := rfl

/-- `ρ ∘ cmp = ρ_geo` on `π₁(R_fin)`. -/
theorem rhoR_phiG (g : Pi1 k[X] FK) :
    rhoR p Fq k FK φ hφ τA τK hs hτ Λ G φG hG (phiG p Fq k FK g) = EssSurj.fibRep k[X] FK G hG g := by
  rw [rhoR_apply, phiG_eq, ContinuousMulEquiv.symm_apply_apply, rhoArA1_cmp, coe_rhoU]

theorem rhoR_comp :
    (rhoR p Fq k FK φ hφ τA τK hs hτ Λ G φG hG).comp (phiG p Fq k FK) = EssSurj.fibRep k[X] FK G hG :=
  MonoidHom.ext (rhoR_phiG p Fq k FK φ hφ τA τK hs hτ Λ G φG hG)

/-- `ρ(Ψ) = Φ_η` for `Ψ = pi1Congr φ`. -/
theorem rhoR_Psi :
    rhoR p Fq k FK φ hφ τA τK hs hτ Λ G φG hG (pi1Congr (hU Fq) φ) =
      (phiIso k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ G φG).hom.hom := by
  rw [rhoR_apply, ContinuousMulEquiv.symm_apply_apply, rhoArA1_phi, coe_PhiU]

end RamanujanPetersson.EtArithC1

end


end


