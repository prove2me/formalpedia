-- Prove2me | Definitions.hex_6c.hex_8f.Def_RPLib_FX_EC1b_008
-- name    : RPLib_FX_EC1b_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:30:30.7046+00:00
-- url     : https://prove2.me/theorems/6c8fd859-b66a-5702-8c7e-c09566174e20
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 008
-- statement:
--   File 008 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSpecial_Sp`: S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves
--   * `S4.Def_RP_EtArith_B1_SigInst`: S4-EtArith-B1, PI1-SIGMA instances: `σ̃` extends the coefficientwise Frobenius `τ_K` (A¹, A², generic)
--   * `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
--   * `S4.Def_RP_EtArith_C1_PsiK`: S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'
--   * `S4.Def_RP_EtArith_C1b_ResPull`: S4-EtArith-C1b, (O1) sub-target S3, step 1: **`resFib` against `pullStalkIso` under `pullIsoRes`**
--   * `S4.Def_RP_EtArith_C1b_ResSq`: S4-EtArith-C1b, (O1) sub-target S3, step 3: **stalk transport in `resTrIso` form**
--   * `S4.Def_RP_EtArith_C1b_S2R`: S4-EtArith-C1b, (O1) sub-target S2 in `resTrIso`/`pushResBC` form
--   * `S4.Def_RP_EtArith_C1b_Grp`: S4-Degeneration, C1G 1/15: **generic group lemmas** for the general boundary hypothesis (task 036)
--   * `S4.Def_RP_EtArith_C1_RelEPhi`: S4-EtArith-C1, R1c (RelEPhi): `Φ [E] = relE E` for ANY extension `0 → X₁ → E → Λ_{P¹} → 0`
--   * `S4.Def_RP_EtArith_C1_ArA1`: S4-EtArith-C1, R5c (ArA1): B1's arithmetic representation on `π₁(R_fin, 𝔽_q(T))`
--   * `S4.Def_RP_EtArith_B1_CurvD`: S4-EtArith-B1 (8) Curve, step C4: the pro-chart of `A¹_{𝔽_q}` inside the generic integral closure
--   * `S4.Def_RP_EtArith_C1b_Frob`: S4-Degeneration, C1G 2/15: **`FrobSpec` on `A¹` as a stabiliser condition at `∞`** (task steps (1), (5))
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_d6.hex_fa.Def_RPLib_FX_EtArithC2_004
import Definitions.hex_f1.hex_dd.Def_RPLib_FX_EtCupA_006
import Definitions.hex_b6.hex_39.Def_RPLib_FX_FourC_004

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 008

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSpecial_Sp`: S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves
* `S4.Def_RP_EtArith_B1_SigInst`: S4-EtArith-B1, PI1-SIGMA instances: `σ̃` extends the coefficientwise Frobenius `τ_K` (A¹, A², generic)
* `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
* `S4.Def_RP_EtArith_C1_PsiK`: S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'
* `S4.Def_RP_EtArith_C1b_ResPull`: S4-EtArith-C1b, (O1) sub-target S3, step 1: **`resFib` against `pullStalkIso` under `pullIsoRes`**
* `S4.Def_RP_EtArith_C1b_ResSq`: S4-EtArith-C1b, (O1) sub-target S3, step 3: **stalk transport in `resTrIso` form**
* `S4.Def_RP_EtArith_C1b_S2R`: S4-EtArith-C1b, (O1) sub-target S2 in `resTrIso`/`pushResBC` form
* `S4.Def_RP_EtArith_C1b_Grp`: S4-Degeneration, C1G 1/15: **generic group lemmas** for the general boundary hypothesis (task 036)
* `S4.Def_RP_EtArith_C1_RelEPhi`: S4-EtArith-C1, R1c (RelEPhi): `Φ [E] = relE E` for ANY extension `0 → X₁ → E → Λ_{P¹} → 0`
* `S4.Def_RP_EtArith_C1_ArA1`: S4-EtArith-C1, R5c (ArA1): B1's arithmetic representation on `π₁(R_fin, 𝔽_q(T))`
* `S4.Def_RP_EtArith_B1_CurvD`: S4-EtArith-B1 (8) Curve, step C4: the pro-chart of `A¹_{𝔽_q}` inside the generic integral closure
* `S4.Def_RP_EtArith_C1b_Frob`: S4-Degeneration, C1G 2/15: **`FrobSpec` on `A¹` as a stabiliser condition at `∞`** (task steps (1), (5))
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSpecial_Sp =====
section

/-!
# S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves

`k` algebraically closed, `A` a finitely generated `k`-domain, `t` a closed point of `X = Spec A`, `η` its generic
point and `spEta k A t ht : η̄ ⟶ t̄` the specialization morphism of points (S4-EtCompact SpGerm).

* `spMap k A t ht F : F_t̄ ⟶ F_η̄` (the stalk map of `spEta`), `spMap_germ`, **`spMap_natural`** (natural in `F`).
* **`spMap_bijective`**: bijective once `F` is locally constant at `t` (`LisseAt`, e.g. `IsLisse.lisseAt`).
* **`spIso k A t ht F hF : F_t̄ ≃ₗ[Λ] F_η̄`** (named, `LinearEquiv.ofBijective` of `spMap`), `spIso_apply`,
  **`spIso_natural`**, `spIsoM` (the `ModuleCat` iso), `cospIso` (`F_t̄ ≃ F_t̄'` for two closed points).
* `galRep_II` (the decomposition group `II A t` acts trivially on `F_η̄`), **`fibRep_spIso`** / `fibRep_II`
  (`π₁`-equivariance: `fibRep (genToPi1 σ)` fixes `F_η̄` for `σ ∈ II A t`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace RamanujanPetersson.EtSpecial

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

theorem spMap_germ (F : EtSh Λ (Spec (CommRingCat.of A))) (W : (Spec (CommRingCat.of A)).Etale)
    (a : (geomPtAt t).point.fiber.obj W) (y : F.obj.obj (op W)) :
    (spMap k A t ht F).hom (((geomPtAt t).point.toPresheafFiber W a F.obj).hom y) =
      ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber W ((spEta k A t ht).hom.app W a) F.obj).hom y :=
  sheafFiber_germ (spEta k A t ht) F W a y

section Pi1

end Pi1

end RamanujanPetersson.EtSpecial

end


end

-- ===== S4.Def_RP_EtArith_B1_SigInst =====
section

/-!
# S4-EtArith-B1, PI1-SIGMA instances: `σ̃` extends the coefficientwise Frobenius `τ_K` (A¹, A², generic)

Generic (S4-EtPi1Geo's `Cmp` setting with `AK ⊆ FK` a fraction field and a coefficient field `k → AK`,
`k` algebraically closed): for `τA : AK ≃+* AK` acting on `k` as `x ↦ x^(p^n)` and fixing `A'`,
* `tauK τA : FK ≃+* FK` (`IsFractionRing.ringEquivOfRingEquiv`), `tauK_algebraMap`;
* `thetaK`: `tauK` is `F`-linear; `thetaK_const`: it is the `p^n`-power on the constants of `FK`;
* **`sigT_hs`**: for a Frobenius lift `φ ∈ π₁(A')` (`IsFrobLift A' F (p^n) φ`), `σ̃ := sigT φ` extends `tauK`:
  `σ̃ (c) = τ_K(c)` on `FK`. This is the semilinearity hypothesis `hs` of `GalConj`/`FibSig` (PI1-SIGMA (ii)).
Instances: `A¹` (`τA1 = mapEquiv (frobK k p r)`, EtArith-A's `sigA1`), `A²` (`τA2 = mapEquiv (mapEquiv ...)`):
`sigTA1/2`, `adSigA1/2`, **`cmpA1_adSigA1`**, **`cmpA2_adSigA2`** (PI1-SIGMA (i)), `sigTA1/2_hs`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial

noncomputable section

section TauK

end TauK

section Gen

end Gen

section Frob

end Frob

section A1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

/-- **`σ̃` on `maxUnram k[X] FK`** for `φ ∈ π₁(Fq[X])`: `ι⁻¹ ∘ φ ∘ ι` (`sigT`). -/
def sigTA1 (φ : Pi1 Fq[X] (RatFunc Fq)) : maxUnram k[X] FK ≃+* maxUnram k[X] FK :=
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  (sigT p Fq[X] (RatFunc Fq) FK k[X] (hgen_A1 Fq k FK p) φ).toRingEquiv

omit [IsAlgClosed k] in
theorem sigTA1_symm (φ : Pi1 Fq[X] (RatFunc Fq)) (y : maxUnram k[X] FK) :
    (sigTA1 p Fq k FK φ).symm y = sigTA1 p Fq k FK φ⁻¹ y := by
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  exact sigT_symm_eq p Fq[X] (RatFunc Fq) FK k[X] (hgen_A1 Fq k FK p) φ y

/-- **`Ad(σ̃)` on `π₁(k[X])`**: `g ↦ σ̃ g σ̃⁻¹` (`adSig`). -/
def adSigA1 (φ : Pi1 Fq[X] (RatFunc Fq)) : Pi1 k[X] FK ≃ₜ* Pi1 k[X] FK :=
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  adSig p Fq[X] (RatFunc Fq) FK k[X] (Fintype.card Fq) (hgen_A1 Fq k FK p) (hq_A1 Fq p) (hcl_A1 k FK p) φ

theorem adSigA1_apply (φ : Pi1 Fq[X] (RatFunc Fq)) (g : Pi1 k[X] FK) (y : maxUnram k[X] FK) :
    adSigA1 p Fq k FK φ g y = sigTA1 p Fq k FK φ (g ((sigTA1 p Fq k FK φ).symm y)) := by
  rw [sigTA1_symm]
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  exact adSig_apply p Fq[X] (RatFunc Fq) FK k[X] (Fintype.card Fq) (hgen_A1 Fq k FK p) (hq_A1 Fq p) (hcl_A1 k FK p) φ g y

/-- **PI1-SIGMA (i) for `A¹`**: `cmp (σ̃ g σ̃⁻¹) = φ · cmp g · φ⁻¹`. -/
theorem cmpA1_adSigA1 (φ : Pi1 Fq[X] (RatFunc Fq)) (g : Pi1 k[X] FK) :
    (cmpA1 p Fq k FK (adSigA1 p Fq k FK φ g) : Pi1 Fq[X] (RatFunc Fq)) =
      φ * (cmpA1 p Fq k FK g : Pi1 Fq[X] (RatFunc Fq)) * φ⁻¹ := by
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  exact cmp_adSig' p Fq[X] (RatFunc Fq) FK k[X] (Fintype.card Fq) (hgen_A1 Fq k FK p) (hq_A1 Fq p) (hcl_A1 k FK p) φ g

end A1

section A2

end A2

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

end Phi

section Links

open Polynomial

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

/-- For `s = sigTA1 φ`, FibSig's `Ad(s)` is PI1-SIGMA (i)'s `adSigA1 φ`. -/
theorem adPi_sigTA1 (φ : Pi1 Fq[X] (RatFunc Fq)) (τK : FK ≃+* FK)
    (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
      algebraMap FK (maxUnram k[X] FK) (τK c)) (g : Pi1 k[X] FK) :
    adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs g = adSigA1 p Fq k FK φ g :=
  AlgEquiv.ext fun y => (adSigA1_apply p Fq k FK φ g y).symm

end Links

section Links2

open Polynomial

end Links2

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_C1_PsiK =====
section

/-!
# S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'

* `trI_sig`: `trI` of `P1.cptOfSig` is `e^*(pushId) ≫ pushId⁻¹` (`bcCell_id`);
* `trW_cBiso`: `trW ≫ cBiso = e^*(cBiso) ≫ trJ_G ≫ j_!(φ)`;
* `aP := pullIsoRes ≪≫ res(cAiso) ≪≫ aIso : j^* X₁ ≅ G`, `aP_hom`, `aP_inv` (through `cBiso` and the unit);
* `keyP` (KEY'): `σ^*(aP⁻¹) ≫ sqQ ≫ j^*(trW) ≫ aP = φ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelDat
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtArithA
  RamanujanPetersson.EtLeray

section Gen

/-- Generic tail of `trW_cBiso` (`Q ≅ 𝟭`, `E` the pull along `σ`, `L` the extension by zero). -/
theorem trWc_gen {D C' : Type*} [Category D] [Category C'] (Q E : D ⥤ D) (L : C' ⥤ D) (pI : Q ≅ 𝟭 D)
    {x c d : C'} {g i : D} (tJF : E.obj (L.obj x) ⟶ L.obj c) (l1 : c ⟶ d) (l2 : d ⟶ x) (lcu : L.obj x ⟶ g)
    (tJG : E.obj g ⟶ i) (lφ : i ⟶ g) (lscu : L.obj c ⟶ i) (hn : E.map lcu ≫ tJG = tJF ≫ lscu)
    (hm : L.map l1 ≫ L.map l2 ≫ lcu = lscu ≫ lφ) :
    E.map (pI.hom.app (L.obj x)) ≫ pI.inv.app (E.obj (L.obj x)) ≫ Q.map tJF ≫ (L ⋙ Q).map l1 ≫
      (L ⋙ Q).map l2 ≫ pI.hom.app (L.obj x) ≫ lcu = E.map (pI.hom.app (L.obj x) ≫ lcu) ≫ tJG ≫ lφ := by
  rw [E.map_comp]
  simp only [Functor.comp_map, Category.assoc, NatTrans.naturality_assoc, Functor.id_map,
    Iso.inv_hom_id_app_assoc]
  rw [hm, reassoc_of% hn]

end Gen

section Key

end Key

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1b_ResPull =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S3, step 1: **`resFib` against `pullStalkIso` under `pullIsoRes`**

For étale `g : U ⟶ X`, a geometric point `t` of `U` and `F` on `X`:
  `resFib g t F ∘ (pullIsoRes g).hom_t ∘ (pullStalkIso g t)⁻¹ = id`  on `F_{t.map g}`.
This lets the `pullStalkIso` form of the chart square (`c1g_stalkTr_chart1`) be moved to the `resTrIso` form
used by `spHom'`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves

universe u

section ResPull

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g] (t : GeomPt U) (Λ : Type u) [CommRing Λ]

/-- The point identity behind the germ computation: the counit carries the lifted pulled-back point back. -/
theorem c1g_fiber_counit_liftX (W : X.Etale) (a : (t.map g).point.fiber.obj W) :
    (t.map g).point.fiber.map ((etCompAdj g).counit.app W)
        (liftX g t ((fiberMapIso g t).hom.app W a)) = a := by
  apply CategoryTheory.Over.OverMorphism.ext
  have h := congrArg CommaMorphism.left ((CategoryTheory.Over.mapPullbackAdj g).homEquiv_counit
    (g := (CategoryTheory.Over.mapPullbackAdj g).homEquiv (CategoryTheory.Over.mk t.pt)
      ((Scheme.Etale.forget X).obj W) a))
  have h0 := congrArg CommaMorphism.left (((CategoryTheory.Over.mapPullbackAdj g).homEquiv
    (CategoryTheory.Over.mk t.pt) ((Scheme.Etale.forget X).obj W)).symm_apply_apply a)
  refine Eq.trans ?_ (h0.symm.trans h).symm
  simp [liftX, fiberMapIso, etCompAdj, GeomPt.map, GeomPt.point, Scheme.pointSmallEtale,
    Adjunction.compCoyonedaIso, etPullForgetIso, MorphismProperty.Over.mapPullbackAdj]
  rfl

/-- **`resFib ∘ (pullIsoRes)_t ∘ (pullStalkIso)⁻¹ = id`** on `F_{t.map g}` (elementwise). -/
theorem c1g_resFib_pullIsoRes (F : EtSh Λ X) (x : ((t.map g).stalkF Λ).obj F) :
    (resFib g t Λ F).hom (((t.stalkF Λ).map ((pullIsoRes g Λ).hom.app F)).hom
      (((pullStalkIso g Λ t).inv.app F).hom x)) = x := by
  obtain ⟨j, z, rfl⟩ := EtPBC.C1.exists_germ (t.map g) F.obj x
  have h1 := EtArithP.pullStalkIso_inv_germ g t F j.1 j.2 z
  erw [h1]
  erw [GrothendieckTopology.Point.toPresheafFiber_naturality_apply]
  erw [EtPBC.EtMV.pbSec_res]
  erw [resFib_germ]
  erw [GrothendieckTopology.Point.toPresheafFiber_w_apply]
  rw [c1g_fiber_counit_liftX]
  rfl
-- real mathematics assumed here: none

/-- **`resTrIso` in `pullStalkIso` form**: `resTrIso ∘ (pullIsoRes)_ȳ ∘ (pullStalkIso)⁻¹` is the point iso
`ptIsoSheafFiber (eO g y)⁻¹ : F_{ȳ.map g} ≅ F_{g y}` (elementwise). -/
theorem c1g_resTrIso_pullIsoRes {V : Scheme.{u}} (i : V ⟶ X) [IsOpenImmersion i] (y : V) (F : EtSh Λ X)
    (x : (((geomPtAt y).map i).stalkF Λ).obj F) :
    (EtCompact.GalTr.resTrIso i y Λ F).hom.hom ((((geomPtAt y).stalkF Λ).map ((pullIsoRes i Λ).hom.app F)).hom
      (((pullStalkIso i Λ (geomPtAt y)).inv.app F).hom x)) =
      ((ptIsoSheafFiber Λ (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO i y))).inv.app F).hom x := by
  rw [EtCompact.GalTr.resTrIso_hom]
  exact congrArg (fun v => ((ptIsoSheafFiber Λ (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO i y))).inv.app F).hom v)
    (c1g_resFib_pullIsoRes i (geomPtAt y) Λ F x)
-- real mathematics assumed here: none

end ResPull

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_ResSq =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S3, step 3: **stalk transport in `resTrIso` form**

For an open immersion `c : A ⟶ P`, automorphism-squares `c ≫ eP = eA ≫ c`, a point `y : A` and a lift `ℓ` of `eA`
at `ȳ`, the lift `σO := eO⁻¹ ≫ ℓ ≫ eO` of `eP` at `c y` (`c1gSigO`) satisfies: stalk transport along `σO` on `P`,
read through `resTrIso c y` and `pullIsoRes`, is the stalk transport along `ℓ` on `A` followed by `Mate.sqQ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP

universe u

section ResSq

variable {A P : Scheme.{u}} (c : A ⟶ P) [IsOpenImmersion c] (y : A)

variable {eP : P ⟶ P} {eA : A ⟶ A}
  {ℓ : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of (geomPtAt y).Ω)}

variable (Λ : Type u) [CommRing Λ]

theorem c1g_iso_inv_hom_apply {M N : ModuleCat.{u} Λ} (e : M ≅ N) (v : M) : e.inv.hom (e.hom.hom v) = v := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.hom_inv_id, ModuleCat.hom_id, LinearMap.id_apply]

/-- `resTrIso⁻¹` then `pullIsoRes⁻¹` is `pullStalkIso⁻¹` after the point iso (elementwise). -/
theorem c1g_pullIsoRes_resTrIso_inv (F : EtSh Λ P) (v : (((geomPtAt y).map c).stalkF Λ).obj F) :
    (((geomPtAt y).stalkF Λ).map ((pullIsoRes c Λ).inv.app F)).hom
        ((EtCompact.GalTr.resTrIso c y Λ F).inv.hom
          (((ptIsoSheafFiber Λ (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO c y))).inv.app F).hom v)) =
      ((pullStalkIso c Λ (geomPtAt y)).inv.app F).hom v := by
  rw [← c1g_resTrIso_pullIsoRes Λ c y F v, c1g_iso_inv_hom_apply]
  exact c1g_iso_inv_hom_apply Λ (((geomPtAt y).stalkF Λ).mapIso ((pullIsoRes c Λ).app F)) _

-- real mathematics assumed here: none

end ResSq

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_S2R =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S2 in `resTrIso`/`pushResBC` form

For an open immersion `c : V ⟶ P`, a map `j : U ⟶ P`, automorphisms `eP eU eV eB` compatible with the pullback square
of `c` and `j`, a point `y : V` and a lift `ℓ` of `eV` at `ȳ`: the stalk transport of `x ∈ (j_* G)_{c y}` along
`c1gSigO c y ℓ`, followed by the base change cell of `eU`, `resTrIso⁻¹` and `pushResBC`, is the transport along `ℓ`
of `bc(c, j)` of the `resTrIso⁻¹`-reading of `x`, followed by the base change cell of `eB`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP

universe u

section S2R

variable (Λ : Type u) [CommRing Λ]
variable {P V : Scheme.{u}} (c : V ⟶ P) [IsOpenImmersion c] (y : V)

/-- naturality of the `resTrIso⁻¹`-then-`pullIsoRes⁻¹` reading. -/
theorem c1g_resRead_nat {F F' : EtSh Λ P} (φ : F ⟶ F') (x : stalk Λ F (c y)) :
    (((geomPtAt y).stalkF Λ).map ((pullIsoRes c Λ).inv.app F')).hom
        ((EtCompact.GalTr.resTrIso c y Λ F').inv.hom ((((geomPtAt (c y)).stalkF Λ).map φ).hom x)) =
      (((geomPtAt y).stalkF Λ).map ((pull c Λ).map φ)).hom
        ((((geomPtAt y).stalkF Λ).map ((pullIsoRes c Λ).inv.app F)).hom
          ((EtCompact.GalTr.resTrIso c y Λ F).inv.hom x)) := by
  obtain ⟨x', rfl⟩ : ∃ x' : (((geomPtAt y).map c).stalkF Λ).obj F,
      ((ptIsoSheafFiber Λ (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO c y))).inv.app F).hom x' = x :=
    ⟨((ptIsoSheafFiber Λ (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO c y))).hom.app F).hom x,
      c1g_iso_inv_hom_apply Λ ((ptIsoSheafFiber Λ (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO c y))).app F) x⟩
  have h1 : (((geomPtAt (c y)).stalkF Λ).map φ).hom
      (((ptIsoSheafFiber Λ (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO c y))).inv.app F).hom x') =
      ((ptIsoSheafFiber Λ (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO c y))).inv.app F').hom
        (((((geomPtAt y).map c).stalkF Λ).map φ).hom x') :=
    (congrArg (fun ψ => ψ.hom x')
      ((ptIsoSheafFiber Λ (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO c y))).inv.naturality φ)).symm
  rw [h1, c1g_pullIsoRes_resTrIso_inv, c1g_pullIsoRes_resTrIso_inv]
  exact (congrArg (fun ψ => ψ.hom x') ((pullStalkIso c Λ (geomPtAt y)).inv.naturality φ))

end S2R

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_Grp =====
section

/-!
# S4-Degeneration, C1G 1/15: **generic group lemmas** for the general boundary hypothesis (task 036)

* `c1g_frob_iff`: with `Q = γ⁻¹ • P`, `Q = γ'⁻¹ • P'`, the `FrobSpec` equation
  `ψ⁻¹ • P = (ψ⁻¹ γ ψ e γ'⁻¹) • P'` (the shape of `hConj` read in `π₁`) is the stabiliser condition
  `(ψ e) • Q = Q`;
* `c1g_stab_quot`: two elements `ψ e`, `ψ e'` stabilising `Q` give `(e⁻¹ e') • Q = Q`;
* `c1g_lift_sep`: a field map `F → M` into a separably closed `M` extends along a separable `F → L`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.Degeneration

section Act

variable {G X : Type} [Group G] [MulAction G X]

-- real mathematics assumed here: none

/-- **Two stabilising elements differ by a stabilising element** (generic). -/
theorem c1g_stab_quot (ψ e e' : G) (Q : X) (h : (ψ * e) • Q = Q) (h' : (ψ * e') • Q = Q) :
    (e⁻¹ * e') • Q = Q := by
  have h1 : (ψ * e)⁻¹ • Q = Q := by rw [inv_smul_eq_iff, h]
  rw [show e⁻¹ * e' = (ψ * e)⁻¹ * (ψ * e') by group, mul_smul, h', h1]
-- real mathematics assumed here: none

end Act

/-- **Extending a field map into a separably closed field along a separable extension** (generic). -/
theorem c1g_lift_sep (F L M : Type) [Field F] [Field L] [Field M] [IsSepClosed M] [Algebra F L]
    [Algebra.IsSeparable F L] (ρ : F →+* M) : ∃ σ : L →+* M, ∀ a : F, σ (algebraMap F L a) = ρ a := by
  letI : Algebra F M := ρ.toAlgebra
  -- from Mathlib `IsSepClosed.lift : L →ₐ[K] M` (`K`, `L`, `M` the binder names)
  -- CHECK: binder names `K L M` of `IsSepClosed.lift`; fallback `IsSepClosed.lift F L (M := M)`
  refine ⟨(IsSepClosed.lift (K := F) (L := L) (M := M)).toRingHom, fun a => ?_⟩
  exact (IsSepClosed.lift (K := F) (L := L) (M := M)).commutes a
-- real mathematics assumed here: none

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1_RelEPhi =====
section

/-!
# S4-EtArith-C1, R1c (RelEPhi): `Φ [E] = relE E` for ANY extension `0 → X₁ → E → Λ_{P¹} → 0`

* (any abelian category with enough injectives) `toInj`, `sOf`, `toPbHom`: a short exact `S` maps to the
  pull-back `pbSES (sOf hS)` of the injective presentation of `S.X₁` by a map that is the identity on the
  ends; **`extClass_eq_pb`**: `[S] = [pbSES (sOf hS)]`;
* `epsS_unique`, `isZero_bdX₁`; **`relD_eq_relE_of`**: `relD s = relE E` for any `RExt` `E` with a map
  `θ : E.X₂ ⟶ (pbSES s).X₂` over `Λ_{P¹}` compatible with the subobjects on `U`;
* `mkE`: an `RExt` with sub-object `X₁ = j_! j^* j_* G` (`aIso`); **`PhiHom_eq_relE`**:
  `PhiHom j K hG [S] = (mkE S).relE K hG`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.RelDat

universe w v u

section Gen

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

omit [IsAlgClosed k] [IsDomain A] in
/-- Lifts (of `1`) at `b̄` are unique in a short exact `S` with `(S.X₁)_b̄ = 0`. -/
theorem epsS_unique {S : ShortComplex (EtSh Λ (P1 k))} (hS : S.ShortExact) (b : P1 k)
    (hb : IsZero (stalk Λ S.X₁ b)) (ε ε' : stalk Λ S.X₂ b) (e : ((geomPtAt b).stalkF Λ).obj S.X₃)
    (hε : (((geomPtAt b).stalkF Λ).map S.g).hom ε = e)
    (hε' : (((geomPtAt b).stalkF Λ).map S.g).hom ε' = e) : ε = ε' := by
  have hex := (exact_iff_stalk Λ S).1 hS.exact b
  have hm : (((geomPtAt b).stalkF Λ).map S.g).hom (ε - ε') = 0 := by rw [map_sub, hε, hε', sub_self]
  obtain ⟨x, hx⟩ := LinearMap.mem_range.1
    ((ShortComplex.moduleCat_exact_iff_ker_sub_range _).1 hex (LinearMap.mem_ker.2 hm))
  have hx0 : x = 0 := @Subsingleton.elim _ (ModuleCat.isZero_iff_subsingleton.1 hb) x 0
  rw [hx0, map_zero] at hx
  exact sub_eq_zero.1 hx.symm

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

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK] (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK) (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) = algebraMap FK (maxUnram k[X] FK) (τK c)) (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a)) (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of k[X]))) (hG : IsLisse Λ G)

omit [DecidableEq (RatFunc Fq)] in
theorem adPi_symm_A1 (x : Pi1 k[X] FK) :
    adSigA1 p Fq k FK φ ((adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm x) = x := by
  rw [← adPi_sigTA1 p Fq k FK φ τK hs]
  exact MulEquiv.apply_symm_apply _ x

/-- **`cmpR (Ad(σ̃)⁻¹ x) = Ψ⁻¹ (cmpR x) Ψ`**, `Ψ = pi1Congr φ`. -/
theorem hα_A1 (x : (⊤ : Subgroup (Pi1 k[X] FK))) :
    eTop p Fq k FK ⟨(adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm x, trivial⟩ =
      CurveCoh.conjΓ (CurveCoh.pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) (pi1Congr (hU Fq) φ)
        (eTop p Fq k FK x) := by
  apply Subtype.ext
  have hc := cmpA1_adSigA1 p Fq k FK φ ((adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm x)
  rw [adPi_symm_A1 p Fq k FK φ τK hs] at hc
  show pi1Congr (hU Fq) (cmpA1 p Fq k FK ((adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm x) :
      Pi1 Fq[X] (RatFunc Fq)) = (pi1Congr (hU Fq) φ)⁻¹ *
      pi1Congr (hU Fq) (cmpA1 p Fq k FK x : Pi1 Fq[X] (RatFunc Fq)) * pi1Congr (hU Fq) φ
  rw [← map_inv, ← map_mul, ← map_mul, hc]
  congr 1
  group

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtArith_B1_CurvD =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C4: the pro-chart of `A¹_{𝔽_q}` inside the generic integral closure

`jA1 : K_U(𝔽_q[X]) → Ω_genS(k[X])` is `ι⁻¹` (EtPi1Geo's `iotaA1`), then `genEmb`, then `sepE`;
`jB : proChart 𝔽_q[X] → B = integralClosure k[X] Ω_genS` its restriction. Equivariance:
* `jB_cmp`: `jB (cmp(g) • b) = galB (conj g) (jB b)` for `g ∈ Gal(η)` (through `genToPi1`);
* `jB_phi`: `jB (φ • b) = twB (jB b)` (`twB` = `τ̃⁻¹` on `B`, `τ̃ = tauS (sigTA1 φ)`);
* `jB_alg`: on `𝔽_q[X]` it is `𝔽_q[X] → k[X] → B`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithB1

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.SpecLift

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

theorem sigTA1_apply (φ : Pi1 Fq[X] (RatFunc Fq)) (z : maxUnram k[X] FK) :
    sigTA1 p Fq k FK φ z = (iotaA1 p Fq k FK).symm (φ (iotaA1 p Fq k FK z)) := rfl

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_C1b_Frob =====
section

/-!
# S4-Degeneration, C1G 2/15: **`FrobSpec` on `A¹` as a stabiliser condition at `∞`** (task steps (1), (5))

Read through `eTop`/`gamInf` (`hA1 = hConj .. (hTr eTop bdA1 hB)`, `primeA1 = γ_s⁻¹ • P_s`):
* **`c1g_frobSpec_iff`**: `FrobSpec bdryInf Ψ (tauA1 τB) (hA1 Ψ τB hB) ↔ ∀ s, (Ψ · φ(hB (bdA1⁻¹ s))) • 𝔓∞ = 𝔓∞`
  (`𝔓∞ = primeA1`, `φ = phiG`); `c1g_frobSpec_const`, `c1g_stab_of_frobSpec`;
* **`c1g_inert_of_stab`**: two elements `h, h'` with `Ψ φ(h)`, `Ψ φ(h')` stabilising `𝔓∞` satisfy
  `h⁻¹ h' ∈ I_∞ = inertP1 FK (chartA1 k) ∞` (geometric stabilisers of a boundary prime are inertia,
  `stab_mem_inertia_K`, then `mem_inertP1_A1_iff`);
* `c1g_hB_inert`: two `FrobSpec` data have `hB` agreeing up to `I_∞` (task step (1); this replaces
  `frobSpec_unique` + `hstabD`, which give the same conclusion on the `BdryS` side).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

section Gen

-- the `Gen` variables of `Def_RP_Degeneration_K8E.lean` (only `p Fq k FK` are used here)
variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

/-- Shortcut for the (slow to synthesize) action of `π₁` on the ideals of the pro-chart (as in `K8C`). -/
local instance instMulActionPi1IdealC1b {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0]
    [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)] :
    MulAction (Pi1 A K) (Ideal (CurveCoh.proChart A K R0)) :=
  DistribMulAction.toMulAction

-- real mathematics assumed here: none

-- real mathematics assumed here: none

-- real mathematics assumed here: none

/-- **Stabilising elements agree up to `I_∞`**: `h⁻¹ h' ∈ inertP1 FK (chartA1 k) ∞`. -/
theorem c1g_inert_of_stab (Ψ : Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (h h' : Pi1 k[X] FK)
    (t : Bd (chartA1 k))
    (hst : (Ψ * EtPi1Geo.phiG p Fq k FK h) • EtPi1Geo.primeA1 p Fq k FK = EtPi1Geo.primeA1 p Fq k FK)
    (hst' : (Ψ * EtPi1Geo.phiG p Fq k FK h') • EtPi1Geo.primeA1 p Fq k FK = EtPi1Geo.primeA1 p Fq k FK) :
    h⁻¹ * h' ∈ Inert.inertP1 FK (chartA1 k) t.1 := by
  -- the setting of `K8TrB2a` for `stab_mem_inertia_K` (from Def_RP_Lefschetz_ShapData.lean)
  have : CharP (RatFunc Fq) p := EtPi1Geo.charP_RF Fq p
  obtain ⟨e', -, hq⟩ := FiniteField.card Fq p
  have hfix : EtPi1Geo.phiG p Fq k FK (h⁻¹ * h') • EtPi1Geo.primeA1 p Fq k FK = EtPi1Geo.primeA1 p Fq k FK := by
    rw [map_mul, map_inv]
    exact c1g_stab_quot Ψ (EtPi1Geo.phiG p Fq k FK h) (EtPi1Geo.phiG p Fq k FK h') _ hst hst'
  -- CHECK: `phiG g` unfolds to `↑(cmpR g)` (`phiG_apply`, `coe_cmpR` are `rfl`); fallback
  --   `by rw [EtPi1Geo.phiG_apply, ← EtPi1Geo.coe_cmpR]; exact (EtPi1Geo.cmpR p Fq k FK _).2`
  have hgeo : EtPi1Geo.phiG p Fq k FK (h⁻¹ * h') ∈
      CurveCoh.pi1geo (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) :=
    (EtPi1Geo.cmpR p Fq k FK (h⁻¹ * h')).2
  -- from Def_RP_Lefschetz_ShapData.lean (`stab_mem_inertia_K`), Def_RP_EtPi1Geo_Asm1.lean (`isBdryPrime_primeA1`)
  have hin := Lefschetz.stab_mem_inertia_K Fq (RatFunc Fq) hq e'.pos (EtPi1Geo.primeA1 p Fq k FK)
    (EtPi1Geo.isBdryPrime_primeA1 p Fq k FK) _ hgeo hfix
  -- from Def_RP_EtPi1Geo_Asm2.lean (`bd_eq_inf`), Def_RP_EtPi1Geo_Asm1.lean (`mem_inertP1_A1_iff`)
  rw [EtPi1Geo.bd_eq_inf k t]
  -- CHECK: `phiG g` is `rA1 g` (`phiG_apply`, `rfl`) and `inertiaP Q = Q.inertia (Pi1 ..)` (abbrev); fallback
  --   `rw [EtPi1Geo.mem_inertP1_A1_iff]; simpa only [EtPi1Geo.phiG_apply] using hin`
  exact (EtPi1Geo.mem_inertP1_A1_iff p Fq k FK (h⁻¹ * h')).2 hin
-- real mathematics assumed here: none

-- real mathematics assumed here: none

end Gen

end RamanujanPetersson.Degeneration

end


end


