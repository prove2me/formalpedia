-- Prove2me | Definitions.hex_83.hex_50.Def_RPLib_FX_EC1b_029
-- name    : RPLib_FX_EC1b_029
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:29:04.182543+00:00
-- url     : https://prove2.me/theorems/8350902b-92d9-58ca-9a9e-59fd46b33cfc
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 029
-- statement:
--   File 029 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_RelEPhi`: S4-EtArith-C1, R1c (RelEPhi): `Φ [E] = relE E` for ANY extension `0 → X₁ → E → Λ_{P¹} → 0`
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_ca.hex_82.Def_RPLib_FX_EC1b_003
import Definitions.hex_f9.hex_8c.Def_RPLib_FX_EC1b_013
import Definitions.hex_7d.hex_79.Def_RPLib_FX_EC1b_014

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 029

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_RelEPhi`: S4-EtArith-C1, R1c (RelEPhi): `Φ [E] = relE E` for ANY extension `0 → X₁ → E → Λ_{P¹} → 0`
-/

set_option autoImplicit false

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

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

/-- **`relD s = relE E`** for any extension `E` mapping to `pbSES s` (identity on `j^*`-subobjects). -/
theorem relD_eq_relE_of {E : RExt j G} (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))
    (θ : E.X₂ ⟶ (pbSES s).X₂) (hg : θ ≫ (pbSES s).g = E.g) (hi : E.SU.f ≫ (res j Λ).map θ = (SU j s).f) :
    relD j s K hG = E.relE K hG := by
  have hm : (res j Λ).map θ ≫ (res j Λ).map (pbSES s).g ≫ (resUnitIsoOf (Λ := Λ) j).hom =
      (res j Λ).map E.g ≫ (resUnitIsoOf (Λ := Λ) j).hom := by
    rw [← Functor.map_comp_assoc, hg]
  have h2 := congrArg (fun q => ModuleCat.Hom.hom (((geomPtAt (genPt A)).stalkF Λ).map q) E.lift) hm
  rw [Functor.map_comp _ ((res j Λ).map θ), ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  have hw : gs A ((res j Λ).map (pbSES s).g ≫ (resUnitIsoOf (Λ := Λ) j).hom) (gs A ((res j Λ).map θ) E.lift) =
      oneStalk Λ (genPt A) := h2.trans E.lift_spec
  have hψi : ∀ m, gs A ((res j Λ).map θ) (gs A E.SU.f m) = gs A (SU j s).f m := fun m => by
    have h3 := congrArg (fun q => ModuleCat.Hom.hom (((geomPtAt (genPt A)).stalkF Λ).map q) m) hi
    rw [Functor.map_comp _ E.SU.f, ModuleCat.hom_comp, LinearMap.comp_apply] at h3
    exact h3
  have hε : ∀ b : Bd j, eps j s b.1 = (((geomPtAt b.1).stalkF Λ).map θ).hom (E.eps b.1) := fun b => by
    have h4 := E.eps_spec b.1
    rw [← hg, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h4
    exact epsS_unique (pbSES_shortExact s) b.1 (isZero_bdX₁ j b) _ _ _ (eps_spec j s b.1) h4
  have hw'' : ∀ b : Bd j, wb j s b = gs A ((res j Λ).map θ) (E.wbOf (fun b => E.eps b.1) b) := fun b => by
    rw [E.gs_wbOf_map θ, wb, hε b]
  rw [relD_eq j s K hG _ hw]
  exact relClass_map' (fun b : Bd j => Inert.inertP1 K j b.1) (E.hR K hG) (hR j s K hG)
    (gs A ((res j Λ).map θ)) hψi (fun g v => fibRep_natural A K (E.hP hG) (hP j s hG) _ g v)
    E.lift (E.wbOf (fun b => E.eps b.1)) (wb j s) hw''
    (E.wb_p _ (fun b => E.eps_spec b.1) E.lift E.lift_spec) (E.wbOf_fix K hG _) (E.hcl K hG E.lift)
    (wb_p j s _ hw) (wb_fix j s K hG) (hcl j s K hG _)

/-- **`Φ [S] = relE S`** for any short exact `0 → j_! j^* j_* G → X₂ → Λ_{P¹} → 0`. -/
theorem PhiHom_eq_relE {X₂ : EtSh Λ (P1 k)} (f : (bdSC j G).X₁ ⟶ X₂) (g : X₂ ⟶ unitSh Λ (P1 k))
    (zero : f ≫ g = 0) (hS : (ShortComplex.mk f g zero).ShortExact) :
    PhiHom j K hG hS.extClass = (mkE j f g zero hS).relE K hG := by
  have hcl : cls j (sOf hS) = hS.extClass := (extClass_eq_pb hS).symm
  rw [PhiHom_apply, ← hcl, Phi_cls]
  refine relD_eq_relE_of j K hG (sOf hS) (toPbHom hS).τ₂ (toPbHom_τ₂_snd hS) ?_
  show ((aIso j G).inv ≫ (res j Λ).map f) ≫ (res j Λ).map (toPbHom hS).τ₂ =
    (aIso j G).inv ≫ (res j Λ).map (pbSES (sOf hS)).f
  rw [Category.assoc, ← Functor.map_comp]
  exact congrArg (fun q => (aIso j G).inv ≫ (res j Λ).map q) (toPbHom_f hS)

end RamanujanPetersson.EtArithC1

end

end


