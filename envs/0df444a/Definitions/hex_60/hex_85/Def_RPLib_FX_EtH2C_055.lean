-- Prove2me | Definitions.hex_60.hex_85.Def_RPLib_FX_EtH2C_055
-- name    : RPLib_FX_EtH2C_055
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:47:54.522198+00:00
-- url     : https://prove2.me/theorems/608555fd-3d9a-56ad-899f-96a961376865
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 055
-- statement:
--   File 055 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H1`: S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`
--   * `S4.Def_RP_EtCompact_ParNec`: S4-EtCompact, (c) T7d: necessity -- `H¹(P¹, j_* G)` lands in `H¹_par`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_b3.hex_cf.Def_RPLib_FX_EtH2C_044
import Definitions.hex_bd.hex_e3.Def_RPLib_FX_EtH2C_050

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 055

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_H1`: S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`
* `S4.Def_RP_EtCompact_ParNec`: S4-EtCompact, (c) T7d: necessity -- `H¹(P¹, j_* G)` lands in `H¹_par`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_H1 =====
section

/-!
# S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`

* `isRepExt_fibRep`: the generic stalk of `0 → G → P → Λ_X → 0` (`G`, `P` lisse) is an extension of
  `π₁`-representations;
* **`exists_kappa_eq`**: `κ` is surjective (write `e` as the class of a short exact sequence, its middle term is lisse
  by `isLisse_of_ext`, its generic stalk gives the cocycle);
* `kappaZ : Z¹ →+ H¹`, with kernel the coboundaries;
* **`h1Equiv A K hG : H Λ G 1 ≃+ CurveCoh.H1 (fibRep G) ⊤`**, with `h1Equiv_symm_mk`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

section Z1

end Z1

variable {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)

theorem h1Equiv_symm_mk (z : CurveCoh.Z1 (EssSurj.fibRep A K G hG) ⊤) :
    (h1Equiv A K hG).symm (CurveCoh.H1.mk (EssSurj.fibRep A K G hG) ⊤ z) = kappaZ A K hG z := rfl

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_ParNec =====
section

/-!
# S4-EtCompact, (c) T7d: necessity -- `H¹(P¹, j_* G)` lands in `H¹_par`

* `shortExact_endMod`, **`extClass_endMod`** (generic abelian): changing the ends of a short exact sequence by
  isomorphisms `a : X₁ ≅ B₁`, `b : X₃ ≅ B₃` changes its class by `mk₀ b⁻¹ ∘ - ∘ mk₀ a`;
* **`h1Equiv_resPush_mem`**: for `j : Spec A ⟶ P¹` open and `G` lisse on `Spec A`, the image of
  `e ∈ H¹(P¹, j_* G)` in `H¹_cont(π₁, G_η̄)` (via `resPush` and `h1Equiv`) is unramified at every boundary point:
  it lies in `H1par (fibRep G) ⊤ (s ↦ inertP1 K j s)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.ParNec

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact

section Gen

universe w v u

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- **(T7d) Necessity**: classes coming from `H¹(P¹, j_* G)` are unramified at the boundary. -/
theorem h1Equiv_resPush_mem {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    (e : H Λ ((push j Λ).obj G) 1) :
    h1Equiv A K hG (ParInj.resPush j G e) ∈ CurveCoh.H1par (EssSurj.fibRep A K G hG) ⊤
      (fun s : {s : P1 k // s ∉ Set.range j} => Inert.inertP1 K j s.1) := by
  obtain ⟨s0, rfl⟩ := exists_extClass_eq e
  have hS := pbSES_shortExact s0
  have hSU := shortExact_endMod (hS.map_of_exact (res j Λ)) (B₁ := G)
    (B₃ := unitSh Λ (Spec (CommRingCat.of A))) ((asIso (resAdj j Λ).counit).app G) (resUnitIsoOf (Λ := Λ) j)
  have hcls : ParInj.resPush j G (pbSES_shortExact s0).extClass = hSU.extClass := by
    rw [ParInj.resPush_apply, ParInj.resH_apply, Ext.mapExactFunctor_extClass]
    exact extClass_endMod (hS.map_of_exact (res j Λ)) (B₁ := G)
      (B₃ := unitSh Λ (Spec (CommRingCat.of A))) ((asIso (resAdj j Λ).counit).app G) (resUnitIsoOf (Λ := Λ) j)
  have hP : IsLisse Λ ((res j Λ).obj (pbSES s0).X₂) := isLisse_of_ext hG hSU
  have hep : Epi (((geomPtAt (genPt A)).stalkF Λ).map
      ((res j Λ).map (pbSES s0).g ≫ (resUnitIsoOf (Λ := Λ) j).hom)) :=
    (epi_iff_stalk Λ _).1 hSU.epi_g (genPt A)
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective _).1 hep (oneStalk Λ (genPt A))
  have hR := isRepExt_fibRep A K hG hP hSU
  have hc := isCocycle_extCocycle hR w
  have hcl : IsLocallyConstant (extCocycle hR w) := by
    refine isLocallyConstant_of_rep A K _ (EssSurj.isOpen_ker_fibRep A K _ hP) _ fun τ τ' h => ?_
    apply hR.inj
    rw [i_extCocycle, i_extCocycle, h]
  have hk : (hSU.extClass : H Λ G 1) = kappa A K hG (extCocycle hR w) hc hcl :=
    kappa_eq A K hG hc hcl hSU (w := w) ⟨hw, fun σ =>
      (congrArg (· - w) (LinearMap.congr_fun (EssSurj.fibRep_genToPi1 A K _ hP σ) w)).symm.trans
        (i_extCocycle hR w _).symm⟩
  let z : CurveCoh.Z1 (EssSurj.fibRep A K G hG) ⊤ := ⟨fun g => extCocycle hR w g.1, (CurveCoh.mem_Z1 _ _ _).2
    ⟨hcl.comp_continuous continuous_subtype_val, fun g h => hc g.1 h.1⟩⟩
  have h2 : (h1Equiv A K hG).symm (CurveCoh.H1.mk (EssSurj.fibRep A K G hG) ⊤ z) =
      ParInj.resPush j G (pbSES_shortExact s0).extClass := by
    rw [h1Equiv_symm_mk, kappaZ_apply, hcls, hk]
    exact kappa_congr A K hG _ _ _ _ (funext fun _ => rfl)
  rw [← h2, AddEquiv.apply_symm_apply]
  have hEpi : Epi (pbSES s0).g := hS.epi_g
  refine Submodule.mem_map.2 ⟨z, ⟨z.2, fun s => ?_⟩, rfl⟩
  obtain ⟨w', hw'I, hw'1⟩ := FixLift.exists_fixed_lift j s.1 (PushStk.isClosed_of_not_mem_range j s.1 s.2) K
    (pbSES s0).g hP (resUnitIsoOf (Λ := Λ) j)
  obtain ⟨b, hb⟩ := ParCoc.extCocycle_cobdry_of_fixed hR w w'
    (congrArg (unitCoord Λ (genPt A)) (hw'1.trans hw.symm)) (Inert.inertP1 K j s.1) (fun τ hτ => hw'I τ hτ)
  exact ⟨b, fun g hg => hb g.1 hg⟩

end P1

end RamanujanPetersson.EtCompact.ParNec

end

end


