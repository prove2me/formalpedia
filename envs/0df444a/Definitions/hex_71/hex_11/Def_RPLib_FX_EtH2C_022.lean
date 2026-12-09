-- Prove2me | Definitions.hex_71.hex_11.Def_RPLib_FX_EtH2C_022
-- name    : RPLib_FX_EtH2C_022
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:19:47.956954+00:00
-- url     : https://prove2.me/theorems/7111ad88-118f-5ffd-88df-420044a24258
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 022
-- statement:
--   File 022 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Kappa`: S4-EtCompact, O9b part 5: the extension class `κ(c) ∈ H¹(Spec A, G)` of a `π₁`-cocycle
--   * `S4.Def_RP_EtPBC_C3_LinC2`: S4-EtPBC-C3, part 3b': `Ext^1(j_!Λ_{U ∩ V}, Λ) ≃ₗ[Λ] H^1(G_m, Λ)` (Nonempty)
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_69.hex_2e.Def_RPLib_FX_EtH2C_016
import Definitions.hex_81.hex_e3.Def_RPLib_FX_EtH2C_018

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 022

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Kappa`: S4-EtCompact, O9b part 5: the extension class `κ(c) ∈ H¹(Spec A, G)` of a `π₁`-cocycle
* `S4.Def_RP_EtPBC_C3_LinC2`: S4-EtPBC-C3, part 3b': `Ext^1(j_!Λ_{U ∩ V}, Λ) ≃ₗ[Λ] H^1(G_m, Λ)` (Nonempty)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Kappa =====
section

/-!
# S4-EtCompact, O9b part 5: the extension class `κ(c) ∈ H¹(Spec A, G)` of a `π₁`-cocycle

`A` noetherian integrally closed domain, `G` lisse on `Spec A` with fibre representation `ρ = fibRep G` of
`π₁ = Pi1 A K` on `M = G_η̄`, `c` a continuous (locally constant) 1-cocycle.
* `nonempty_realExt`: there is a short exact `0 → G → P → Λ_X → 0` with lisse `P` realizing `c` (`P = F_V` for the
  extension representation `V = M × Λ` of `extRep ρ c` over one Galois cover, `G ≅ F_M`, `Λ_X ≅ F_Λ`);
* `kappa`: its class; **`kappa_eq`**: every short exact sequence realizing `c` has class `κ(c)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

variable {A K}
variable (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)

section SIso

end SIso

variable (A K)

/-- **Every continuous `π₁`-cocycle is realized by an extension with lisse middle term.** -/
theorem nonempty_realExt {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    {c : Pi1 A K → stalk Λ G (genPt A)} (hc : IsCocycle (EssSurj.fibRep A K G hG) c)
    (hcl : IsLocallyConstant c) : Nonempty (RealExt A K G c) := by
  have : Module.Finite Λ (stalk Λ G (genPt A)) := hG.finite_stalkF _
  obtain ⟨L, hL, hk⟩ := exists_resL_ker_le A K _
    (isOpen_ker_extRep _ hc (EssSurj.isOpen_ker_fibRep A K G hG) hcl)
  have hkM : (resL A K L hL).ker ≤ (EssSurj.fibRep A K G hG).ker := fun τ hτ => by
    have h := hk hτ
    rw [MonoidHom.mem_ker] at h ⊢
    refine LinearMap.ext fun m => ?_
    have h' := congrArg Prod.fst (LinearMap.congr_fun h (m, 0))
    rw [extRep_apply] at h'
    simpa using h'
  obtain ⟨ρV, hρV⟩ : ∃ ρV : Representation Λ (coverOf A K L hL).G (stalk Λ G (genPt A) × Λ),
      ∀ τ, ρV (resL A K L hL τ) = extRep (EssSurj.fibRep A K G hG) c hc τ :=
    ⟨factorRep L hL Λ _ hk, factorRep_resL L hL Λ _ hk⟩
  obtain ⟨ρM, hρM⟩ : ∃ ρM : Representation Λ (coverOf A K L hL).G (stalk Λ G (genPt A)),
      ∀ τ, ρM (resL A K L hL τ) = EssSurj.fibRep A K G hG τ :=
    ⟨factorRep L hL Λ _ hkM, factorRep_resL L hL Λ _ hkM⟩
  have hf : ∀ σ : (coverOf A K L hL).G, LinearMap.inl Λ (stalk Λ G (genPt A)) Λ ∘ₗ ρM σ =
      ρV σ ∘ₗ LinearMap.inl Λ (stalk Λ G (genPt A)) Λ := by
    intro σ
    obtain ⟨τ, rfl⟩ := resL_surjective A K L hL σ
    refine LinearMap.ext fun m => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hρM, hρV, extRep_inl]
  have hg : ∀ σ : (coverOf A K L hL).G, LinearMap.snd Λ (stalk Λ G (genPt A)) Λ ∘ₗ ρV σ =
      Representation.trivial Λ (coverOf A K L hL).G Λ σ ∘ₗ LinearMap.snd Λ (stalk Λ G (genPt A)) Λ := by
    intro σ
    obtain ⟨τ, rfl⟩ := resL_surjective A K L hL σ
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hρV, extRep_snd, Representation.trivial_apply]
  have hSV := FV_shortExact Λ ρM ρV (Representation.trivial Λ (coverOf A K L hL).G Λ)
    (LinearMap.inl Λ (stalk Λ G (genPt A)) Λ) (LinearMap.snd Λ (stalk Λ G (genPt A)) Λ) hf hg
    LinearMap.inl_injective LinearMap.snd_surjective (LinearMap.range_inl Λ _ Λ)
  obtain ⟨eG, heG⟩ := exists_iso_FV L hL hG ρM hρM
  obtain ⟨eU, heU⟩ := exists_iso_unitSh_FV (A := A) (K := K) (Λ := Λ) L hL
  have hz : FVMap Λ ρM ρV (LinearMap.inl Λ (stalk Λ G (genPt A)) Λ) hf ≫
      FVMap Λ ρV (Representation.trivial Λ (coverOf A K L hL).G Λ) (LinearMap.snd Λ (stalk Λ G (genPt A)) Λ) hg = 0 :=
    FVMap_comp_eq_zero Λ ρM ρV _ _ _ hf hg (comp_eq_zero_of_range_eq_ker Λ _ _ (LinearMap.range_inl Λ _ Λ))
  refine ⟨⟨FV (coverOf A K L hL) Λ ρV, eG.hom ≫ FVMap Λ ρM ρV (LinearMap.inl Λ (stalk Λ G (genPt A)) Λ) hf,
    FVMap Λ ρV (Representation.trivial Λ (coverOf A K L hL).G Λ) (LinearMap.snd Λ (stalk Λ G (genPt A)) Λ) hg ≫
      eU.inv,
    (sIso L hL ρV).inv.hom (0, 1),
    by rw [Category.assoc, ← Category.assoc (FVMap Λ ρM ρV _ hf), hz, zero_comp, comp_zero], ?_,
    isLisse_FV Λ ρV, ⟨?_, fun σ => ?_⟩⟩⟩
  · refine ShortComplex.shortExact_of_iso ?_ hSV
    refine ShortComplex.isoMk eG.symm (Iso.refl _) eU.symm ?_ ?_
    · simp
    · simp
  · exact gs_comp_inv_eq A _ eU _ _ ((sIso_FVMap' L hL ρV _ _ hg _ (1 : Λ) rfl).trans heU.symm)
  · exact coc_aux (sIso L hL ρV) (galRep Λ (FV (coverOf A K L hL) Λ ρV) (genPt A) σ) (EssSurj.fibRep A K G hG) c hc
      (genToPi1 A K σ) (fun n => (sIso_galRep L hL ρV σ n).trans (LinearMap.congr_fun (hρV _) _)) _
      (iso_inv_hom_apply Λ (sIso L hL ρV) _) _
      (by rw [gs_comp_apply, heG, sIso_FVMap, iso_inv_hom_apply Λ (sIso L hL ρV)])

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPBC_C3_LinC2 =====
section

/-!
# S4-EtPBC-C3, part 3b': `Ext^1(j_!Λ_{U ∩ V}, Λ) ≃ₗ[Λ] H^1(G_m, Λ)` (Nonempty)

`P1.h2EquivGm` made `Λ`-linear, second half: `extIsoLeftL` / `extAdjEquivL` / `HisoL` (skipping the round trip
through `H^1(U ∩ V)` of the additive version).
One `Nonempty` theorem per file: the kernel check of these linear chains is the cost
(`scratch/kb/kernel_tax_linear_chain_c3.md`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin

universe u

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ]

/-- **`Ext^1(j_!Λ_{U ∩ V}, Λ) ≃ₗ[Λ] H^1(G_m, Λ)`** (`extIsoLeftL`, `extAdjEquivL`, `HisoL`). -/
theorem P1.nonempty_extGmL :
    Nonempty (Abelian.Ext.{u} (openCut Λ ((chartA1 K).opensRange ⊓ (chartA1' K).opensRange) (unitSh Λ (P1 K)))
      (unitSh Λ (P1 K)) 1 ≃ₗ[Λ] H Λ (unitSh Λ (Gm K)) 1) :=
  ⟨(extIsoLeftL Λ (eqToIso (congrArg (fun O => openCut Λ O (unitSh Λ (P1 K))) (P1.opensRange_chartGm K)))
      (unitSh Λ (P1 K)) 1).trans
    ((extIsoLeftL Λ ((lsh (chartGm K) Λ).mapIso (resUnitIsoOf (Λ := Λ) (chartGm K)).symm ≪≫
        lshResIso (chartGm K) (unitSh Λ (P1 K))) (unitSh Λ (P1 K)) 1).trans
      ((extAdjEquivL Λ (lshAdj (chartGm K) Λ) (unitSh Λ (Gm K)) (unitSh Λ (P1 K)) 1).trans
        (HisoL Λ (resUnitIsoOf (Λ := Λ) (chartGm K)) 1)))⟩

end RamanujanPetersson.EtPBC.C3

end

end


