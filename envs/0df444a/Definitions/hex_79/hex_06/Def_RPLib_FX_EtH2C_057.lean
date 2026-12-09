-- Prove2me | Definitions.hex_79.hex_06.Def_RPLib_FX_EtH2C_057
-- name    : RPLib_FX_EtH2C_057
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:50:13.21426+00:00
-- url     : https://prove2.me/theorems/79062607-3f55-5268-ae96-8d9eee36adfa
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 057
-- statement:
--   File 057 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_ParT5`: S4-EtCompact, (c) T5: sufficiency
--   * `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_bf.hex_3d.Def_RPLib_FX_EtH2C_053
import Definitions.hex_60.hex_85.Def_RPLib_FX_EtH2C_055

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 057

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_ParT5`: S4-EtCompact, (c) T5: sufficiency
* `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_ParT5 =====
section

/-!
# S4-EtCompact, (c) T5: sufficiency

* **`exists_resPush_eq`** (T5): every class in `H1par` comes from `H¹(P¹, j_* G)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.ParExt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- **(T5) Sufficiency**: every unramified class comes from `H¹(P¹, j_* G)`. -/
theorem exists_resPush_eq {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    (x : CurveCoh.H1 (EssSurj.fibRep A K G hG) ⊤)
    (hx : x ∈ CurveCoh.H1par (EssSurj.fibRep A K G hG) ⊤
      (fun s : {s : P1 k // s ∉ Set.range j} => Inert.inertP1 K j s.1)) :
    ∃ e : H Λ ((push j Λ).obj G) 1, h1Equiv A K hG (ParInj.resPush j G e) = x := by
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨-, hzp⟩ := hz
  let R := Classical.choice (nonempty_realExt A K hG (isCocycle_cz z) (isLocallyConstant_cz z))
  have key : ∀ τ, EssSurj.fibRep A K R.P R.lis τ R.w - R.w = gs A R.f (cz z τ) := by
    intro τ
    obtain ⟨σ, rfl⟩ := genToPi1_surjective A K τ
    exact (congrArg (· - R.w) (LinearMap.congr_fun (EssSurj.fibRep_genToPi1 A K R.P R.lis σ) R.w)).trans
      (R.real.coc σ)
  have hfix : ∀ s : P1 k, s ∉ Set.range j → ∃ w' ∈ invH (EssSurj.fibRep A K R.P R.lis) (Inert.inertP1 K j s),
      (((geomPtAt (genPt A)).stalkF Λ).map R.g).hom w' = oneStalk Λ (genPt A) := by
    intro s hs
    obtain ⟨b, hb⟩ := hzp ⟨s, hs⟩
    have h0 : gs A R.g (gs A R.f b) = 0 :=
      (gs_comp_apply A R.f R.g b).symm.trans ((congrArg (fun φ => gs A φ b) R.zero).trans (by simp [gs]))
    refine ⟨R.w - gs A R.f b, (mem_invH _ _ _).2 fun τ hτ => ?_,
      (map_sub _ _ _).trans ((congrArg₂ (· - ·) R.real.one h0).trans (sub_zero _))⟩
    have h2 : cz z τ = EssSurj.fibRep A K G hG τ b - b := hb ⟨τ, Subgroup.mem_top τ⟩ hτ
    have h3 := fibRep_natural A K hG R.lis R.f τ b
    have hw : EssSurj.fibRep A K R.P R.lis τ R.w =
        gs A R.f (EssSurj.fibRep A K G hG τ b) - gs A R.f b + R.w :=
      sub_eq_iff_eq_add.1 ((key τ).trans ((congrArg (gs A R.f) h2).trans (map_sub _ _ _)))
    exact (map_sub _ _ _).trans ((congrArg₂ (· - ·) hw h3.symm).trans (by abel))
  have : Epi R.g := R.se.epi_g
  have hep := ParSuf.epi_push j K R.lis R.g hfix
  refine ⟨(Ext.mk₀ (unitPush j)).comp (push_shortExact j R.se hep).extClass (zero_add 1), ?_⟩
  have hk : (h1Equiv A K hG).symm (CurveCoh.H1.mk (EssSurj.fibRep A K G hG) ⊤ z) = R.se.extClass :=
    h1Equiv_symm_mk A K hG z
  rw [resPush_unitPush j R.se hep, ← hk, AddEquiv.apply_symm_apply]

end P1

end RamanujanPetersson.EtCompact.ParExt

end

end

-- ===== S4.Def_RP_EtPBC_C3_LinA =====
section

/-!
# S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear

* `kappa_smul`: `κ(r • c) = r • κ(c)` (naturality `kappa_comp` along `r • 𝟙`);
* **`h1EquivL A K hG : H¹(Spec A, G) ≃ₗ[Λ] H¹_cont(π₁, G_η̄)`** (the `Λ`-linear `h1Equiv`).
`Gm.nonempty_h1EquivL` is in `Def_RP_EtPBC_C3_LinG`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin
  RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

section Kappa

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

variable {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)

theorem h1EquivL_apply (x : H Λ G 1) : h1EquivL A K hG x = h1Equiv A K hG x := rfl

end Kappa

end RamanujanPetersson.EtPBC.C3

end

end


