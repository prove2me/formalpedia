-- Prove2me | Definitions.hex_98.hex_74.Def_RPLib_FX_EtH2C_033
-- name    : RPLib_FX_EtH2C_033
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:30:38.579909+00:00
-- url     : https://prove2.me/theorems/98740428-bcbc-593d-b00a-4446f6229314
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 033
-- statement:
--   File 033 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Bridge`: S4-EtCompact, O9b part 6: `κ` is additive, kills coboundaries and is injective on `H¹`
--   * `S4.Def_RP_EtCompact_ParPush`: S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_6c.hex_bc.Def_RPLib_FX_EtH2C_029

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 033

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Bridge`: S4-EtCompact, O9b part 6: `κ` is additive, kills coboundaries and is injective on `H¹`
* `S4.Def_RP_EtCompact_ParPush`: S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Bridge =====
section

/-!
# S4-EtCompact, O9b part 6: `κ` is additive, kills coboundaries and is injective on `H¹`

* `fibRep_natural`: stalk maps intertwine the fibre representations;
* `kappa_comp` (naturality), **`kappa_add`**, `kappa_zero`, **`kappa_coboundary`** (`κ(dm) = 0`);
* **`exists_coboundary_of_kappa_eq_zero`**: `κ(c) = 0` only for coboundaries.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

/-- **`κ` kills coboundaries.** -/
theorem kappa_coboundary {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    {c : Pi1 A K → stalk Λ G (genPt A)} (hc : IsCocycle (EssSurj.fibRep A K G hG) c) (hcl : IsLocallyConstant c)
    (m₀ : stalk Λ G (genPt A)) (hm : ∀ τ, c τ = EssSurj.fibRep A K G hG τ m₀ - m₀) :
    kappa A K hG c hc hcl = 0 := by
  let R := Classical.choice (nonempty_realExt A K hG hc hcl)
  have hc0 : IsCocycle (EssSurj.fibRep A K G hG) (0 : Pi1 A K → stalk Λ G (genPt A)) := fun g g' => by simp
  have h0 : Realizes A K (0 : Pi1 A K → stalk Λ G (genPt A)) R.f R.g (R.w - gs A R.f m₀) := by
    constructor
    · rw [map_sub, R.real.one, ← gs_comp_apply, R.zero, gs_zero_apply, sub_zero]
    · intro σ
      have h1 := R.real.coc σ
      have h2 : galRep Λ R.P (genPt A) σ (gs A R.f m₀) = gs A R.f (galRep Λ G (genPt A) σ m₀) :=
        (LinearMap.congr_fun (galRep_natural Λ R.f (genPt A) σ) m₀).symm
      rw [hm, EssSurj.fibRep_genToPi1, map_sub, sub_eq_iff_eq_add] at h1
      rw [Pi.zero_apply, map_zero, map_sub, h2, h1]
      abel
  show R.se.extClass = 0
  rw [kappa_eq A K hG hc0 IsLocallyConstant.zero R.se h0, kappa_zero]

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_ParPush =====
section

/-!
# S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`

* `adj_tri`, `map_zero_of` (generic), `unitPush j : Λ_X ⟶ j_* Λ_U`, `cu j F : j^* j_* F ⟶ F`, `push_shortExact`;
* **`resPush_unitPush`**: `resPush` of `[Λ_X → j_* Λ_U] ∘ [j_* S]` is `[S]`.

(Split from `ParExt` on 2026-11-20: the kernel check of the combined file was over the per-file budget.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.ParExt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr

section Gen

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- **`resPush` of the pulled-back pushforward class** is the class we started from. -/
theorem resPush_unitPush {G E : EtSh Λ U} {f : G ⟶ E} {g : E ⟶ unitSh Λ U} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (hg : Epi ((push j Λ).map g)) :
    ParInj.resPush j G ((Ext.mk₀ (unitPush j)).comp (push_shortExact j hS hg).extClass (zero_add 1)) =
      hS.extClass := by
  have hQ : (ShortComplex.mk ((res j Λ).map ((push j Λ).map f)) ((res j Λ).map ((push j Λ).map g))
      (map_zero_of (res j Λ) (map_zero_of (push j Λ) w))).ShortExact :=
    (push_shortExact j hS hg).map_of_exact (res j Λ)
  have h0 : ParInj.resPush j G ((Ext.mk₀ (unitPush j)).comp (push_shortExact j hS hg).extClass (zero_add 1)) =
      ((Ext.mk₀ (resUnitIsoOf (Λ := Λ) j).inv).comp
        (((Ext.mk₀ (unitPush j)).comp (push_shortExact j hS hg).extClass (zero_add 1)).mapExactFunctor (res j Λ))
        (zero_add 1)).comp (Ext.mk₀ (cu j G)) (add_zero 1) := rfl
  have h1 : ((Ext.mk₀ (unitPush j)).comp (push_shortExact j hS hg).extClass (zero_add 1)).mapExactFunctor
      (res j Λ) = (Ext.mk₀ ((res j Λ).map (unitPush j))).comp hQ.extClass (zero_add 1) := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    exact congrArg (fun t => (Ext.mk₀ ((res j Λ).map (unitPush j))).comp t (zero_add 1))
      (Ext.mapExactFunctor_extClass (res j Λ) (push_shortExact j hS hg))
  have h2 : hQ.extClass.comp (Ext.mk₀ (cu j G)) (add_zero 1) =
      (Ext.mk₀ (cu j (unitSh Λ U))).comp hS.extClass (zero_add 1) :=
    hQ.extClass_naturality hS
      { τ₁ := cu j G, τ₂ := cu j E, τ₃ := cu j (unitSh Λ U), comm₁₂ := ((resAdj j Λ).counit.naturality f).symm,
        comm₂₃ := ((resAdj j Λ).counit.naturality g).symm }
  have htri : (resUnitIsoOf (Λ := Λ) j).inv ≫ (res j Λ).map (unitPush j) ≫ cu j (unitSh Λ U) = 𝟙 _ :=
    adj_tri (resAdj j Λ) (resUnitIsoOf (Λ := Λ) j)
  refine h0.trans ?_
  rw [h1, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, h2, Ext.mk₀_comp_mk₀_assoc,
    Ext.mk₀_comp_mk₀_assoc, Category.assoc, htri, Ext.mk₀_id_comp]

end Gen

end RamanujanPetersson.EtCompact.ParExt

end

end


