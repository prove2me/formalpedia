-- Prove2me | Definitions.hex_b3.hex_cf.Def_RPLib_FX_EtH2C_044
-- name    : RPLib_FX_EtH2C_044
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:36:39.170273+00:00
-- url     : https://prove2.me/theorems/b3cf8078-78f1-552c-ace0-3e35fc480e34
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 044
-- statement:
--   File 044 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--   * `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_5d.hex_07.Def_RPLib_FX_EtH2C_039

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 044

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
* `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_SpNat =====
section

/-!
# S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`

For an open immersion `j : Spec A ⟶ P¹` and a closed point `s`, the isomorphism
`Inert.stalkEquivInert K j s G hG hs : (j_* G)_s̄ ≃ M^{I_s}` (and `GenTr.stalkEquivGen`) has as underlying map the
morphism **`spHom j s hs G : (j_* G)_s̄ ⟶ G_η̄`**, defined for every sheaf `G` (no lisse hypothesis):
transport along `p1Chart k s (p1Pt k s) = s`, `PushBC.stkBC`, the specialization `sheafFiber spEta`, `GenTr.genIso`.
* `paste4` (pasting four commutative squares); naturality of the pieces: `eqToHom_stalk_natural`, `resTrIso_natural`, `chainIso_natural`, `trIso_natural`,
  `genIso_natural`, `stkBC_natural`;
* **`spHom_natural`**: `(j_* φ)_s̄ ≫ spHom G' = spHom G ≫ φ_η̄`;
* `stalkEquivGen_val`, `stalkEquivInert_val` (both `rfl`) and **`spS_natural`** (elementwise, for lisse `G`, `G'`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpNat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt

section Pt

end Pt

section Paste

end Paste

section Tr

end Tr

section Chain

end Chain

section Gen

end Gen

section BC

end BC

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

theorem stalkEquivInert_val (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
    (x : stalk Λ ((push j Λ).obj G) s) :
    (Inert.stalkEquivInert K j s G hG hs x : stalk Λ G (GenBr.genPt A)) = (spHom j s hs G).hom x :=
  rfl

end P1

end RamanujanPetersson.EtCompact.SpNat

end

end

-- ===== S4.Def_RP_EtCompact_SpPr =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`

`SpNat.spHom` restricts along the chart with `StkTr.resStkIso` (built from `pullIsoRes`, a `leftAdjointUniq`, with no
germ formula). **`spHom' j s hs G`** does that step with `GalTr.resTrIso` (germ formulas in `GGerm`) instead:
* `thetaIso j s G` (an automorphism-type iso of `(j_* G)_s̄`) and **`spHom'_eq : spHom' G = θ.hom ≫ spHom G`**;
* `paste5`, **`spHom'_natural`**;
* **`stalkEquivInert' K j s G hG hs : (j_* G)_s̄ ≃ₗ M^{I_s}`** with `stalkEquivInert'_val` (underlying map `spHom'`);
* `eqToHom_gg` (transport of global germs along an equality of points).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpPr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpNat RamanujanPetersson.EtCompact.GGerm

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

theorem stalkEquivInert'_val (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
    (x : stalk Λ ((push j Λ).obj G) s) :
    (stalkEquivInert' j s hs K G hG x : stalk Λ G (GenBr.genPt A)) = (spHom' j s hs G).hom x := by
  rw [spHom'_eq]
  exact stalkEquivInert_val j s hs K G hG ((thetaIso j s G).hom.hom x)

end P1

end RamanujanPetersson.EtCompact.SpPr

end

end

-- ===== S4.Def_RP_EtCompact_FixLift =====
section

/-!
# S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point

* `eq_smul_one_of_iso`, `unitSh_stalk_span` (every element of `(Λ_X)_x̄` is `r • 1`), `resUnit_stalk_span`
  (every element of `(j^* Λ)_η̄` is `r • γ` with `γ = resTrIso⁻¹ (1_{j η̄})`);
* **`exists_fixed_lift`**: for an epi `g : E ⟶ Λ_{P¹}` with `j^* E` lisse and any `ψ : j^* Λ_{P¹} ≅ Λ_U`, some
  `w ∈ (j^* E)_η̄` is fixed by the inertia `I_s` of a closed point `s` and maps to `1` under `(j^* g ≫ ψ)_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.FixLift

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr RamanujanPetersson.EtCompact.SpOne

section Span

end Span

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

include hs in
/-- **(T7b) An inertia-fixed lift of `1`.** -/
theorem exists_fixed_lift {E : EtSh Λ (P1 k)} (g : E ⟶ unitSh Λ (P1 k)) [Epi g] (hE : IsLisse Λ ((res j Λ).obj E))
    (ψ : (res j Λ).obj (unitSh Λ (P1 k)) ≅ unitSh Λ (Spec (CommRingCat.of A))) :
    ∃ w : stalk Λ ((res j Λ).obj E) (GenBr.genPt A),
      w ∈ invH (EssSurj.fibRep A K ((res j Λ).obj E) hE) (Inert.inertP1 K j s) ∧
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((res j Λ).map g ≫ ψ.hom)).hom w = oneStalk Λ (GenBr.genPt A) := by
  have hep : Epi (((geomPtAt s).stalkF Λ).map g) := (epi_iff_stalk Λ g).1 inferInstance s
  obtain ⟨w1, hw1⟩ := (ModuleCat.epi_iff_surjective _).1 hep (oneStalk Λ s)
  let x := (((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app E)).hom w1
  have hval := stalkEquivInert'_val j s hs K ((res j Λ).obj E) hE x
  have himg := img_spHom' j s hs g w1 hw1
  obtain ⟨v, hv⟩ := resUnit_stalk_span j (GenBr.genPt A)
    ((((geomPtAt (GenBr.genPt A)).stalkF Λ).map ψ.inv).hom (oneStalk Λ (GenBr.genPt A)))
  have hg : (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((res j Λ).map g)).hom
      (stalkEquivInert' j s hs K ((res j Λ).obj E) hE x : stalk Λ ((res j Λ).obj E) (GenBr.genPt A)) =
      (resTrIso j (GenBr.genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (GenBr.genPt A))) :=
    (congrArg _ hval).trans himg
  have hiso : (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ψ.hom).hom
      ((((geomPtAt (GenBr.genPt A)).stalkF Λ).map ψ.inv).hom (oneStalk Λ (GenBr.genPt A))) =
      oneStalk Λ (GenBr.genPt A) :=
    congrArg (fun φ => ModuleCat.Hom.hom φ (oneStalk Λ (GenBr.genPt A)))
      ((((geomPtAt (GenBr.genPt A)).stalkF Λ).map_comp ψ.inv ψ.hom).symm.trans
        ((congrArg (((geomPtAt (GenBr.genPt A)).stalkF Λ).map) ψ.inv_hom_id).trans
          (((geomPtAt (GenBr.genPt A)).stalkF Λ).map_id _)))
  refine ⟨v • (stalkEquivInert' j s hs K ((res j Λ).obj E) hE x : stalk Λ ((res j Λ).obj E) (GenBr.genPt A)),
    (invH _ _).smul_mem v (stalkEquivInert' j s hs K ((res j Λ).obj E) hE x).2, ?_⟩
  exact ((congrArg (fun φ => ModuleCat.Hom.hom φ
      (v • (stalkEquivInert' j s hs K ((res j Λ).obj E) hE x : stalk Λ ((res j Λ).obj E) (GenBr.genPt A))))
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map_comp ((res j Λ).map g) ψ.hom)).trans
    (congrArg (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ψ.hom).hom
      ((LinearMap.map_smul _ v _).trans ((congrArg (v • ·) hg).trans hv.symm)))).trans hiso

end P1

end RamanujanPetersson.EtCompact.FixLift

end

end


