-- Prove2me | Definitions.hex_bf.hex_cb.Def_RPLib_FX_EC1b_016
-- name    : RPLib_FX_EC1b_016
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:00:44.151647+00:00
-- url     : https://prove2.me/theorems/bfcba277-2238-5b53-b6d6-e5268b3ff7db
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 016
-- statement:
--   File 016 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1b_Sq`: S4-Degeneration, C1G 4/15: **`σ` at `∞`** (task step (2); missing library items `sigP1_infPt`, `sLift`)
--   * `S4.Def_RP_EtArith_C1_RelEMap`: S4-EtArith-C1, R1b (RelEMap): the relative class is invariant under morphisms of extensions
--   * `S4.Def_RP_EtArith_C1b_Red5`: S4-EtArith-C1b, (O1) at `∞` reduced to the arithmetic step (S5)
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_45.hex_b0.Def_RPLib_FX_EC1b_002
import Definitions.hex_92.hex_e6.Def_RPLib_FX_EC1b_004
import Definitions.hex_6c.hex_8f.Def_RPLib_FX_EC1b_008
import Definitions.hex_56.hex_21.Def_RPLib_FX_EC1b_011

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 016

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1b_Sq`: S4-Degeneration, C1G 4/15: **`σ` at `∞`** (task step (2); missing library items `sigP1_infPt`, `sLift`)
* `S4.Def_RP_EtArith_C1_RelEMap`: S4-EtArith-C1, R1b (RelEMap): the relative class is invariant under morphisms of extensions
* `S4.Def_RP_EtArith_C1b_Red5`: S4-EtArith-C1b, (O1) at `∞` reduced to the arithmetic step (S5)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1b_Sq =====
section

/-!
# S4-Degeneration, C1G 4/15: **`σ` at `∞`** (task step (2); missing library items `sigP1_infPt`, `sLift`)

* **`c1g_sigP1_infPt`**: `σ_{P¹}` fixes `∞` (from `chartA1_sigP1`: `σ` preserves the chart image, and is bijective);
* **`c1g_exists_sigInf`**: a lift `σ∞ : Spec Ω∞ ⟶ Spec Ω∞` of `σ_{P¹}` at the geometric point `∞̄ = geomPtAt ∞`
  (`Ω∞ = κ(∞)^sep`; the residue map of `σ` at `∞` extends to `Ω∞` by `IsSepClosed.lift`);
  `sigInf τ`, `sigInf_spec τ`: the chosen lift;
* `c1gSq τ x σ hσ`: the morphism of `(𝟙, x̄)`-squares with `eP = eS = σ_{P¹}`, `σ` on points (input of
  `SqMor.stalkTr`, the stalk transport `F_x̄ ⟶ (σ^*F)_x̄`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtPBC.C1

section Sq

variable {k : Type} [Field k] (τ : k ≃+* k)

/-- **`σ_{P¹}` fixes `∞`.** -/
theorem c1g_sigP1_infPt : (sigP1 τ).hom.base (P1.infPt k) = P1.infPt k := by
  by_contra hne
  -- from Def_RP_EtCompact_P1Pts.lean (`P1.mem_range_chartA1_iff`)
  -- CHECK: membership in `(chartA1 k).opensRange` unfolds to `∃ a, (chartA1 k).base a = _` (as in `infPt_notMem`);
  --   fallback (as in `exists_p1Pt`, Def_RP_EtCompact_PushBC.lean): `have h := (P1.mem_range_chartA1_iff k _).2 hne;
  --   rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange] at h; exact h`
  obtain ⟨a, ha⟩ : ∃ a, (chartA1 k).base a = (sigP1 τ).hom.base (P1.infPt k) :=
    (P1.mem_range_chartA1_iff k _).2 hne
  -- from Def_RP_EtArith_A_SigP1.lean (`chartA1_sigP1`), Def_RP_EtArith_A_SigA1.lean (`sigA1`)
  have e2 : (sigA1 τ).hom.base ((sigA1 τ).inv.base a) = a := by
    change ((sigA1 τ).inv ≫ (sigA1 τ).hom).base a = a
    rw [Iso.inv_hom_id]
    rfl
  -- CHECK: `(f ≫ g).base x` is `g.base (f.base x)` by `rfl` (`Scheme.comp_base_apply`); fallback
  --   `by simpa only [Scheme.comp_base_apply, e2] using congrArg (fun φ => φ.base _) (chartA1_sigP1 τ)`
  have h1 : (sigP1 τ).hom.base ((chartA1 k).base ((sigA1 τ).inv.base a)) = (chartA1 k).base a :=
    (congrArg (fun φ => φ.base ((sigA1 τ).inv.base a)) (chartA1_sigP1 τ)).trans
      (congrArg (chartA1 k).base e2)
  have hinv : ∀ y : P1 k, (sigP1 τ).inv.base ((sigP1 τ).hom.base y) = y := by
    intro y
    change ((sigP1 τ).hom ≫ (sigP1 τ).inv).base y = y
    rw [Iso.hom_inv_id]
    rfl
  have h2 : (chartA1 k).base ((sigA1 τ).inv.base a) = P1.infPt k := by
    rw [← hinv ((chartA1 k).base ((sigA1 τ).inv.base a)), h1, ha, hinv]
  have hmem : P1.infPt k ∈ Set.range (chartA1 k) := ⟨_, h2⟩
  exact (P1.mem_range_chartA1_iff k _).1 hmem rfl
-- real mathematics assumed here: none

/-- **A lift of `σ_{P¹}` to the geometric point `∞̄`.** -/
theorem c1g_exists_sigInf : ∃ σ : Spec (CommRingCat.of (geomPtAt (P1.infPt k)).Ω) ⟶
    Spec (CommRingCat.of (geomPtAt (P1.infPt k)).Ω),
    (geomPtAt (P1.infPt k)).pt ≫ (sigP1 τ).hom = σ ≫ (geomPtAt (P1.infPt k)).pt := by
  -- the residue-field step, for a point `y` equal to `∞` (generalized so that `subst` applies)
  have key : ∀ (y : P1 k), y = P1.infPt k → ∀ ρ : (P1 k).residueField y ⟶
      CommRingCat.of (SeparableClosure ((P1 k).residueField (P1.infPt k))),
      ∃ σ : Spec (CommRingCat.of (SeparableClosure ((P1 k).residueField (P1.infPt k)))) ⟶
        Spec (CommRingCat.of (SeparableClosure ((P1 k).residueField (P1.infPt k)))),
        Spec.map ρ ≫ (P1 k).fromSpecResidueField y = σ ≫ (geomPtAt (P1.infPt k)).pt := by
    intro y hy ρ
    subst hy
    -- CHECK: `Algebra.IsSeparable κ (SeparableClosure κ)` and `IsSepClosed (SeparableClosure κ)` are Mathlib instances
    --   (used implicitly by `sep_map`, Def_RP_EtCompact_StkTr.lean); fallback: `haveI := ...` with Mathlib's
    --   `separableClosure.isSeparable` / `SeparableClosure.isSepClosed` (names to be looked up)
    obtain ⟨σr, hσr⟩ := c1g_lift_sep ((P1 k).residueField (P1.infPt k))
      (SeparableClosure ((P1 k).residueField (P1.infPt k))) (SeparableClosure ((P1 k).residueField (P1.infPt k)))
      ρ.hom
    refine ⟨Spec.map (CommRingCat.ofHom σr), ?_⟩
    -- from Def_RP_EtSheaves_Stalk.lean (`geomPtAt`): `pt = (SpecToEquivOfField Ω X).symm ⟨x, algebraMap⟩`,
    -- which is `Spec.map (algebraMap) ≫ X.fromSpecResidueField x` by definition (as used in `exists_galAct_eq`)
    change _ = Spec.map (CommRingCat.ofHom σr) ≫ (Spec.map (CommRingCat.ofHom
      (algebraMap ((P1 k).residueField (P1.infPt k)) (SeparableClosure ((P1 k).residueField (P1.infPt k))))) ≫
        (P1 k).fromSpecResidueField (P1.infPt k))
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    -- CHECK: `(ofHom a ≫ ofHom b).hom x = b (a x)` by `rfl`; fallback
    --   `ext x; simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]; exact (hσr x).symm`
    exact CommRingCat.hom_ext (RingHom.ext fun x => (hσr x).symm)
  obtain ⟨σ, hσ⟩ := key _ (c1g_sigP1_infPt τ)
    ((sigP1 τ).hom.residueFieldMap (P1.infPt k) ≫ CommRingCat.ofHom
      (algebraMap ((P1 k).residueField (P1.infPt k)) (SeparableClosure ((P1 k).residueField (P1.infPt k)))))
  refine ⟨σ, Eq.trans ?_ hσ⟩
  change (Spec.map (CommRingCat.ofHom
      (algebraMap ((P1 k).residueField (P1.infPt k)) (SeparableClosure ((P1 k).residueField (P1.infPt k))))) ≫
        (P1 k).fromSpecResidueField (P1.infPt k)) ≫ (sigP1 τ).hom = _
  -- CHECK: Mathlib `Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (f : X ⟶ Y) (x) :
  --   Spec.map (f.residueFieldMap x) ≫ Y.fromSpecResidueField (f.base x) = X.fromSpecResidueField x ≫ f`
  --   (used in this direction in `exists_galAct_eq`, Def_RP_EtCompact_FibPt.lean)
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc,
    ← Spec.map_comp]
  rfl
-- real mathematics assumed here: none

-- real mathematics assumed here: none

end Sq

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1_RelEMap =====
section

/-!
# S4-EtArith-C1, R1b (RelEMap): the relative class is invariant under morphisms of extensions

* `relPair_map`, `relClass_map` (algebra): an equivariant map `ψ : E → E'` with `ψ ∘ i = i'` carries the
  relative pair of `(w, w')` to that of `(ψ w, ψ ∘ w')`;
* `RHom E E'`: a morphism of `RExt`s (`θ₁, θ₂` commuting with `f, g` and the identifications on `U`);
* **`RExt.relEOf_map`**: `E'.relEOf (θ₂ ∘ ε) = E.relEOf ε`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.RelDat

section Alg

end Alg

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  {j : Spec (CommRingCat.of A) ⟶ P1 k} [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable {E E' : RExt j G} (φ : RHom E E')

omit [IsAlgClosed k] [IsDomain A] in
theorem RHom.a_inv : E.a.inv ≫ (res j Λ).map φ.θ₁ = E'.a.inv := by
  rw [← cancel_mono E'.a.hom, Category.assoc, φ.wa, Iso.inv_hom_id, Iso.inv_hom_id]

omit [IsAlgClosed k] [IsDomain A] in
theorem RHom.eps (b : P1 k) (ε : stalk Λ E.X₂ b) (hε : (((geomPtAt b).stalkF Λ).map E.g).hom ε = oneStalk Λ b) :
    (((geomPtAt b).stalkF Λ).map E'.g).hom ((((geomPtAt b).stalkF Λ).map φ.θ₂).hom ε) = oneStalk Λ b := by
  rw [← hε, ← φ.w₂, Functor.map_comp]
  rfl

omit [IsAlgClosed k] in
theorem RHom.gs_i (m : stalk Λ G (genPt A)) : gs A ((res j Λ).map φ.θ₂) (gs A E.SU.f m) = gs A E'.SU.f m := by
  have h : E.SU.f ≫ (res j Λ).map φ.θ₂ = E'.SU.f := by
    show (E.a.inv ≫ (res j Λ).map E.f) ≫ (res j Λ).map φ.θ₂ = E'.a.inv ≫ (res j Λ).map E'.f
    rw [Category.assoc, ← Functor.map_comp, φ.w₁, Functor.map_comp, ← Category.assoc, φ.a_inv]
  rw [← h]
  simp only [gs, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1b_Red5 =====
section

/-!
# S4-EtArith-C1b, (O1) at `∞` reduced to the arithmetic step (S5)

`C1gS5`: the stabiliser statement (S5) for a twisted stabiliser `g` at `p1Pt ∞`.
`c1g_spTwG_of_S5`: `C1gS5 → C1gSpTwG` at `chartA1 k`, `bInf k` (S2, S3, S4 and the formal assembly are proved).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB2T RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithP RamanujanPetersson.EtLeray RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

open RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtSpecial

section Red5

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]

/-- a lift of `σ_{P¹}` at any point equal to `∞`. -/
theorem c1g_exists_sig_eqInf (x : P1 k) (h : x = P1.infPt k) :
    ∃ σ : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ Spec (CommRingCat.of (geomPtAt x).Ω),
      (geomPtAt x).pt ≫ (sigP1 τ).hom = σ ≫ (geomPtAt x).pt := by
  subst h
  exact c1g_exists_sigInf τ

end Red5

end RamanujanPetersson.Degeneration

end


end


