-- Prove2me | Definitions.hex_e1.hex_0b.Def_RPLib_FX_EtArithC1_005
-- name    : RPLib_FX_EtArithC1_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:14:28.500729+00:00
-- url     : https://prove2.me/theorems/e10b89c5-0a57-52a9-bbc0-65729bbe73dd
-- title:
--   Degree-0 compactly supported cohomology of lisse sheaves on punctured lines, library file 005
-- statement:
--   File 005 of the library for degree-0 compactly supported cohomology of lisse sheaves on punctured lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_EtCompact_BdH0`: S4-EtCompact, E6b (O9c-1): degree 0 of the boundary sequence
--   * `S4.Def_RP_EtCompact_RelVa`: S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit
--
--   **Formalization note.** One file of a library formalizing compactly supported étale cohomology of sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) on open subschemes $U$ of the projective line $\mathbb P^1_k$ over an algebraically closed field: the compactification `P1.cptOf j` ($U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$), $H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G)$, the comparison of $H^0_c$ with $H^0(\mathbb P^1_k, j_* G)$ and the boundary map to the points of $\mathbb P^1_k \setminus U$, and the description of $H^0$ of a lisse sheaf through the étale fundamental group, leading to `hc_zero_A1` ($H^0_c(\mathbb A^1_k, G) = 0$) and `hc_zero_U` ($H^0_c(U, G) = 0$ for $U = \mathbb A^1_K \setminus Z(g)$) for lisse $G$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_ea.hex_f9.Def_RPLib_FX_EtArithC1_001
import Definitions.hex_a7.hex_80.Def_RPLib_FX_EtArithC1_003

/-!
# Degree-0 compactly supported cohomology of lisse sheaves on the affine line and on punctured lines, library file 005

Declarations of the formalization of H^0_c(U, G) = 0 for lisse étale sheaves G of Λ-modules on U = A^1
and on U = A^1 minus the zeros of a polynomial over an algebraically closed field, computed with the
compactification U ⊆ P^1 → Spec k: comparison of H^0_c with H^0(P^1, j_* G), the boundary map to the points
at infinity and the fundamental-group description of H^0 of a lisse sheaf (hc_zero_A1, hc_zero_U), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_EtCompact_BdH0`: S4-EtCompact, E6b (O9c-1): degree 0 of the boundary sequence
* `S4.Def_RP_EtCompact_RelVa`: S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_BdSeq =====
section

/-!
# S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`

For an open immersion `j : U ⟶ X` and `G` on `U`:
* `cnt j G : j_! j^* j_* G ⟶ j_* G` (the counit; mono), `bdQ j G` its cokernel, **`bd_shortExact`**;
* `lshIso j G : j_! G ≅ j_! j^* j_* G`; the long exact sequence maps `cmp` (`H^n(j_! G) → H^n(j_* G)`) and
  `toQ`; elementwise exactness **`bd_exact₂`**, `toQ_cmp`, **`cmp_exact`**.

The boundary map `bdδ` and the other exactness statements are in `Def_RP_EtCompact_BdLes`, the injectivity and
surjectivity of `cmp` and `H^0(X, j_* G) ≃ H^0(U, G)` in `Def_RP_EtCompact_BdCmp`, the `P¹` part in
`Def_RP_EtCompact_BdP1`. (Split for compile time: every declaration mentioning `H` costs the kernel ≥ 2 s.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

theorem cmp_apply (G : EtSh Λ U) (n : ℕ) (x : H Λ ((lsh j Λ).obj G) n) :
    cmp j G n x = Hmap Λ (bdSC j G).f n (Hiso Λ (lshIso j G) n x) :=
  rfl

/-- `toQ ∘ cmp = 0`. -/
theorem toQ_cmp (G : EtSh Λ U) (n : ℕ) (x : H Λ ((lsh j Λ).obj G) n) : toQ j G n (cmp j G n x) = 0 := by
  rw [cmp_apply, toQ, Hmap_apply, Hmap_apply, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀, (bdSC j G).zero, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtCompact_RelFull =====
section

/-!
# S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)

`x0 : X` lies in every nonempty open of `X`, `G` is a locally constant etale sheaf on `X` with charts at `x0`
(`FullAbs.HChart`), `V : X.Etale`. A function `μ` from the lifts of `x̄₀ = geomPtAt x0` to `V` into the stalk `G_x̄₀`
which is Galois-equivariant (`Equi`) is the germ function of a section of `G` over `V` (`exists_sec`). The proof is
the gluing argument of `FullAbs.exists_good`, with the local existence `LocalEx.exists_good` redone for `μ`.

* `orbFun b m`: the equivariant function extending `b ↦ m` along the Galois orbit of `b` (zero elsewhere), for `m`
  fixed by the stabilizer of `b` (`orbFun_equi`, `orbFun_val`).
* **`exists_sec_orb`**: under the same hypotheses, a section of `G` over `V` with germ `m` at `b`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X) (G : EtSh Λ X) {V : X.Etale}

variable {x0 G}

theorem good_map {μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0} {T T' : X.Etale} (g : T ⟶ V)
    (k : T' ⟶ T) {y : G.obj.obj (op T)} (hy : Good x0 G μ g y) :
    Good x0 G μ (k ≫ g) ((G.obj.map k.op).hom y) := fun a => by
  have e : (geomPtAt x0).point.fiber.map (k ≫ g) a =
      (geomPtAt x0).point.fiber.map g ((geomPtAt x0).point.fiber.map k a) :=
    Functor.map_comp_apply (geomPtAt x0).point.fiber k g a
  exact (FullAbs.germ_map x0 G k a y).trans ((hy ((geomPtAt x0).point.fiber.map k a)).trans (congrArg μ e.symm))

/-- **Local existence** on a chart trivialising `G` with at most one point over `x0`. -/
theorem exists_good_chart {μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0} (hμ : Equi x0 G μ)
    {T : Scheme.{u}} (h : T ⟶ X) [Etale h] (M : ModuleCat.{u} Λ) (e : (pull h Λ).obj G ≅ constSh Λ T M)
    (huniq : ∀ w₁ w₂ : T, h w₁ = x0 → h w₂ = x0 → w₁ = w₂) (g : (etComp h).obj (etId T) ⟶ V) :
    ∃ y : G.obj.obj (op ((etComp h).obj (etId T))), Good x0 G μ g y := by
  by_cases hne : Nonempty ((geomPtAt x0).point.fiber.obj ((etComp h).obj (etId T)))
  swap
  · exact ⟨0, fun b => (hne ⟨b⟩).elim⟩
  obtain ⟨b0⟩ := hne
  have hc0 : h (((geomPtAt x0).liftOf b0).left
      (IsLocalRing.closedPoint (SeparableClosure (X.residueField x0)))) = (geomPtAt x0).center :=
    (LocalEx.centre_over_chart x0 h b0).trans (center_geomPtAt x0).symm
  obtain ⟨t, -, htx⟩ := exists_geomPt_lift (Y := T) h (geomPtAt x0) _ hc0
  have key : ∀ P : GeomPt X, t.map h = P → ∃ b' : P.point.fiber.obj ((etComp h).obj (etId T)),
      ∀ v : (P.stalkF Λ).obj G, ∃ y : G.obj.obj (op ((etComp h).obj (etId T))),
        (P.point.toPresheafFiber _ b' G.obj).hom y = v := by
    rintro P rfl
    exact ⟨liftX h t t.top, fun v => exists_germ_of_triv h G M e t v⟩
  obtain ⟨b', hb'⟩ := key _ htx
  obtain ⟨y, hy⟩ := hb' (μ ((geomPtAt x0).point.fiber.map g b'))
  refine ⟨y, fun b => ?_⟩
  have hab := huniq _ _ (LocalEx.centre_over_chart x0 h b') (LocalEx.centre_over_chart x0 h b)
  obtain ⟨σ, rfl⟩ := Trans.exists_galAct_eq x0 _ b' b hab
  have hnat := ConcreteCategory.congr_hom ((galAct x0 σ).naturality g) b'
  simp only [CategoryTheory.comp_apply] at hnat
  exact (Trans.galRep_germ x0 Λ G σ _ b' y).symm.trans ((congrArg (galRep Λ G x0 σ) hy).trans
    ((hμ σ _).symm.trans (congrArg μ hnat)))

/-- **Relative fullness**: an equivariant germ function on the lifts to `V` is the germ function of a section. -/
theorem exists_sec (hgen : ∀ O : Set X, IsOpen O → O.Nonempty → x0 ∈ O) (hG : IsLocConst Λ G)
    (hch : FullAbs.HChart x0 G) {μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0} (hμ : Equi x0 G μ) :
    ∃ y : G.obj.obj (op V), ∀ a, ((geomPtAt x0).point.toPresheafFiber V a G.obj).hom y = μ a := by
  let R : Sieve V :=
    { arrows := fun _ g => ∃ y, Good x0 G μ g y
      downward_closed := fun {W W'} {g} (hg : ∃ y, Good x0 G μ g y) k => by
        obtain ⟨y, hy⟩ := hg
        exact ⟨_, good_map g k hy⟩ }
  have hR : R ∈ X.smallEtaleTopology V := by
    refine (mem_smallEtale_iff V R).2 fun u => ?_
    obtain ⟨T, h, _, g, w, hw, ⟨M, ⟨e⟩⟩, huniq⟩ := hch V u
    exact ⟨_, g, w, exists_good_chart hμ h M e huniq g, hw⟩
  obtain ⟨s, hs, -⟩ := existsUnique_glueS G R hR (fun _ _ hg => Classical.choose hg) (by
    intro V₁ V₂ W g₁ g₂ h₁ h₂ k₁ k₂ hk
    refine GenUniq.eq_of_germ x0 hgen hG W _ _ fun a => ?_
    refine ((FullAbs.germ_map x0 G k₁ a _).trans (Classical.choose_spec h₁ _)).trans
      (Eq.trans ?_ ((FullAbs.germ_map x0 G k₂ a _).trans (Classical.choose_spec h₂ _)).symm)
    exact congrArg μ ((Functor.map_comp_apply (geomPtAt x0).point.fiber k₁ g₁ a).symm.trans
      ((congrArg (fun m => (geomPtAt x0).point.fiber.map m a) hk).trans
        (Functor.map_comp_apply (geomPtAt x0).point.fiber k₂ g₂ a))))
  refine ⟨s, fun a => ?_⟩
  obtain ⟨W, g, hg, b, rfl⟩ := (geomPtAt x0).point.jointly_surjective R hR a
  exact (FullAbs.germ_map x0 G g b s).symm.trans
    ((congrArg ((geomPtAt x0).point.toPresheafFiber W b G.obj).hom (hs g hg)).trans
      (Classical.choose_spec hg b))

end RamanujanPetersson.EtCompact.RelFull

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

variable {Λ : Type u} [CommRing Λ]

/-- Every element of `(j^* Λ_X)_y` is a multiple of `γ = resTrIso⁻¹ (1_{j y})`. -/
theorem resUnit_stalk_span {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (x : U)
    (y : stalk Λ ((res j Λ).obj (unitSh Λ X)) x) :
    ∃ r : Λ, y = r • (resTrIso j x Λ (unitSh Λ X)).inv.hom (oneStalk Λ (j x)) := by
  obtain ⟨r, hr⟩ := unitSh_stalk_span (j x) ((resTrIso j x Λ (unitSh Λ X)).hom.hom y)
  refine ⟨r, ?_⟩
  rw [← LinearMap.map_smul, ← hr]
  exact (congrArg (fun φ => ModuleCat.Hom.hom φ y) (resTrIso j x Λ (unitSh Λ X)).hom_inv_id).symm

end Span

section P1

end P1

end RamanujanPetersson.EtCompact.FixLift

end

end

-- ===== S4.Def_RP_EtCompact_RelDat =====
section

/-!
# S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation

`j : Spec A ⟶ P¹` open, `G` lisse on `Spec A`, `X₁ := j_! j^* j_* G` (the first term of the boundary sequence),
`s : Λ_{P¹} ⟶ I/X₁` (`I` the injective hull `Injective.under X₁`), `E_s := pbSES s`:

* `isIso_res_cnt`, `aIso : j^* X₁ ≅ G`; `SU`, `hSU` (`0 → G → j^* E_s → Λ_U → 0`), `hP` (lisse), `hR`;
* `lift` (`w`, a lift of `1` at `η̄`), `eps` (a lift of `1` at a boundary point `b`), `vS` (`ψ⁻¹ 1 = v • γ`),
  `wb` (`w'_b := v • sp_b (unit_b ε_b)`), `gs_wb`, `wb_fix` (fixed by the inertia `I_b`);
* **`relD s ∈ H¹_c`**, the class of the relative data, and **`relD_eq`** (any lift `w` computes it).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

variable (Λ) in
/-- The scalar `v` with `ψ⁻¹ 1 = v • γ` in `(j^* Λ)_η̄` (`γ = resTrIso⁻¹ 1`). -/
def vS : Λ := Classical.choose (FixLift.resUnit_stalk_span j (genPt A)
  ((((geomPtAt (genPt A)).stalkF Λ).map (resUnitIsoOf (Λ := Λ) j).inv).hom (oneStalk Λ (genPt A))))

omit [IsAlgClosed k] in
theorem vS_spec : (((geomPtAt (genPt A)).stalkF Λ).map (resUnitIsoOf (Λ := Λ) j).inv).hom (oneStalk Λ (genPt A)) =
    vS Λ j • (resTrIso j (genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (genPt A))) :=
  Classical.choose_spec (FixLift.resUnit_stalk_span j (genPt A) _)

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_BdH0 =====
section

/-!
# S4-EtCompact, E6b (O9c-1): degree 0 of the boundary sequence

* `cmp_injective_zero`: `H^0(X, j_! G) → H^0(X, j_* G)` is injective;
* `precompAddEquiv`: precomposition with an isomorphism as an additive equivalence of hom groups;
* **`h0Push`**: `H^0(X, j_* G) ≃ H^0(U, G)` (adjunction `j^* ⊣ j_*` and `j^* Λ_X ≅ Λ_U`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- `H^0(X, j_! G) → H^0(X, j_* G)` is injective. -/
theorem cmp_injective_zero (G : EtSh Λ U) : Function.Injective (cmp j G 0) := by
  have hm : Mono (bdSC j G).f := mono_lshAdj_counit j Λ ((push j Λ).obj G)
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  refine (Hiso Λ (lshIso j G) 0).map_eq_zero_iff.1 ?_
  rw [cmp_apply, Hmap_apply] at hx
  generalize Hiso Λ (lshIso j G) 0 x = y at hx ⊢
  rw [← Abelian.Ext.mk₀_addEquiv₀_apply y, Abelian.Ext.mk₀_comp_mk₀] at hx
  have h0 : Abelian.Ext.addEquiv₀ y ≫ (bdSC j G).f = 0 := (Abelian.Ext.mk₀_eq_zero_iff _).1 hx
  have h1 : Abelian.Ext.addEquiv₀ y = 0 := by
    rw [← cancel_mono (bdSC j G).f, zero_comp]
    exact h0
  exact Abelian.Ext.addEquiv₀.injective (h1.trans (map_zero _).symm)

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtCompact_RelVa =====
section

/-!
# S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit

* `h0Eval_mk₀`, `h0Eval_Hmap_mk₀`, `vS_isUnit`, `h0Push_mk₀`, `bdδ_toQ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

universe u

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

omit [IsAlgClosed k] in
/-- `v` is a unit. -/
theorem vS_isUnit : IsUnit (vS Λ j) := by
  obtain ⟨r, hr⟩ := FixLift.unitSh_stalk_span (genPt A)
    ((((geomPtAt (genPt A)).stalkF Λ).map (resUnitIsoOf (Λ := Λ) j).hom).hom
      ((resTrIso j (genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (genPt A)))))
  have h := psi_inv_one (Λ := Λ) j
  rw [vS_spec, LinearMap.map_smul, hr, smul_smul] at h
  have h2 := congrArg (unitCoord Λ (genPt A)) h
  rw [LinearMap.map_smul, unitCoord_oneStalk, smul_eq_mul, mul_one] at h2
  exact IsUnit.of_mul_eq_one _ h2

end RamanujanPetersson.EtCompact.RelDat

end

end


