-- Prove2me | Definitions.hex_14.hex_ea.Def_RPLib_FX_EC1b_005
-- name    : RPLib_FX_EC1b_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:15:17.881043+00:00
-- url     : https://prove2.me/theorems/14ea7832-e1b4-532b-8f16-5a5f1f5c6a34
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 005
-- statement:
--   File 005 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_ExtCls`: S4-EtArith-C1, R2a (ExtCls): `closedH` along `𝟙 X` on `Ext¹`
--   * `S4.Def_RP_EtArith_C1b_CubeG`: S4-EtArith-C1b, (S2) cube identity with free composites, and the `sqQ` reading
--   * `S4.Def_RP_EtArith_C1b_ChTr`: S4-EtArith-C1b, (O1) sub-target S4a: stalk transport through `chainIso`
--   * `S4.Def_RP_EtArith_C1b_SLiftCh`: S4-Degeneration, C1G 14/15: **the Frobenius lift on the chart at `s`** (v3; missing library item `sLift_chart`)
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_d6.hex_fa.Def_RPLib_FX_EtArithC2_004
import Definitions.hex_9a.hex_76.Def_RPLib_FX_Lisse2D_078

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 005

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_ExtCls`: S4-EtArith-C1, R2a (ExtCls): `closedH` along `𝟙 X` on `Ext¹`
* `S4.Def_RP_EtArith_C1b_CubeG`: S4-EtArith-C1b, (S2) cube identity with free composites, and the `sqQ` reading
* `S4.Def_RP_EtArith_C1b_ChTr`: S4-EtArith-C1b, (O1) sub-target S4a: stalk transport through `chainIso`
* `S4.Def_RP_EtArith_C1b_SLiftCh`: S4-Degeneration, C1G 14/15: **the Frobenius lift on the chart at `s`** (v3; missing library item `sLift_chart`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_ExtCls =====
section

/-!
# S4-EtArith-C1, R2a (ExtCls): `closedH` along `𝟙 X` on `Ext¹`

* `mapExact_isoId`: for an exact `R : C ⥤ C` with `τ : R ≅ 𝟭`, `R [S] = τ_{X₃} ∘ [S] ∘ τ⁻¹_{X₁}`;
* `unit_pullConst_id`: `η_{M_X} ≫ (𝟙 X)_* (pullConst (𝟙 X) M).hom = pushId⁻¹_{M_X}` (both sides are maps
  out of a constant sheaf; compared through `constantSheafAdj` and the naturality of `toSheafify`);
* **`closedH_id`**: `closedH Λ (𝟙 X) B 1 x = x ∘ mk₀ (pushId_B)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

universe w v u

section Gen

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (R : C ⥤ C) [R.Additive]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R] (τ : R ≅ 𝟭 C)

/-- `R [S] = τ_{X₃} ∘ [S] ∘ τ⁻¹_{X₁}` for an exact `R ≅ 𝟭`. -/
theorem mapExact_isoId {S : ShortComplex C} (hS : S.ShortExact) :
    hS.extClass.mapExactFunctor R =
      ((Ext.mk₀ (τ.hom.app S.X₃)).comp hS.extClass (zero_add 1)).comp (Ext.mk₀ (τ.inv.app S.X₁))
        (add_zero 1) := by
  have hn : hS.extClass.comp (Ext.mk₀ (τ.inv.app S.X₁)) (add_zero 1) =
      (Ext.mk₀ (τ.inv.app S.X₃)).comp (hS.map_of_exact R).extClass (zero_add 1) :=
    hS.extClass_naturality (hS.map_of_exact R)
    { τ₁ := τ.inv.app S.X₁, τ₂ := τ.inv.app S.X₂, τ₃ := τ.inv.app S.X₃,
      comm₁₂ := (τ.inv.naturality S.f).symm, comm₂₃ := (τ.inv.naturality S.g).symm }
  rw [Ext.mapExactFunctor_extClass, Ext.comp_assoc_of_third_deg_zero, hn]
  erw [Ext.mk₀_comp_mk₀_assoc]
  rw [Iso.hom_inv_id_app]
  erw [Ext.mk₀_id_comp]

end Gen

variable (Λ : Type u) [CommRing Λ]

/-- `η_{M_X} ≫ (𝟙 X)_* (pullConst (𝟙 X) M).hom = pushId⁻¹_{M_X}`. -/
theorem unit_pullConst_id (X : Scheme.{u}) (M : ModuleCat.{u} Λ) :
    (pullAdj (𝟙 X) Λ).unit.app (constSh Λ X M) ≫ (push (𝟙 X) Λ).map (pullConst Λ (𝟙 X) M).hom =
      (pushId Λ X).inv.app (constSh Λ X M) := by
  apply ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} Λ)
    (terminalIsTerminal (C := X.Etale))).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp]
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app
    ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} Λ)
      (terminalIsTerminal (C := X.Etale))).comp (pullAdj (𝟙 X) Λ))
    ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} Λ)
      ((terminalIsTerminal (C := X.Etale)).isTerminalObj (etPull (𝟙 X)))).ofNatIsoRight (Iso.refl _)) M
  rw [Adjunction.comp_unit_app, Category.assoc] at h1
  refine h1.trans ?_
  ext s
  change ((toSheafify X.smallEtaleTopology ((Functor.const _).obj M)).app
      (op ((etPull (𝟙 X)).obj (⊤_ X.Etale)))).hom s =
    (((pushId Λ X).inv.app (constSh Λ X M)).hom.app (op (⊤_ X.Etale))).hom
      (((toSheafify X.smallEtaleTopology ((Functor.const _).obj M)).app (op (⊤_ X.Etale))).hom s)
  refine Eq.trans ?_ (EtArithA.pushId_inv_sec X (constSh Λ X M) (⊤_ X.Etale) _).symm
  have hn := (toSheafify X.smallEtaleTopology ((Functor.const _).obj M)).naturality
    (etPullIdC (⊤_ X.Etale)).hom.op
  have hn' := congrArg (fun q => q.hom s) hn
  simp only [Functor.const_obj_map, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.id_apply] at hn'
  exact hn'

variable {Λ}

/-- **`closedH` along `𝟙 X` on `Ext¹`**: `closedH Λ (𝟙 X) B 1 x = x ∘ mk₀ (pushId_B)`. -/
theorem closedH_id {X : Scheme.{u}} (B : EtSh Λ X) (x : H Λ ((push (𝟙 X) Λ).obj B) 1) :
    closedH Λ (𝟙 X) B 1 x = x.comp (Ext.mk₀ ((pushId Λ X).hom.app B)) (add_zero 1) := by
  obtain ⟨s, rfl⟩ := exists_extClass_eq x
  have hS := pbSES_shortExact s
  have key : (extAdjEquiv (pullAdj (𝟙 X) Λ) (unitSh Λ X) B 1).symm hS.extClass =
      (Ext.mk₀ (pullConst Λ (𝟙 X) (ModuleCat.of Λ Λ)).hom).comp
        (hS.extClass.comp (Ext.mk₀ ((pushId Λ X).hom.app B)) (add_zero 1)) (zero_add 1) := by
    rw [AddEquiv.symm_apply_eq, extAdjEquiv_apply, extAdjMap_apply, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
      mapExact_isoId (push (𝟙 X) Λ) (pushId Λ X) hS]
    have e1 : (pullAdj (𝟙 X) Λ).unit.app (unitSh Λ X) ≫
        (push (𝟙 X) Λ).map (pullConst Λ (𝟙 X) (ModuleCat.of Λ Λ)).hom ≫
          (pushId Λ X).hom.app (unitSh Λ X) = 𝟙 _ := by
      rw [← Category.assoc, unit_pullConst_id, Iso.inv_hom_id_app]
    have e2 : (pushId Λ X).inv.app ((push (𝟙 X) Λ).obj B) ≫
        (push (𝟙 X) Λ).map ((pushId Λ X).hom.app B) = 𝟙 _ := by
      rw [← (pushId Λ X).inv.naturality]
      exact (pushId Λ X).hom_inv_id_app B
    simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀]
    rw [e1, e2, Ext.mk₀_id_comp]
    exact (Ext.comp_mk₀_id _).symm
  unfold closedH
  rw [AddEquiv.trans_apply, key]
  change (Ext.mk₀ (pullConst Λ (𝟙 X) (ModuleCat.of Λ Λ)).inv).comp _ (zero_add 1) = _
  rw [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1b_CubeG =====
section

/-!
# S4-EtArith-C1b, (S2) cube identity with free composites, and the `sqQ` reading

`c1g_bc_cube_gen`: `c1g_bc_cube` with the composites `gV = eV ≫ c = c ≫ eP` and `gB = eB ≫ i = i ≫ eU` as free
arguments. `c1g_sqQ_inv_pci`: `(sqQ eV eP c c hc).inv` is the `pullCompIso'` composite through `c ≫ eP`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1

universe u

section CubeG

variable (Λ : Type u) [CommRing Λ]

theorem c1g_pullCongr_refl_hom_app {X Y : Scheme.{u}} (a : X ⟶ Y) (h : a = a) (Q : EtSh Λ Y) :
    (pullCongr Λ h).hom.app Q = 𝟙 _ := rfl

theorem c1g_sqQ_inv_app0 {P V : Scheme.{u}} (c : V ⟶ P) (eP : P ⟶ P) (eV : V ⟶ V) (hc : c ≫ eP = eV ≫ c)
    (Q : EtSh Λ P) :
    (Mate.sqQ (Λ := Λ) eV eP c c hc).inv.app Q = ((pullCompIso Λ eV c).inv.app Q ≫
      (pullCongr Λ hc).inv.app Q) ≫ (pullCompIso Λ c eP).hom.app Q := rfl

theorem c1g_sqQ_inv_pci {P V : Scheme.{u}} (c : V ⟶ P) (eP : P ⟶ P) (eV : V ⟶ V) (hc : c ≫ eP = eV ≫ c)
    (Q : EtSh Λ P) :
    (Mate.sqQ (Λ := Λ) eV eP c c hc).inv.app Q =
      (pullCompIso' Λ eV c (c ≫ eP) hc).inv.app Q ≫ (pullCompIso' Λ c eP (c ≫ eP) rfl).hom.app Q := by
  rw [c1g_sqQ_inv_app0, pullCompIso', pullCompIso', Iso.trans_inv, Iso.trans_hom, NatTrans.comp_app,
    NatTrans.comp_app, c1g_pullCongr_refl_hom_app, Category.id_comp]

end CubeG

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_ChTr =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S4a: stalk transport through `chainIso`

Open immersions `j' : B ⟶ X`, `i : B ⟶ Y`, automorphisms `eB eX eY` with `j' ≫ eX = eB ≫ j'`,
`i ≫ eY = eB ≫ i`, a point `η : B` and a lift `ℓ` of `eB` at `η̄`. `c1g_chain_tr`: `chainIso` carries the transport
along `c1gSigO j' η ℓ` (followed by the base change cell `Ψ`) to the transport along `c1gSigO i η ℓ`.
`c1g_chain_key`: the morphism identity behind it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1

universe u

section ChTr

variable (Λ : Type u) [CommRing Λ]

variable {X Y B : Scheme.{u}} (j' : B ⟶ X) [IsOpenImmersion j'] (i : B ⟶ Y) [IsOpenImmersion i]

/-- The morphism identity behind `c1g_chain_tr`. -/
theorem c1g_chain_key (eB : B ⟶ B) (eX : X ⟶ X) (eY : Y ⟶ Y) (wj : j' ≫ eX = eB ≫ j') (hci : i ≫ eY = eB ≫ i)
    (G : EtSh Λ Y) :
    (Mate.sqQ (Λ := Λ) eB eX j' j' wj).inv.app ((push j' Λ).obj ((pull i Λ).obj G)) ≫
        (pullIsoRes j' Λ).hom.app ((pull eX Λ).obj ((push j' Λ).obj ((pull i Λ).obj G))) ≫
        (res j' Λ).map ((bcCell Λ eB eX j' j' wj).app ((pull i Λ).obj G) ≫
          (push j' Λ).map ((pullCompIso' Λ eB i (i ≫ eY) hci).inv.app G ≫ (pullCompIso' Λ i eY (i ≫ eY) rfl).hom.app G ≫
            (pullIsoRes i Λ).hom.app ((pull eY Λ).obj G))) ≫
        (resAdj j' Λ).counit.app ((res i Λ).obj ((pull eY Λ).obj G)) =
      (pull eB Λ).map ((pullAdj j' Λ).counit.app ((pull i Λ).obj G)) ≫
        (Mate.sqQ (Λ := Λ) eB eY i i hci).inv.app G ≫ (pullIsoRes i Λ).hom.app ((pull eY Λ).obj G) := by
  have hn := (pullIsoRes j' Λ).hom.naturality ((bcCell Λ eB eX j' j' wj).app ((pull i Λ).obj G) ≫
          (push j' Λ).map ((pullCompIso' Λ eB i (i ≫ eY) hci).inv.app G ≫ (pullCompIso' Λ i eY (i ≫ eY) rfl).hom.app G ≫
            (pullIsoRes i Λ).hom.app ((pull eY Λ).obj G)))
  have hu := Adjunction.leftAdjointUniq_hom_app_counit (pullAdj j' Λ) (resAdj j' Λ)
    ((res i Λ).obj ((pull eY Λ).obj G))
  have hb := bcCell_counit (Λ := Λ) eB eX j' j' wj ((pull i Λ).obj G)
  have hc := (pullAdj j' Λ).counit_naturality ((pullCompIso' Λ eB i (i ≫ eY) hci).inv.app G ≫
    (pullCompIso' Λ i eY (i ≫ eY) rfl).hom.app G ≫ (pullIsoRes i Λ).hom.app ((pull eY Λ).obj G))
  rw [c1g_sqQ_inv_pci Λ i eY eB hci G, ← reassoc_of% hn]
  erw [hu]
  rw [(pull j' Λ).map_comp, Category.assoc, hc]
  erw [reassoc_of% hb]
  rw [Iso.inv_hom_id_app_assoc]
  simp only [Category.assoc]

/-- `res j' (j'_* p) ≫ counit = pullIsoRes⁻¹ ≫ counit ≫ p` for `p = pullIsoRes i`. -/
theorem c1g_chain_key2 (G : EtSh Λ Y) :
    (res j' Λ).map ((push j' Λ).map ((pullIsoRes i Λ).hom.app G)) ≫ (resAdj j' Λ).counit.app ((res i Λ).obj G) =
      (pullIsoRes j' Λ).inv.app ((push j' Λ).obj ((pull i Λ).obj G)) ≫ (pullAdj j' Λ).counit.app ((pull i Λ).obj G) ≫
        (pullIsoRes i Λ).hom.app G := by
  have hn := (pullIsoRes j' Λ).hom.naturality ((push j' Λ).map ((pullIsoRes i Λ).hom.app G))
  have hu := Adjunction.leftAdjointUniq_hom_app_counit (pullAdj j' Λ) (resAdj j' Λ) ((res i Λ).obj G)
  rw [← cancel_epi ((pullIsoRes j' Λ).hom.app ((push j' Λ).obj ((pull i Λ).obj G))), Iso.hom_inv_id_app_assoc, ← reassoc_of% hn]
  erw [hu]
  exact (pullAdj j' Λ).counit_naturality _

end ChTr

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_SLiftCh =====
section

/-!
# S4-Degeneration, C1G 14/15: **the Frobenius lift on the chart at `s`** (v3; missing library item `sLift_chart`)

Let `j : Spec A ⟶ P¹` be open, `s ∈ P¹`, and `s̃ = sLift A K sU τK hs : Ω_{η,A} ≃ Ω_{η,A}` the chosen extension of
the Frobenius `sU` of `K_U` (the lift used by `Θ` on `U = Spec A`). The chart at `s` has generic geometric point
`Ω_{η,A¹}`, identified with `Ω_{η,A}` by `sepP1 j s` (GenFld; the field isomorphism behind `thetaP1` and `genIso`).
* `c1g_sepP1_iotaG`: `sepP1 (ι_{k[X]} a) = ι_s a` in `Ω_{η,A}` (`ι_s = iotaP1 j s`, the base map of the chart);
* **`c1gSChart`** `= sepP1⁻¹ ∘ s̃ ∘ sepP1`: the transport of `s̃` to the chart (the **same** lift, R13);
* **`c1g_sChart_iotaG`**: `c1gSChart ∘ ι = ι ∘ τ'` for any `τ' : k[X] ≃ k[X]` with
  `tauG(ι_s a) = ι_s (τ' a)` (hypothesis `hιτ`; for `A¹ ⊂ P¹`, `s = ∞`, `τ' = σ` on the chart at `∞`, `hιτ` is
  the compatibility of `ι_∞` with the two Frobenii and is NOT proved here, see the OPEN section). Hence
  `c1gSChart` is an admissible `S` for `c1g_fib_twS` / `c1g_sp_pull_twS` (C1G 11-12/15) on the chart;
* **`c1g_thetaP1_sChart`**: `s̃ ∘ θ_s(γ) ∘ s̃⁻¹ = θ_s(c1gSChart ∘ γ ∘ c1gSChart⁻¹)` pointwise: conjugation by the
  chart lift matches conjugation by `s̃` through `thetaP1` (= the Galois part of `genIso`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtArithB1

section SLiftCh

variable {k : Type} [Field k] [IsAlgClosed k] (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)
  (sU : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, sU (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))

/-- `sepP1 (ι a) = ι_s a`: the generic geometric point of the chart at `s` lies over the base map `iotaP1`. -/
theorem c1g_sepP1_iotaG (a : Polynomial k) :
    sepP1 j s (iotaG (Polynomial k) a) =
      algebraMap (genField A) (SeparableClosure (genField A)) (iotaP1 j s a) := by
  -- from Def_RP_EtCompact_GenFld.lean (`iotaP1_spec`, `phiP1 = sepE⁻¹.trans sepP1`),
  -- Def_RP_EtArith_B1_SpTwA.lean (`sepE_symm_alg`)
  rw [iotaP1_spec, ← sepE_symm_alg (Polynomial k) a]
  -- CHECK: `phiP1 j s y` is `sepP1 j s ((sepE _).symm y)` by `rfl` (`RingEquiv.trans_apply`); fallback:
  --   `rw [phiP1, RingEquiv.trans_apply]`
  rfl
-- real mathematics assumed here: none

-- real mathematics assumed here: none (`hιτ` is an explicit hypothesis of this lemma)

-- real mathematics assumed here: none

end SLiftCh

end RamanujanPetersson.Degeneration

end


end


