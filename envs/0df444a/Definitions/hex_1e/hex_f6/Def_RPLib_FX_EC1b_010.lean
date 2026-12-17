-- Prove2me | Definitions.hex_1e.hex_f6.Def_RPLib_FX_EC1b_010
-- name    : RPLib_FX_EC1b_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:20:52.161773+00:00
-- url     : https://prove2.me/theorems/1ef6f2d9-d510-5a5f-be94-f71bde1714c9
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 010
-- statement:
--   File 010 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_H0Ev`: S4-EtArith-P, part Pa6c (row A8), file 1 of 3: `H^0` evaluated at geometric points
--   * `S4.Def_RP_EtArith_P_H0EvB`: S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`
--   * `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
--   * `S4.Def_RP_EtArith_C2_FrPull`: S4-EtArith-C2 I1a: Frobenius at a puncture, seen on the generic stalk of the open part
--   * `S4.Def_RP_EtPBC_C4_ResProj`: S4-EtPBC-C4, part 18: the `res`-form projection cell vs base change (F2 of the bcMor compatibility)
--   * `S4.Def_RP_EtArith_C1_ChainG`: S4-EtArith-C1, R2 (ChainG): generic `Ext`-class chains and the wrapper `clsH`
--   * `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
--   * `S4.Def_RP_EtArith_C1_PsiK`: S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'
--   * `S4.Def_RP_EtArith_C1b_SpTr`: S4-EtArith-C1b, (O1) spEta step: **twisted specialization in `stalkTr` form**
--   * `S4.Def_RP_EtArith_C1b_Grp`: S4-Degeneration, C1G 1/15: **generic group lemmas** for the general boundary hypothesis (task 036)
--   * `S4.Def_RP_EtArith_C1b_Unit`: S4-EtArith-C1b: the unit of `res_j ⊣ push_j` against `e^*` (base change cell)
--   * `S4.Def_RP_EtArith_C1_RelEPhi`: S4-EtArith-C1, R1c (RelEPhi): `Φ [E] = relE E` for ANY extension `0 → X₁ → E → Λ_{P¹} → 0`
--   * `S4.Def_RP_EtArith_C1_ArA1`: S4-EtArith-C1, R5c (ArA1): B1's arithmetic representation on `π₁(R_fin, 𝔽_q(T))`
--   * `S4.Def_RP_EtArith_C1_PsiW`: S4-EtArith-C1, R3c-3 (PsiW): `ψ` is the Weil Frobenius `Φ_η` on the generic stalk
--   * `S4.Def_RP_EtArith_C1b_Fin`: S4-EtArith-C1b, (O1): S3 + S4b + Galois equivariance, for a generic chart
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_f1.hex_dd.Def_RPLib_FX_EtCupA_006
import Definitions.hex_16.hex_e6.Def_RPLib_FX_Lisse2D_087

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 010

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_P_H0Ev`: S4-EtArith-P, part Pa6c (row A8), file 1 of 3: `H^0` evaluated at geometric points
* `S4.Def_RP_EtArith_P_H0EvB`: S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`
* `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
* `S4.Def_RP_EtArith_C2_FrPull`: S4-EtArith-C2 I1a: Frobenius at a puncture, seen on the generic stalk of the open part
* `S4.Def_RP_EtPBC_C4_ResProj`: S4-EtPBC-C4, part 18: the `res`-form projection cell vs base change (F2 of the bcMor compatibility)
* `S4.Def_RP_EtArith_C1_ChainG`: S4-EtArith-C1, R2 (ChainG): generic `Ext`-class chains and the wrapper `clsH`
* `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
* `S4.Def_RP_EtArith_C1_PsiK`: S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'
* `S4.Def_RP_EtArith_C1b_SpTr`: S4-EtArith-C1b, (O1) spEta step: **twisted specialization in `stalkTr` form**
* `S4.Def_RP_EtArith_C1b_Grp`: S4-Degeneration, C1G 1/15: **generic group lemmas** for the general boundary hypothesis (task 036)
* `S4.Def_RP_EtArith_C1b_Unit`: S4-EtArith-C1b: the unit of `res_j ⊣ push_j` against `e^*` (base change cell)
* `S4.Def_RP_EtArith_C1_RelEPhi`: S4-EtArith-C1, R1c (RelEPhi): `Φ [E] = relE E` for ANY extension `0 → X₁ → E → Λ_{P¹} → 0`
* `S4.Def_RP_EtArith_C1_ArA1`: S4-EtArith-C1, R5c (ArA1): B1's arithmetic representation on `π₁(R_fin, 𝔽_q(T))`
* `S4.Def_RP_EtArith_C1_PsiW`: S4-EtArith-C1, R3c-3 (PsiW): `ψ` is the Weil Frobenius `Φ_η` on the generic stalk
* `S4.Def_RP_EtArith_C1b_Fin`: S4-EtArith-C1b, (O1): S3 + S4b + Galois equivariance, for a generic chart
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_P_H0Ev =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8), file 1 of 3: `H^0` evaluated at geometric points

* `ptSep_of_section`: a section `s` of a `K`-scheme `g : Y ⟶ Spec K` is a separable `K`-point (`PtSep s`);
* `oneG t`: `1` in the stalk of `Λ_Y` at a geometric point `t` (`oneG_germ`, `oneG_germ'`: the germ of the constant
  section);
* **`evG G t : H^0(Y, G) →+ G_t`**, `α ↦ α_t(1)` (`h0Eval_eq_evG`: `h0Eval` is `evG` at `geomPtAt`); `evG_mk₀`.
Continued in `Def_RP_EtArith_P_H0EvB` (transport) and `Def_RP_EtArith_P_H0EvC` (`arithE`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Sec

end Sec

section Ev

variable (Λ : Type u) [CommRing Λ]

/-- **`1` in the stalk of `Λ_Y`** at a geometric point. -/
def oneG {Y : Scheme.{u}} (t : GeomPt Y) : (t.stalkF Λ).obj (unitSh Λ Y) :=
  (constStalkIso Λ t (ModuleCat.of Λ Λ)).inv.hom (1 : Λ)

theorem oneG_germ {Y : Scheme.{u}} (t : GeomPt Y) (V : Y.Etale) (a : t.point.fiber.obj V) :
    (t.point.toPresheafFiber V a (unitSh Λ Y).obj).hom ((constUnit (ModuleCat.of Λ Λ) V).hom 1) =
      oneG Λ t := by
  have h := congrArg (fun φ => φ.hom (1 : Λ)) (constUnit_germ t (ModuleCat.of Λ Λ) V a)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

theorem oneG_germ' {Y : Scheme.{u}} (t : GeomPt Y) (a : t.point.fiber.obj (etId Y)) :
    (t.point.toPresheafFiber (etId Y) a (unitSh Λ Y).obj).hom (oneSec Λ Y) = oneG Λ t :=
  oneG_germ Λ t (etId Y) a

end Ev

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0EvB =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`

* `evG_comp_mk₀`: `evG` after composing with `mk₀ φ` is the stalk map of `φ`;
* `ptHom_oneG`, `evG_ptHom`: a morphism of points carries `1` to `1` and `evG` to `evG`; **`evG_kPt`**: through
  `kPtStalkIso`, `h0Eval` at `ptCtr s` is `evG` at the `K`-point `s`;
* `pullUnit_oneG`: `pullUnit` and `SqMor.stalkTr` agree on `1`;
* **`evG_pull`**: the pull-back of a degree-`0` class, evaluated at `s₂`, is the stalk transport of its value at `s₁`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Ev

variable (Λ : Type u) [CommRing Λ]

/-- **`pullUnit` and the stalk transport agree on `1`.** -/
theorem pullUnit_oneG {P₁ S₁ P₂ S₂ : Scheme.{u}} {g₁ : P₁ ⟶ S₁} {g₂ : P₂ ⟶ S₂} {s₁ : GeomPt S₁}
    {s₂ : GeomPt S₂} (m : SqMor g₁ g₂ s₁ s₂) :
    ((s₂.stalkF Λ).map (pullUnit Λ m.eS).hom).hom (oneG Λ s₂) =
      (m.stalkTr (unitSh Λ S₁)).hom (oneG Λ s₁) := by
  have n1 := congrArg (fun φ => φ.hom (oneSec Λ S₂))
    (GrothendieckTopology.Point.toPresheafFiber_naturality (Φ := s₂.point) (pullUnit Λ m.eS).hom.hom
      (etId S₂) s₂.top)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at n1
  rw [pullUnit_one (Λ := Λ) m.eS] at n1
  have n2 := congrArg (fun φ => φ.hom (pbSec m.eS (oneSec Λ S₁)))
    (GrothendieckTopology.Point.toPresheafFiber_w (Φ := s₂.point) (etIdPull m.eS).hom s₂.top
      ((pull m.eS Λ).obj (unitSh Λ S₁)).obj)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at n2
  have hP := pullStalkIso_germ (f := m.eS) (s := s₂) (Λ := Λ) (unitSh Λ S₁) (etId S₁)
    (s₂.point.fiber.map (etIdPull m.eS).hom s₂.top) (oneSec Λ S₁)
  have e1 : (fiberMapIso m.eS s₂).inv.app (etId S₁) (s₂.point.fiber.map (etIdPull m.eS).hom s₂.top) =
      (s₂.map m.eS).top := GeomPt.eq_top _ _
  rw [e1] at hP
  have hI := (iso_inv_hom_apply Λ (pullStalkIso m.eS Λ s₂) (unitSh Λ S₁) _).symm.trans
    (congrArg (fun y => ((pullStalkIso m.eS Λ s₂).inv.app (unitSh Λ S₁)).hom y) hP)
  have hM := stalkMor_germ (s := s₁) (t := s₂.map m.eS) (σ := m.σ) (hσ := m.wσ.symm) (Λ := Λ)
    (unitSh Λ S₁) (etId S₁) s₁.top (oneSec Λ S₁)
  have e2 : (ptMor s₁ (s₂.map m.eS) m.σ m.wσ.symm).hom.app (etId S₁) s₁.top = (s₂.map m.eS).top :=
    GeomPt.eq_top _ _
  rw [e2] at hM
  rw [← oneG_germ' Λ s₂ s₂.top, ← oneG_germ' Λ s₁ s₁.top]
  refine n1.trans (n2.trans (hI.trans ?_))
  rw [← hM]
  rfl

end Ev

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0Sq =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)

* germ formulas: `pullStalkIso_inv_germ`, `trPt` (the fibre element a stalk transport attaches) and `stalkTr_germ`,
  `stalkF_map_germ`, `germ_map`, `sqN_pbSec1` (`sqN` on a double pull-back section);
* fibre elements: `liftOf_fMI_hom_fst`, `liftOf_ptMor`, `liftOf_trPt`, `fib2_ext` (over a double pull-back an element
  is determined by its `W`-component), `sqA_left`, `fibL`, `fibR`;
* **`stalkTr_sqQ`** (A1): for a square `h' ≫ ιY = ιX ≫ h` and geometric points `t₂ ⟶ t₁` (`σ`, `wX`), the stalk
  transport along `ιY` followed by `pullStalkIso h'` and the stalk of `sqQ` equals `pullStalkIso h` followed by the
  stalk transport along `ιX`.
Rule used throughout: terms like `ptMor s (s₂.map e) m.σ _` are ill-typed at `instances` transparency (`(s.map e).Ω`
is `s.Ω` only after unfolding `GeomPt.map`), so `rw`/`simp`/`erw` fail or time out on such goals; the proofs are
term-mode chains of instantiated lemmas.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Sq

variable {Λ : Type u} [CommRing Λ]

/-- Fibre elements over a double pull-back are determined by their `W`-component. -/
theorem fib2_ext {Xs X Y : Scheme.{u}} (ιX : Xs ⟶ X) (h : X ⟶ Y) (t : GeomPt Xs) (W : Y.Etale)
    {e₁ e₂ : t.point.fiber.obj ((etPull ιX).obj ((etPull h).obj W))}
    (H : (t.liftOf e₁).left ≫ pullback.fst ((etPull h).obj W).hom ιX ≫ pullback.fst W.hom h =
      (t.liftOf e₂).left ≫ pullback.fst ((etPull h).obj W).hom ιX ≫ pullback.fst W.hom h) : e₁ = e₂ := by
  have key : ∀ a b : Spec (CommRingCat.of t.Ω) ⟶ pullback (pullback.snd W.hom h) ιX,
      a ≫ pullback.fst _ _ ≫ pullback.fst _ _ = b ≫ pullback.fst _ _ ≫ pullback.fst _ _ →
      a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ → a = b := by
    intro a b h1 h2
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa only [Category.assoc] using h1
      · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h2]
    · exact h2
  exact fiber_ext t (key _ _ H ((Over.w (t.liftOf e₁)).trans (Over.w (t.liftOf e₂)).symm))

end Sq

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_C2_FrPull =====
section

/-!
# S4-EtArith-C2 I1a: Frobenius at a puncture, seen on the generic stalk of the open part

For an étale equivariant `g : Spec B ⟶ Spec A` with `g η_B = η_A` (e.g. `U = Spec k[T]_g ⊆ A¹`), a Weil sheaf
`(G, φ_G)` on `Spec A` (not necessarily lisse, e.g. `j_* (G|U)` or any `H` on `A¹`) and its pullback
`(g^*G, phiB)` (EtArith-B1 PullB0), with `P = pullGenIso : (g^*G)_η̄_B ≅ G_η̄_A`:
* `wordL_conj`: words of intertwined endomorphisms are intertwined;
* **`pull_phiG`**: `P ∘ (Φ_B ∘ ρ_B(σ)) = (Φ_A ∘ ρ_A(h · galTrX σ)) ∘ P` (B1 `phi_pull_g`, `pullGenIso_galRep`);
* **`spPull_arithPt`**: at a `k`-point `x` of `Spec A` over `F_(q^r)` (`x` need not lie in the image of `g`: a
  puncture), `P⁻¹ ∘ sp_x ∘ Frob_x = w_B ∘ P⁻¹ ∘ sp_x` with `w_B = wordL (Φ_B ∘ ρ_B(σ_j)) r` a word in the Weil
  action of `g^*G` on its own generic stalk, and EtArith-B1's prime conditions `StepCond` for `h · galTrX σ_j`
  (`galTrX` onto, e.g. open immersions: B1 `galTrX_surjective`); **`spPull_eigen`**: eigenvectors go to
  eigenvectors;
* **`spPull_fixed`**: `P⁻¹ ∘ sp_t` lands in the vectors fixed by every `σ` with `galTrX σ ∈ II A t` (inertia).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtArithP RamanujanPetersson.EtCompact.GalTrE RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GenTr

theorem iso_inv_hom_apply {Λ : Type} [CommRing Λ] {M N : ModuleCat.{0} Λ} (e : M ≅ N) (v : M) :
    e.inv.hom (e.hom.hom v) = v :=
  congrArg (fun f => ModuleCat.Hom.hom f v) e.hom_inv_id

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_EtPBC_C4_ResProj =====
section

/-!
# S4-EtPBC-C4, part 18: the `res`-form projection cell vs base change (F2 of the bcMor compatibility)

`nuMap j N B : res_j B ⊗ j^*N ⟶ res_j (B ⊗ N)` (natural in `B`, `nuMap_natural`), the formula
`pushResBC_hom_eq` for `pushResBC` through `bcCell`, and `resProj`: for `j` etale and any `ι`, the projection
cells of `ι` and of `fst j ι` are compatible with `pushResBC j ι` (the `lsh`-free core of `lamBC`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCompact.PushBC

universe u

variable {Λ : Type u} [CommRing Λ]

section Nu

end Nu

section Sq

variable {X Z Z' : Scheme.{u}} (j : X ⟶ Z) [Etale j] (ι : Z' ⟶ Z)

theorem pushResBC_hom_eq (C : EtSh Λ Z') :
    (pushResBC j ι Λ).hom.app C = (pullIsoRes j Λ).inv.app ((push ι Λ).obj C) ≫
      (bcCell Λ (pullback.snd j ι) j ι (pullback.fst j ι) pullback.condition).app C ≫
        (push (pullback.fst j ι) Λ).map ((pullIsoRes (pullback.snd j ι) Λ).hom.app C) := by
  rw [bcCell_res, Iso.inv_hom_id_app_assoc]

end Sq

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtArith_C1_ChainG =====
section

/-!
# S4-EtArith-C1, R2 (ChainG): generic `Ext`-class chains and the wrapper `clsH`

Generic lemmas (abstract abelian categories, every `HasExt` instance an implicit binder, so a concrete
instantiation carries exactly the instance terms of its concrete statement; kb `kernel_tax_raw_hasext`):
* `pull3_extClass`: `extPullEquiv`, then two `extIsoRight`s, on `[S]` is `[L S]` with modified ends;
* `cls2_gen`: an equivalence acting as `∘ a`, then `extIsoRight`, on `[S]` is `[S ∘ β]`;
* `cls3_gen`: `extIsoRight e`, then `ofBijective P`, on `[S]` is `P [S ∘ e]`;
* `comp_id_eq_iso`.
`clsH hS : H¹(X, X₁)` is the class of a short exact `0 → X₁ → X₂ → Λ_X → 0`; statements written with `clsH`
carry no `HasExt` instance term (the instance change is checked once, here).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C2

universe w u

section Gen

variable {C C' : Type*} [Category C] [Category C'] [Abelian C] [Abelian C']

/-- Generic: the class of `0 → M → X₂ → A → 0` under `extPullEquiv` followed by two `extIsoRight`s. -/
theorem pull3_extClass (L : C ⥤ C') [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    {hC : HasExt.{w} C} {hC' : HasExt.{w} C'} {hC₂ : HasExt.{w} C}
    {hC₂' : HasExt.{w} C'} {hC₃ : HasExt.{w} C} {hI₁ hI₂ hE' : HasExt.{w} C'} {hE : HasExt.{w} C}
    {A M X₂ : C} {A' M₁ M₂ : C'} (ι : A' ≅ L.obj A)
    {hL : Function.Bijective (fun x : @Ext.{w} C _ _ hC₃ A M 1 =>
      @Ext.mapExactFunctor C _ _ C' _ _ L _ _ _ hC₂ hC₂' A M 1 x)}
    (e₁ : L.obj M ≅ M₁) (e₂ : M₁ ≅ M₂) {f : M ⟶ X₂} {g : X₂ ⟶ A} {zero : f ≫ g = 0}
    (hS : (ShortComplex.mk f g zero).ShortExact) :
    ((extPullEquiv (hC := hC) (hC' := hC') (hC₂ := hC₂) (hC₂' := hC₂') (hC₃ := hC₃) L ι.hom 1 hL).trans
        (@extIsoRight C' _ _ hI₁ A' _ _ e₁ 1)).trans (@extIsoRight C' _ _ hI₂ A' _ _ e₂ 1)
      (@ShortComplex.ShortExact.extClass C _ _ hE _ hS) =
    @ShortComplex.ShortExact.extClass C' _ _ hE' _
      (ParNec.shortExact_endMod (hS.map_of_exact L) (e₁ ≪≫ e₂) ι.symm) := by
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, extPullEquiv_apply, extIsoRight_apply, extIsoRight_apply,
    Ext.mapExactFunctor_extClass, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  exact ParNec.extClass_endMod (hS.map_of_exact L) (e₁ ≪≫ e₂) ι.symm

/-- Generic: `extIsoRight e₂` then `ofBijective P` on a class, with `P [S ∘ e₂] = r` as a hypothesis. -/
theorem cls3_gen {T : Type*} [AddCommGroup T] {hI₂ hP hE hE' : HasExt.{w} C} {A M₁ M₂ X₂ : C}
    (e₂ : M₁ ≅ M₂) (P : @Ext.{w} C _ _ hP A M₂ 1 →+ T) (hPb : Function.Bijective P)
    {f : M₁ ⟶ X₂} {g : X₂ ⟶ A} {zero : f ≫ g = 0} (hS : (ShortComplex.mk f g zero).ShortExact) {r : T}
    (hr : P (@ShortComplex.ShortExact.extClass C _ _ hE' _ (ParNec.shortExact_endMod hS e₂ (Iso.refl A))) = r) :
    ((@extIsoRight C _ _ hI₂ A _ _ e₂ 1).trans (AddEquiv.ofBijective P hPb))
      (@ShortComplex.ShortExact.extClass C _ _ hE _ hS) = r := by
  rw [AddEquiv.trans_apply, AddEquiv.ofBijective_apply, extIsoRight_apply, ← hr,
    ← ParNec.extClass_endMod hS e₂ (Iso.refl A), Iso.refl_inv, Ext.mk₀_id_comp]

end Gen

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_AsmS =====
section

/-!
# S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`

* `asm_gen`: the pure-algebra assembly step (`E₁ x₁ = [T p₀]`, `E₁ x₀ = [p₀]`, `E₂ [T p] = F (E₂ [p])`);
* `BdSigE`: the boundary hypothesis of `relE_sig` as a predicate;
* `hSA1`, `hηA1`, `bInf`: the boundary `{∞}` of `A¹ ⊆ P¹`;
* `f1A1`, `g1A1`, `zero1A1`, **`hS1A1`**: the `σ`-transported sequence `S₁` of `S₀` on `A¹` (typed as in `relE_sig`),
  `arithHc_clsA1`: `arithHc [S₀] = [S₁]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA Polynomial

section Gen

end Gen

section GenB

end GenB

section A1

variable (k : Type) [Field k] [IsAlgClosed k] (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (Λ : Type) [CommRing Λ] [Finite Λ]

omit [IsAlgClosed k] in
theorem hηA1 : P1.genPt k ∈ Set.range (chartA1 k) := RamanujanPetersson.EtCompact.P1.genPt_mem_range (K := k)

end A1

end RamanujanPetersson.EtArithC1

end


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

/-- Generic: a unit, a naturality square and a triangle identity. -/
theorem tri_gen {C : Type*} [Category C] {X X' Y Y' : C} (u : X ⟶ X') (a : X' ⟶ Y') (x : X ⟶ Y) (u' : Y ⟶ Y')
    (b : Y' ⟶ Y) (c : Y ⟶ X) (hn : u ≫ a = x ≫ u') (ht : u' ≫ b = 𝟙 Y) (hc : x ≫ c = 𝟙 X) :
    u ≫ a ≫ b ≫ c = 𝟙 X := by
  rw [reassoc_of% hn, reassoc_of% ht, hc]

/-- Generic KEY' chase (one category). -/
theorem keyP_gen {C : Type*} [Category C] {G SG J1 SJ1 JE1 JL SJL JEL JLS : C}
    (sai : SG ⟶ SJ1) (sq1 : SJ1 ⟶ JE1) (tw : JE1 ⟶ J1) (ah : J1 ⟶ G) (φ : SG ⟶ G)
    (jb : J1 ⟶ JL) (ηi : JL ⟶ G) (sη : SG ⟶ SJL) (sjbi : SJL ⟶ SJ1) (sqL : SJL ⟶ JEL) (jebi : JEL ⟶ JE1)
    (jeb : JE1 ⟶ JEL) (jt : JEL ⟶ JLS) (jlφ : JLS ⟶ JL) (ηS : SG ⟶ JLS) (ηSi : JLS ⟶ SG)
    (h1 : ah = jb ≫ ηi) (h2 : sai = sη ≫ sjbi) (h3 : sjbi ≫ sq1 = sqL ≫ jebi) (h4 : tw ≫ jb = jeb ≫ jt ≫ jlφ)
    (h5 : jebi ≫ jeb = 𝟙 JEL) (h6 : sη ≫ sqL ≫ jt = ηS) (h7 : jlφ ≫ ηi = ηSi ≫ φ) (h8 : ηS ≫ ηSi = 𝟙 SG) :
    sai ≫ sq1 ≫ tw ≫ ah = φ := by
  rw [h1, h2, Category.assoc, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5, reassoc_of% h6, h7,
    reassoc_of% h8]

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] (τ : k ≃+* k) {A : Type} [CommRing A] [IsDomain A] (τA : A ≃+* A) {Λ : Type} [CommRing Λ] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

theorem lsh_cptOf_map {F G : EtSh Λ (Spec (CommRingCat.of A))} (y : F ⟶ G) :
    (lsh (CurveHn.P1.cptOf j).j Λ).map y = (lsh j Λ).map y := rfl

/-- `ν_G⁻¹ = j^*(lshIso) ≫ j^*(cnt) ≫ ε_G` (`ν` the unit of `j_! ⊣ res j`). -/
theorem resLshIso_cnt (G : EtSh Λ (Spec (CommRingCat.of A))) :
    (res j Λ).map (BdSeq.lshIso j G).hom ≫ (res j Λ).map (BdSeq.cnt j G) ≫ (resAdj j Λ).counit.app G =
      ((asIso (lshAdj j Λ).unit).app G).inv := by
  refine (Iso.inv_ext ?_).symm
  simp only [BdSeq.lshIso, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, asIso_hom]
  exact tri_gen _ _ _ _ _ _ ((lshAdj j Λ).unit_naturality _) ((lshAdj j Λ).right_triangle_components _)
    ((asIso (resAdj j Λ).counit).inv_hom_id_app G)

section Key

end Key

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1b_SpTr =====
section

/-!
# S4-EtArith-C1b, (O1) spEta step: **twisted specialization in `stalkTr` form**

For a closed point `t` of `Spec A`, any lift `ℓ` of `σ = specAut τA` at `t̄` (`wX`), and any `S` with
`S ∘ ι = ι ∘ τA`: one `g ∈ Gal(η)` with `sp_t (tr_ℓ x) = c1gEinv S (g · sp_t x)` for every sheaf `G` and
`x ∈ G_{t̄}` (`c1g_sp_tr`, from `c1g_sp_pull_twS` with `θ := Spec.preimage ℓ`, `c1g_theta_of_lift`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP

section SpTr

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [IsIntegrallyClosed A] (τA : A ≃+* A) (S : SeparableClosure (genField A) ≃+* SeparableClosure (genField A)) (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A)))) (Λ : Type) [CommRing Λ]

omit [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [IsIntegrallyClosed A] in
theorem c1g_stalkMor_congr (σ : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of A))
    (ℓ' ℓ : Spec (CommRingCat.of (geomPtAt t).Ω) ⟶ Spec (CommRingCat.of (geomPtAt t).Ω)) (h : ℓ' = ℓ)
    (w1 : ℓ' ≫ (geomPtAt t).pt = ((geomPtAt t).map σ).pt) (w2 : ℓ ≫ (geomPtAt t).pt = ((geomPtAt t).map σ).pt) :
    EtPBC.C1.stalkMor (geomPtAt t) ((geomPtAt t).map σ) ℓ' w1 Λ =
      EtPBC.C1.stalkMor (geomPtAt t) ((geomPtAt t).map σ) ℓ w2 Λ := by
  subst h
  rfl

end SpTr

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

/-- **The `FrobSpec` equation at one boundary point is a stabiliser condition** (generic). -/
theorem c1g_frob_iff (ψ γ γ' e : G) (P P' Q : X) (hP : Q = γ⁻¹ • P) (hP' : Q = γ'⁻¹ • P') :
    ψ⁻¹ • P = (ψ⁻¹ * γ * ψ * e * γ'⁻¹) • P' ↔ (ψ * e) • Q = Q := by
  have e1 : P = γ • Q := by rw [hP, smul_inv_smul]
  have e2 : P' = γ' • Q := by rw [hP', smul_inv_smul]
  rw [e1, e2, smul_smul, smul_smul, inv_mul_cancel_right,
    show ψ⁻¹ * γ * ψ * e = (ψ⁻¹ * γ) * (ψ * e) by group, mul_smul (ψ⁻¹ * γ) (ψ * e) Q]
  -- CHECK: `smul_left_cancel_iff (g : G) : g • x = g • y ↔ x = y` (Mathlib, group actions);
  --   fallback `(MulAction.injective (ψ⁻¹ * γ)).eq_iff`
  rw [smul_left_cancel_iff]
  exact eq_comm
-- real mathematics assumed here: none

-- real mathematics assumed here: none

end Act

-- real mathematics assumed here: none

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_Unit =====
section

/-!
# S4-EtArith-C1b: the unit of `res_j ⊣ push_j` against `e^*` (base change cell)

`j : Spec A ⟶ Y` open immersion, `e : Y ≅ Y`, `hU : j ≫ e = σ ≫ j` (`σ = specAut τA`). Then
  `e^*(unit_X) ≫ bcCell(res_j X) ≫ j_*(resPullSig⁻¹ X) = unit_{e^*X}`   (`c1g_unit_bc`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.C1

/-- `unit^{res} = unit^{pull} ≫ g_*(pullIsoRes)`. -/
theorem c1g_resUnit {Λ : Type} [CommRing Λ] {U X : Scheme.{0}} (g : U ⟶ X) [Etale g] (F : EtSh Λ X) :
    (resAdj g Λ).unit.app F = (pullAdj g Λ).unit.app F ≫ (push g Λ).map ((pullIsoRes g Λ).hom.app F) :=
  (Adjunction.unit_leftAdjointUniq_hom_app (pullAdj g Λ) (resAdj g Λ) F).symm

section Unit

-- real mathematics assumed here: none

end Unit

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

omit [IsDomain A] in
theorem isZero_bdX₁ (b : Bd j) : IsZero (stalk Λ (bdSC j G).X₁ b.1) :=
  lsh_stalk_isZero j Λ (geomPtAt b.1) (by rw [center_geomPtAt]; exact b.2) _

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPi1Geo RamanujanPetersson.Lefschetz Polynomial Places

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK] (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK) (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a)) (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of k[X]))) (hG : IsLisse Λ G)

theorem phiG_eq (g : Pi1 k[X] FK) :
    phiG p Fq k FK g = pi1Congr (hU Fq) (cmpA1 p Fq k FK g : Pi1 Fq[X] (RatFunc Fq)) := rfl

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtArith_C1_PsiW =====
section

/-!
# S4-EtArith-C1, R3c-3 (PsiW): `ψ` is the Weil Frobenius `Φ_η` on the generic stalk

* `keyR` (KEY, `res` form): `σ^*(a⁻¹) ≫ resPullSig⁻¹ ≫ res(trW) ≫ a = φ` (from `keyP`, `resPullSig_inv_app`);
* `psiM_eq`: `psiM = (phiIso W.G W.φ).hom` (`eG_natural`), `psiW_eq` (linear maps).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC

section Gen

/-- Generic: KEY from KEY' (`res` vs `pull` along `pullIsoRes`). -/
theorem keyR_gen {C : Type*} [Category C] {G SG SY SJ JE RE J Y : C} (sai : SG ⟶ SY) (spi : SY ⟶ SJ)
    (sq : SJ ⟶ JE) (pe : JE ⟶ RE) (rt : RE ⟶ Y) (ah : Y ⟶ G) (jt : JE ⟶ J) (pX : J ⟶ Y) (saP : SG ⟶ SJ)
    (φ : SG ⟶ G) (hP : saP = sai ≫ spi) (hn : jt ≫ pX = pe ≫ rt) (hK : saP ≫ sq ≫ jt ≫ pX ≫ ah = φ) :
    sai ≫ (spi ≫ sq ≫ pe) ≫ rt ≫ ah = φ := by
  rw [← hK, hP]
  simp only [Category.assoc]
  rw [reassoc_of% hn]

/-- Generic: the stalk chase `ψ = Φ`. -/
theorem psi_gen {C M : Type*} [Category C] [Category M] (S : C ⥤ M) {G Y SG SY RE : C} (ai : G ⟶ Y)
    (ah : Y ⟶ G) (sai : SG ⟶ SY) (r : SY ⟶ RE) (t : RE ⟶ Y) (φ : SG ⟶ G) (eGi : S.obj G ⟶ S.obj SG)
    (eXi : S.obj Y ⟶ S.obj SY) (he : S.map ai ≫ eXi = eGi ≫ S.map sai) (hk : sai ≫ r ≫ t ≫ ah = φ) :
    S.map ai ≫ (eXi ≫ S.map r) ≫ S.map t ≫ S.map ah = eGi ≫ S.map φ := by
  rw [← hk]
  simp only [S.map_comp, Category.assoc]
  rw [reassoc_of% he]

end Gen

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1b_Fin =====
section

/-!
# S4-EtArith-C1b, (O1): S3 + S4b + Galois equivariance, for a generic chart

`c1g_finG`: for a chart `c : Spec A0 ⟶ P`, a closed point `y`, `c y = s`, `S` satisfying the S4b identity (`h4`,
the conclusion of `c1g_s4b` at `j' = pullback.fst c j`, `i = pullback.snd c j`) and a twisted stabiliser `g`
(`hg`, the conclusion of `c1g_sp_tr_of`), there is a lift `σ` of `eP` at `s̄` with
`eG (c1gSpC_{σA^* G} (bc (tr_σ x))) = genGal g · c1gSpC_G x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

section Fin

variable (k : Type) [Field k] [IsAlgClosed k] (Λ : Type) [CommRing Λ]
  (A0 : Type) [CommRing A0] [IsDomain A0] [Algebra k A0] [Algebra.FiniteType k A0]
  {A : Type} [CommRing A] [IsDomain A] {P : Scheme.{0}}
  (c : Spec (CommRingCat.of A0) ⟶ P) [IsOpenImmersion c]
  (j : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion j] [Nonempty (pullback c j : Scheme.{0})]
  (y : Spec (CommRingCat.of A0)) (hy : IsClosed ({y} : Set (Spec (CommRingCat.of A0))))

/-- Pointwise Galois equivariance of a stalk map. -/
theorem c1g_galRep_map {X : Scheme.{0}} {F F' : EtSh Λ X} (φ : F ⟶ F') (x : X) (σ : Gal x) (v : stalk Λ F x) :
    (((geomPtAt x).stalkF Λ).map φ).hom (galRep Λ F x σ v) =
      galRep Λ F' x σ ((((geomPtAt x).stalkF Λ).map φ).hom v) :=
  LinearMap.congr_fun (galRep_natural Λ φ x σ) v

end Fin

end RamanujanPetersson.Degeneration

end


end


