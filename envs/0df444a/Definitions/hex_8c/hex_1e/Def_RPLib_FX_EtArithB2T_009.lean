-- Prove2me | Definitions.hex_8c.hex_1e.Def_RPLib_FX_EtArithB2T_009
-- name    : RPLib_FX_EtArithB2T_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:46:17.338504+00:00
-- url     : https://prove2.me/theorems/8c1edc28-0f9a-559c-b528-014d190ddce4
-- title:
--   Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 009
-- statement:
--   File 009 of the library for Weil structures and Frobenius traces of the Artin-Schreier sheaves L_psi(f): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2T_Orb`: S4-EtArith-B2T, part 2 (row A1T, T3 core): the Frobenius of `fixW` at a closed point
--   * `S4.Def_RP_EtArith_B2T_Tr`: S4-EtArith-B2T, part 3 (row A1T, T1 + T3): `L_ψ(f)` as a Weil sheaf and its Frobenius traces
--   * `S4.Def_RP_EtArith_B2T_DualL`: S4-EtArith-B2T, part 13 (row A1T, T2): `dualIso` as a Weil map
--
--   **Formalization note.** One file of a library formalizing Weil structures on the Artin-Schreier sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): for a scheme $Y$ with an automorphism $\sigma$, a ring map $\iota\colon \mathbb F_q \to \Gamma(Y)$ and $f \in \Gamma(Y)$ fixed by $\sigma$, the Weil sheaf `LpsiW` ($\mathcal L_\psi(f) = \mathrm{cls}(f)^*\mathcal L_\psi$ with the Frobenius structure $\sigma^*\mathcal L_\psi(f) \cong \mathcal L_\psi(f)$ coming from $\mathrm{cls}(f) \circ \sigma = \mathrm{cls}(f)$, `fixW`), the Weil compatibility of the isomorphisms `pullLpsiIso`, `sumIso`, `zeroIso`, `dualIso` (`pullLpsiIsoW`, `sumIsoW`, `zeroIsoW`, `dualLW_ev`), and the Frobenius at a point over $\mathbb F_{q^r}$, which acts on the stalk by $\psi(a)$ with $a = \sum_{i<r} \tau^i(f(s))$ (`frobPt_LpsiW`, `trace_frobPtL_LpsiW`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf, closed point and Artin-Schreier sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtLpsi_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Applications de la formule des traces aux sommes trigonométriques, in Cohomologie étale (SGA 4 1/2), Lecture Notes in Math. 569, §1.4-1.8 (the sheaves L_psi(f) and their Frobenius traces); Rapport, §1-2 (Weil sheaves); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116, Chapter 4

import Mathlib
import Definitions.hex_68.hex_d9.Def_RPLib_FX_EtArithB2T_007
import Definitions.hex_4d.hex_bf.Def_RPLib_FX_EtArithB2T_008

/-!
# Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 009

Declarations of the formalization of the Weil (Frobenius) structure LpsiW on the Artin-Schreier sheaf
L_psi(f) = (cls f)^* L_psi of a function f fixed by an automorphism sigma (fixW: pull-back of a sheaf along
a sigma-invariant map), the Weil compatibility of its canonical isomorphisms (pull-back, L_psi(f + g) =
L_psi(f) (x) L_psi(g), L_psi(0) = Lambda, the duality L_psi(f)^v = L_psi(-f) with its evaluation map) and
the Frobenius action on its stalks at points over F_(q^r) (frobPt_LpsiW, trace_frobPtL_LpsiW: trace psi(a)
with a the trace of f(s)), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf, closed point and Artin-Schreier sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtLpsi_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B2T_Orb`: S4-EtArith-B2T, part 2 (row A1T, T3 core): the Frobenius of `fixW` at a closed point
* `S4.Def_RP_EtArith_B2T_Tr`: S4-EtArith-B2T, part 3 (row A1T, T1 + T3): `L_ψ(f)` as a Weil sheaf and its Frobenius traces
* `S4.Def_RP_EtArith_B2T_DualL`: S4-EtArith-B2T, part 13 (row A1T, T2): `dualIso` as a Weil map
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2T_Orb =====
section

/-!
# S4-EtArith-B2T, part 2 (row A1T, T3 core): the Frobenius of `fixW` at a closed point

For `fixW σ c hc Q` (`σ ≫ c = c`) and a `K`-point `s`, conjugated by `pullStalkIso c`:
* **`orbT_fixW`**: the orbit transport `orbT i s` is `stalkMor` of `Q` along `σ_K^i` (`sigPow`);
* **`stkEq_fixW`**: the transport between equal points is `stalkMor` along `𝟙`;
* **`arithPt_fixW`**: for `s` over `F_(q^r)`, `arithPt r s` is the Galois action `stalkAut` of `σ_K^r` on the stalk of
  `Q` at `s ≫ c` (`σ_K^r` fixes `s ≫ c` because `σ` fixes `c`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K)
  {Y B : Scheme.{u}} (σ : Y ≅ Y) (c : Y ⟶ B) (hc : σ.hom ≫ c = c) (Q : EtSh Λ B)

/-- **The orbit transport of `fixW` is `stalkMor` along `σ_K^i`.** -/
theorem orbT_fixW (i : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) :
    (pullStalkIso c Λ (kPt s)).inv.app Q ≫ orbT τ σ (fixW σ c hc Q) i s ≫
      (pullStalkIso c Λ (kPt (orbitPt (sigK τ) σ s i))).hom.app Q =
    (stalkMor ((kPt s).map c) ((kPt (orbitPt (sigK τ) σ s i)).map c) (sigPow (sigK τ) i).hom
      (orbit_w τ σ c hc i s) Λ).app Q := by
  induction i generalizing s with
  | zero =>
    rw [orbT_zero]
    erw [Category.id_comp]
    refine (Iso.inv_hom_id_app (pullStalkIso c Λ (kPt s)) Q).trans ?_
    exact (congrArg (fun φ => φ.app Q) (stalkMor_id ((kPt s).map c) Λ)).symm
  | succ i ih =>
    have key : (pullStalkIso c Λ (kPt s)).inv.app Q ≫ orbT τ σ (fixW σ c hc Q) (i + 1) s ≫
        (pullStalkIso c Λ (kPt (orbitPt (sigK τ) σ s (i + 1)))).hom.app Q =
        ((pullStalkIso c Λ (kPt s)).inv.app Q ≫ gT σ (fixW σ c hc Q) (kPt s) (kPt (movePt (sigK τ) σ s))
            (sigK τ).hom (movePt_sq _ σ s) ≫ (pullStalkIso c Λ (kPt (movePt (sigK τ) σ s))).hom.app Q) ≫
          ((pullStalkIso c Λ (kPt (movePt (sigK τ) σ s))).inv.app Q ≫
            orbT τ σ (fixW σ c hc Q) i (movePt (sigK τ) σ s) ≫
            (pullStalkIso c Λ (kPt (orbitPt (sigK τ) σ (movePt (sigK τ) σ s) i))).hom.app Q) := by
      rw [orbT_succ, stkT_eq_gT]
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
      rfl
    rw [key, gT_fixW σ c hc Q, ih (movePt (sigK τ) σ s), ← NatTrans.comp_app, stalkMor_comp]
    exact congrArg (fun φ => φ.app Q) (stalkMor_congr (Λ := Λ) ((kPt s).map c) ((kPt (orbitPt (sigK τ) σ s (i + 1))).map c)
      (sigPow_succ_hom' (sigK τ) i).symm _ _)

/-- **The arithmetic Frobenius of `fixW` at `s` is the action of `σ_K^r` on `Q_(s ≫ c)`.** -/
theorem arithPt_fixW (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) :
    (pullStalkIso c Λ (kPt s)).inv.app Q ≫ arithPt τ σ (fixW σ c hc Q) r s h ≫
      (pullStalkIso c Λ (kPt s)).hom.app Q =
    (((kPt s).map c).stalkAut Λ (sigPow (sigK τ) r).hom (arith_w τ σ c hc r s h)).app Q := by
  have key : (pullStalkIso c Λ (kPt s)).inv.app Q ≫ arithPt τ σ (fixW σ c hc Q) r s h ≫
      (pullStalkIso c Λ (kPt s)).hom.app Q =
      ((pullStalkIso c Λ (kPt s)).inv.app Q ≫ orbT τ σ (fixW σ c hc Q) r s ≫
        (pullStalkIso c Λ (kPt (orbitPt (sigK τ) σ s r))).hom.app Q) ≫
      ((pullStalkIso c Λ (kPt (orbitPt (sigK τ) σ s r))).inv.app Q ≫
        stkEq σ (fixW σ c hc Q) (show orbitPt (sigK τ) σ s r = s from h) ≫
        (pullStalkIso c Λ (kPt s)).hom.app Q) := by
    unfold arithPt
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [key, orbT_fixW τ σ c hc Q r s, stkEq_fixW σ c hc Q, ← NatTrans.comp_app, stalkMor_comp]
  exact congrArg (fun φ => φ.app Q) (stalkMor_congr (Λ := Λ) ((kPt s).map c) ((kPt s).map c)
    (Category.id_comp (sigPow (sigK τ) r).hom) _ (arith_w τ σ c hc r s h))

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_Tr =====
section

/-!
# S4-EtArith-B2T, part 3 (row A1T, T1 + T3): `L_ψ(f)` as a Weil sheaf and its Frobenius traces

For `Y` with `σ : Y ≅ Y` (covering `σ_K = Spec τ`), `ι : F_q → Γ(Y)` and `f ∈ Γ(Y)` fixed by `σ` (**`cls_fix`**),
**`LpsiW σ ι f hσ`** is `L_ψ(f) = (cls ι f)^* L_ψ` with the Frobenius structure of `fixW`. If `τ` is the `q`-power
map of `K` and `s` is a `K`-point over `F_(q^r)` (`IsPtOver r s`), then for every `a ∈ F_q` with
`a = Σ_(i<r) τ^i (f(s))` (the trace of `f(s)` from `F_(q^r)` to `F_q`):
* **`arithPt_LpsiW`**: the arithmetic Frobenius acts on `L_ψ(f)_s` by `ψ(-a)`;
* **`frobPt_LpsiW`**: the geometric Frobenius acts by `ψ(a)`;
* **`trace_frobPtL_LpsiW`**: `Tr(Frob_s | L_ψ(f)_s) = ψ(a)` (rank one free stalk).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP RamanujanPetersson.EtLpsi RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Pow

end Pow

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
  {K : Type} [Field K] [IsSepClosed K] (τ : K ≃+* K) {Y : Scheme.{0}} (σ : Y ≅ Y)

/-- **The arithmetic Frobenius of `L_ψ(f)` at a point over `F_(q^r)` is `ψ(-Tr f(s))`.** -/
theorem arithPt_LpsiW (hτq : ∀ x : K, τ x = x ^ Fintype.card Fq) (ι : Fq →+* Γ(Y, ⊤)) (f : Γ(Y, ⊤))
    (hσ : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y)
    (h : IsPtOver (sigK τ) σ r s) (a : Fq)
    (ha : topHom s (ι a) = ∑ i ∈ Finset.range r, ((τ : K →+* K) ^ i) (topHom s f))
    (v : ((kPt s).stalkF Λ).obj (LpsiW Fq Λ ψ σ ι f hσ).G) :
    (arithPt τ σ (LpsiW Fq Λ ψ σ ι f hσ) r s h).hom v = ψ (-a) • v := by
  have key := arithPt_fixW τ σ (cls Fq Y ι f) hσ (Lu Fq Λ ψ) r s h
  have e1 : ((pullStalkIso (cls Fq Y ι f) Λ (kPt s)).hom.app (Lu Fq Λ ψ)).hom
      ((arithPt τ σ (LpsiW Fq Λ ψ σ ι f hσ) r s h).hom v) =
      ((((kPt s).map (cls Fq Y ι f)).stalkAut Λ (sigPow (sigK τ) r).hom
        (arith_w τ σ (cls Fq Y ι f) hσ r s h)).app (Lu Fq Λ ψ)).hom
        (((pullStalkIso (cls Fq Y ι f) Λ (kPt s)).hom.app (Lu Fq Λ ψ)).hom v) := by
    rw [← key]
    change _ = ((pullStalkIso (cls Fq Y ι f) Λ (kPt s)).hom.app (Lu Fq Λ ψ)).hom
      ((arithPt τ σ (LpsiW Fq Λ ψ σ ι f hσ) r s h).hom
        (((pullStalkIso (cls Fq Y ι f) Λ (kPt s)).inv.app (Lu Fq Λ ψ)).hom
          (((pullStalkIso (cls Fq Y ι f) Λ (kPt s)).hom.app (Lu Fq Λ ψ)).hom v)))
    rw [EtArithP.iso_inv_hom_apply]
  rw [stalkAut_Lu Fq Λ ψ τ hτq ι f r s _ a ha] at e1
  have inj : Function.Injective ((pullStalkIso (cls Fq Y ι f) Λ (kPt s)).hom.app (Lu Fq Λ ψ)).hom :=
    fun v₁ v₂ hv => (iso_hom_inv_apply (e := (pullStalkIso (cls Fq Y ι f) Λ (kPt s)).app (Lu Fq Λ ψ))
      (w := v₁)).symm.trans ((congrArg ((pullStalkIso (cls Fq Y ι f) Λ (kPt s)).inv.app (Lu Fq Λ ψ)).hom hv).trans
        (iso_hom_inv_apply (e := (pullStalkIso (cls Fq Y ι f) Λ (kPt s)).app (Lu Fq Λ ψ)) (w := v₂)))
  apply inj
  refine e1.trans ?_
  exact (map_smul ((pullStalkIso (cls Fq Y ι f) Λ (kPt s)).hom.app (Lu Fq Λ ψ)).hom (ψ (-a)) v).symm

/-- **The geometric Frobenius of `L_ψ(f)` at a point over `F_(q^r)` is `ψ(Tr f(s))`.** -/
theorem frobPt_LpsiW (hτq : ∀ x : K, τ x = x ^ Fintype.card Fq) (ι : Fq →+* Γ(Y, ⊤)) (f : Γ(Y, ⊤))
    (hσ : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y)
    (h : IsPtOver (sigK τ) σ r s) (a : Fq)
    (ha : topHom s (ι a) = ∑ i ∈ Finset.range r, ((τ : K →+* K) ^ i) (topHom s f))
    (v : ((kPt s).stalkF Λ).obj (LpsiW Fq Λ ψ σ ι f hσ).G) :
    (frobPt τ σ (LpsiW Fq Λ ψ σ ι f hσ) r s h).hom v = ψ a • v := by
  have e := congrArg (fun φ => φ.hom (ψ a • v)) (arithPt_frobPt τ σ (LpsiW Fq Λ ψ σ ι f hσ) r s h)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at e
  rw [map_smul, arithPt_LpsiW Fq Λ ψ τ σ hτq ι f hσ r s h a ha, smul_smul, ← AddChar.map_add_eq_mul,
    add_neg_cancel, AddChar.map_zero_eq_one, one_smul] at e
  exact e

/-- **`Tr(Frob_s | L_ψ(f)_s) = ψ(Tr f(s))`** (the stalk is free of rank one). -/
theorem trace_frobPtL_LpsiW [Nontrivial Λ] (hτq : ∀ x : K, τ x = x ^ Fintype.card Fq) (ι : Fq →+* Γ(Y, ⊤))
    (f : Γ(Y, ⊤)) (hσ : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y)
    (h : IsPtOver (sigK τ) σ r s) (a : Fq)
    (ha : topHom s (ι a) = ∑ i ∈ Finset.range r, ((τ : K →+* K) ^ i) (topHom s f)) :
    LinearMap.trace Λ (((kPt s).stalkF Λ).obj (LpsiW Fq Λ ψ σ ι f hσ).G)
      (frobPtL τ σ (LpsiW Fq Λ ψ σ ι f hσ) r s h).toLinearMap = ψ a := by
  have : Module.Free Λ (((kPt s).stalkF Λ).obj (LpsiW Fq Λ ψ σ ι f hσ).G) := free_stalk Fq Λ ψ Y ι f (kPt s)
  have : Module.Finite Λ (((kPt s).stalkF Λ).obj (LpsiW Fq Λ ψ σ ι f hσ).G) :=
    Module.Finite.equiv (stalkIso Fq Λ ψ Y ι f (kPt s)).toLinearEquiv.symm
  have e : (frobPtL τ σ (LpsiW Fq Λ ψ σ ι f hσ) r s h).toLinearMap = ψ a • LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    exact frobPt_LpsiW Fq Λ ψ τ σ hτq ι f hσ r s h a ha v
  have hr : Module.finrank Λ (((kPt s).stalkF Λ).obj (LpsiW Fq Λ ψ σ ι f hσ).G) = 1 :=
    ((stalkIso Fq Λ ψ Y ι f (kPt s)).toLinearEquiv.finrank_eq).trans (Module.finrank_self Λ)
  rw [e, map_smul, LinearMap.trace_id, hr, Nat.cast_one, smul_eq_mul, mul_one]

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_DualL =====
section

/-!
# S4-EtArith-B2T, part 13 (row A1T, T2): `dualIso` as a Weil map

On `(Y, σ)` with `σ` fixing `ι` and `f`:
* **`dualPairW`**: the pairing `dualPair : L_ψ(-f) ⊗ L_ψ(f) ⟶ Λ` is a Weil map (`sumIso⁻¹`, `lpsiCongr`, `zeroIso`);
* **`dualLW`**: the dual Weil sheaf `L_ψ(f)^∨` (structure transported along `dualIso`), and
  **`dualLW_ev`**: the evaluation `L_ψ(f)^∨ ⊗ L_ψ(f) ⟶ Λ` is a Weil map for it (so `dualLW` is the dual Weil
  structure: the one making evaluation Frobenius-equivariant);
* **`dualIsoW`**: `dualIso : L_ψ(-f) ≅ L_ψ(f)^∨` is a Weil map `LpsiW (-f) ⟶ dualLW`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtArithA RamanujanPetersson.EtLpsi RamanujanPetersson.K0

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
  {Y : Scheme.{0}} (σ : Y ≅ Y) (ι : Fq →+* Γ(Y, ⊤)) (f : Γ(Y, ⊤))

theorem dualLW_ev_a (hι : σ.hom.appTop.hom.comp ι = ι) (hf : σ.hom.appTop.hom f = f)
    (hσn : σ.hom ≫ cls Fq Y ι (-f) = cls Fq Y ι (-f)) (hσp : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) :
    (dualLW_ev Fq Λ ψ σ ι f hι hf hσn hσp).a = evSh (Lpsi Fq Λ ψ Y ι f) (unitSh Λ Y) :=
  evW_a σ _ _ _ _ _ _

end RamanujanPetersson.EtArithB2T

end

end


