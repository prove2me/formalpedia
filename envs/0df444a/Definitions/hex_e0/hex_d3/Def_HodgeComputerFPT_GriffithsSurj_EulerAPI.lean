-- Prove2me | Definitions.hex_e0.hex_d3.Def_HodgeComputerFPT_GriffithsSurj_EulerAPI
-- name    : HodgeComputerFPT_GriffithsSurj_EulerAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:24:54.20724+00:00
-- url     : https://prove2.me/theorems/e0d30ad4-495d-5e4e-9c0d-ff7f5571afb6
-- title:
--   HodgeComputer definitions: GriffithsSurj EulerAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GriffithsSurj_EulerAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGriffithsSurj.lean

import Definitions.hex_fe.hex_0b.Def_HodgeComputerFPT_GriffithsSurj_SigmaComplex
import Theorems.hex_06.hex_19.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_euler_maps

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section EulerAPIDefs

variable {K : Type u} [Field K] [CharZero K]
variable (H : Poly4 K) (hH : H.IsHomogeneous 6)

lemma kappaTopEquiv_mem_boundaries (α : eulerSub H hH 3)
    (hα : (α : (eulerTwistedComplex H hH).obj 3) ∈ (eulerTwistedComplex H hH).boundaries 3) :
    ((kappaTopEquiv H hH α : wtNegTwoSub H hH 4) : (twistedWtNegTwoComplex H hH).obj 4) ∈
      (twistedWtNegTwoComplex H hH).boundaries 4 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_maps.{u}.kappaTopEquiv_mem_boundaries H hH α hα

lemma kappaTopEquiv_symm_mem_boundaries (γ : wtNegTwoSub H hH 4)
    (hγ : (γ : (twistedWtNegTwoComplex H hH).obj 4) ∈ (twistedWtNegTwoComplex H hH).boundaries 4) :
    (((kappaTopEquiv H hH).symm γ : eulerSub H hH 3) : (eulerTwistedComplex H hH).obj 3) ∈
      (eulerTwistedComplex H hH).boundaries 3 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_maps.{u}.kappaTopEquiv_symm_mem_boundaries H hH γ hγ

lemma wtNegTwoSub_top_rep (γ : wtNegTwoSub H hH 4) :
    ∃ (k : ℕ) (P : Poly4 K), P.IsHomogeneous (6 * k) ∧
      γ.1.1 = (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (P • (omega4S (K := K)).1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_maps.{u}.wtNegTwoSub_top_rep H hH γ

lemma topPoleForm_relGen_mem_boundaries (k : ℕ) (i : Fin 4) (Q : Poly4 K) :
    (pochhammer23 (k + 1) : K) • topPoleForm H hH (k + 1) (Q * MvPolynomial.pderiv i H) -
      (pochhammer23 k : K) • topPoleForm H hH k (MvPolynomial.pderiv i Q) ∈
    (twistedWtNegTwoComplex H hH).boundaries 4 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_maps.{u}.topPoleForm_relGen_mem_boundaries H hH k i Q

lemma topCoeffH_omega4 :
    topCoeffH H (deRhamAlgMap (toPolyLoc H) (omega4S (K := K)).1) = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_maps.{u}.topCoeffH_omega4 H

private lemma eulerH3ToRationalQuot_vanish_boundaries (hH_ne : H ≠ 0) (γ : wtNegTwoSub H hH 4)
    (hγ : (γ : (twistedWtNegTwoComplex H hH).obj 4) ∈ (twistedWtNegTwoComplex H hH).boundaries 4) :
    (algebraMap (Poly4 K) (FractionRing (Poly4 K)) H) ^ 2 * locToFrac H hH_ne (topCoeffH H γ.1.1) ∈
      twistedDivRange H :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_maps.{u}.eulerH3ToRationalQuot_vanish_boundaries H hH hH_ne γ hγ

/-- **Top Cohomology Isomorphism `H³(E•) ≃ₗ[K] H⁴(C•)`** induced by `κ` (inverse `ι_E`)! -/
def eulerH3EquivTopH4 :
    (eulerTwistedComplex H hH).H 3 ≃ₗ[K] (twistedWtNegTwoComplex H hH).H 4 := by
  let eE3 : (eulerTwistedComplex H hH).obj 3 ≃ₗ[K] eulerSub H hH 3 :=
    LinearEquiv.refl K (eulerSub H hH 3)
  let eC4 : (twistedWtNegTwoComplex H hH).obj 4 ≃ₗ[K] wtNegTwoSub H hH 4 :=
    LinearEquiv.refl K (wtNegTwoSub H hH 4)
  have hE3_cyc : ∀ α : (eulerTwistedComplex H hH).obj 3, (eulerTwistedComplex H hH).d 3 α = 0 := fun α =>
    (eulerSub_subsingleton_of_ge_four H hH (le_refl 4)).elim _ _
  have hC4_cyc : ∀ γ : (twistedWtNegTwoComplex H hH).obj 4, (twistedWtNegTwoComplex H hH).d 4 γ = 0 := fun γ =>
    Subtype.ext (exteriorPower_loc_eq_zero_of_gt_four H (p := 5) (by omega) _)
  let mkE3 : eulerSub H hH 3 →ₗ[K] (eulerTwistedComplex H hH).H 3 :=
    { toFun := fun α => KComplex.mkH (eulerTwistedComplex H hH) 3 (eE3.symm α) (hE3_cyc (eE3.symm α))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let mkC4 : wtNegTwoSub H hH 4 →ₗ[K] (twistedWtNegTwoComplex H hH).H 4 :=
    { toFun := fun γ => KComplex.mkH (twistedWtNegTwoComplex H hH) 4 (eC4.symm γ) (hC4_cyc (eC4.symm γ))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let fwd : (eulerTwistedComplex H hH).H 3 →ₗ[K] (twistedWtNegTwoComplex H hH).H 4 :=
    Submodule.liftQ _ (mkC4.comp ((kappaTopEquiv H hH).toLinearMap.comp (eE3.toLinearMap.comp (Submodule.subtype _)))) (by
      rintro ⟨α, _⟩ hα
      exact (KComplex.mkH_eq_zero_iff (twistedWtNegTwoComplex H hH) 4
        (eC4.symm (kappaTopEquiv H hH (eE3 α))) (hC4_cyc _)).mpr
        (kappaTopEquiv_mem_boundaries H hH (eE3 α) hα))
  let bwd : (twistedWtNegTwoComplex H hH).H 4 →ₗ[K] (eulerTwistedComplex H hH).H 3 :=
    Submodule.liftQ _ (mkE3.comp ((kappaTopEquiv H hH).symm.toLinearMap.comp (eC4.toLinearMap.comp (Submodule.subtype _)))) (by
      rintro ⟨γ, _⟩ hγ
      exact (KComplex.mkH_eq_zero_iff (eulerTwistedComplex H hH) 3
        (eE3.symm ((kappaTopEquiv H hH).symm (eC4 γ))) (hE3_cyc _)).mpr
        (kappaTopEquiv_symm_mem_boundaries H hH (eC4 γ) hγ))
  exact LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun q => by
      induction q using Submodule.Quotient.induction_on with | H γ =>
      exact congrArg (Submodule.Quotient.mk (p := (twistedWtNegTwoComplex H hH).boundariesInCycles 4))
        (Subtype.ext (congrArg eC4.symm ((kappaTopEquiv H hH).apply_symm_apply (eC4 γ.1)))))
    (LinearMap.ext fun q => by
      induction q using Submodule.Quotient.induction_on with | H α =>
      exact congrArg (Submodule.Quotient.mk (p := (eulerTwistedComplex H hH).boundariesInCycles 3))
        (Subtype.ext (congrArg eE3.symm ((kappaTopEquiv H hH).symm_apply_apply (eE3 α.1)))))

/-- Raw symbol map `Poles K →ₗ[K] H⁴(C•)` sending `single k P ↦ [(2/3)_k • P_{6k} / H^{k+1} • ω₄]`. -/
def rawTopSymbolMap : Poles K →ₗ[K] (twistedWtNegTwoComplex H hH).H 4 :=
  let hC4_cyc : ∀ γ : wtNegTwoSub H hH 4, (twistedWtNegTwoComplex H hH).d 4 γ = 0 := fun γ =>
    Subtype.ext (exteriorPower_loc_eq_zero_of_gt_four H (p := 5) (by omega) _)
  Finsupp.lsum K fun k =>
    { toFun := fun P =>
        KComplex.mkH (twistedWtNegTwoComplex H hH) 4
          ((pochhammer23 k : K) • topPoleForm H hH k P) (hC4_cyc _)
      map_add' := fun P Q => by
        rw [topPoleForm_add, smul_add]; rfl
      map_smul' := fun c P => by
        rw [topPoleForm_smul, smul_comm]; rfl }

/-- **Canonical Griffiths–Dwork Symbol Map `Symbols K H →ₗ[K] H³(E•)`:**
sends `symbol K H k P` (`⟨P, k⟩`) to `[(2/3)_k • P_{6k} / H^{k+1} • Ω_{ℙ³}] ∈ H³(E•)`! -/
def griffithsSymbolMap : Symbols K H →ₗ[K] (eulerTwistedComplex H hH).H 3 :=
  (eulerH3EquivTopH4 H hH).symm.toLinearMap.comp
    (Submodule.liftQ (relations K H) (rawTopSymbolMap H hH) (by
      rw [relations, Submodule.span_le]
      rintro _ ⟨k, i, Q, rfl⟩
      change rawTopSymbolMap H hH (Finsupp.single (k + 1) (Q * MvPolynomial.pderiv i H) -
        Finsupp.single k (MvPolynomial.pderiv i Q)) = 0
      rw [map_sub]
      simp only [rawTopSymbolMap, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
      let x : (twistedWtNegTwoComplex H hH).obj 4 :=
        (pochhammer23 (k + 1) : K) • topPoleForm H hH (k + 1) (Q * MvPolynomial.pderiv i H) -
        (pochhammer23 k : K) • topPoleForm H hH k (MvPolynomial.pderiv i Q)
      change KComplex.mkH (twistedWtNegTwoComplex H hH) 4 x _ = 0
      exact (KComplex.mkH_eq_zero_iff (twistedWtNegTwoComplex H hH) 4 x _).mpr
        (topPoleForm_relGen_mem_boundaries H hH k i Q)))

lemma eulerH3EquivTopH4_griffithsSymbolMap (k : ℕ) (P : Poly4 K) :
    eulerH3EquivTopH4 H hH (griffithsSymbolMap H hH (symbol K H k P)) =
      KComplex.mkH (twistedWtNegTwoComplex H hH) 4
        ((pochhammer23 k : K) • topPoleForm H hH k P)
        (Subtype.ext (exteriorPower_loc_eq_zero_of_gt_four H (p := 5) (by omega) _)) := by
  change (eulerH3EquivTopH4 H hH) ((eulerH3EquivTopH4 H hH).symm (rawTopSymbolMap H hH (Finsupp.single k P))) = _
  rw [(eulerH3EquivTopH4 H hH).apply_symm_apply]
  simp only [rawTopSymbolMap, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]

/-- **Canonical Map `H³(E•) →ₗ[K] FptSymbols.RationalQuotient H`:**
sends `[F • Ω_{ℙ³}] ↦ [H² F] ∈ Frac(K[x₀..x₃]) / im(twistedDiv H)`, well-defined via `W_i = -H² V_i`
giving `H² F = twistedDiv H W` with exact constant `+1`! -/
def eulerH3ToRationalQuot (hH_ne : H ≠ 0) :
    (eulerTwistedComplex H hH).H 3 →ₗ[K] RationalQuotient H :=
  let raw : wtNegTwoSub H hH 4 →ₗ[K] FractionRing (Poly4 K) :=
    { toFun := fun γ =>
        (algebraMap (Poly4 K) (FractionRing (Poly4 K)) H) ^ 2 *
          locToFrac H hH_ne (topCoeffH H γ.1.1)
      map_add' := fun x y => by
        change _ * locToFrac H hH_ne (topCoeffH H (x.1.1 + y.1.1)) = _
        rw [map_add, map_add, mul_add]
      map_smul' := fun c x => by
        change _ * locToFrac H hH_ne (topCoeffH H (c • x.1.1)) =
          c • (_ * locToFrac H hH_ne (topCoeffH H x.1.1))
        rw [← algebraMap_smul (PolyLoc H) c, map_smul, algebraMap_smul, map_smul,
            Algebra.smul_def, Algebra.smul_def]
        ring }
  let onH4 : (twistedWtNegTwoComplex H hH).H 4 →ₗ[K] RationalQuotient H :=
    Submodule.liftQ _ ((twistedDivRange H).mkQ.comp (raw.comp (Submodule.subtype _))) (by
      rintro ⟨γ, _⟩ hγ
      change (twistedDivRange H).mkQ (raw γ) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact eulerH3ToRationalQuot_vanish_boundaries H hH hH_ne γ hγ)
  onH4.comp (eulerH3EquivTopH4 H hH).toLinearMap

end EulerAPIDefs

/-- Bundled Part 3 vanishing theorem `H^n(E•) = 0` (`n ≠ 3`). -/
structure GriffithsVanishProp : Prop where
  eulerTwisted_H_subsingleton_of_ne_three : ∀ {K : Type u} [Field K] [CharZero K]
    (H : Poly4 K) (hH : H.IsHomogeneous 6) (D : ℕ),
    (∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H)) →
    ∀ {n : ℤ}, n ≠ 3 → Subsingleton ((eulerTwistedComplex H hH).H n)

/-- Bundled Part 3-4 surjectivity and rational-realization bridge theorems. -/
structure GriffithsSurjRatProp : Prop where
  griffiths_surj_S0_S6_S12 : ∀ {K : Type u} [Field K] [CharZero K]
    (H : Poly4 K) (hH : H.IsHomogeneous 6) (D : ℕ),
    (∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H)) →
    ∀ (c : (eulerTwistedComplex H hH).H 3),
    ∃ (P₀ P₁ P₂ : Poly4 K),
      P₀.IsHomogeneous 0 ∧ P₁.IsHomogeneous 6 ∧ P₂.IsHomogeneous 12 ∧
      c = griffithsSymbolMap H hH (symbol K H 0 P₀ + symbol K H 1 P₁ + symbol K H 2 P₂)
  griffiths_surj_S6_S12_odd : ∀ {K : Type u} [Field K] [CharZero K]
    (H : Poly4 K) (hH : H.IsHomogeneous 6) (hHeven : sigmaPoly K H = H) (D : ℕ),
    (∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H)) →
    ∀ {c : (eulerTwistedComplex H hH).H 3}, c ∈ sigmaOddH3 H hH hHeven →
    ∃ (P₁ P₂ : Poly4 K),
      P₁.IsHomogeneous 6 ∧ sigmaPoly K P₁ = -P₁ ∧
      P₂.IsHomogeneous 12 ∧ sigmaPoly K P₂ = -P₂ ∧
      c = griffithsSymbolMap H hH (symbol K H 1 P₁ + symbol K H 2 P₂)
  griffiths_surj_of_span_B6_B12 : ∀ {K : Type u} [Field K] [CharZero K]
    (H : Poly4 K) (hH : H.IsHomogeneous 6) (hHeven : sigmaPoly K H = H) (D : ℕ),
    (∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H)) →
    (∀ P : Poly4 K, P.IsHomogeneous 6 → sigmaPoly K P = -P →
      P ∈ Submodule.span K (Set.range fun i : Fin 32 => mon K (B6 i)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)).restrictScalars K) →
    (∀ P : Poly4 K, P.IsHomogeneous 12 → sigmaPoly K P = -P →
      P ∈ Submodule.span K (Set.range fun j : Fin 16 => mon K (B12 j)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)).restrictScalars K) →
    ∀ {c : (eulerTwistedComplex H hH).H 3}, c ∈ sigmaOddH3 H hH hHeven →
    ∃ v : Label → K, griffithsSymbolMap H hH (vectorRealize H v) = c
  eulerH3ToRationalQuot_comp_vectorRealize : ∀ {K : Type u} [Field K] [CharZero K]
    (H : Poly4 K) (hH : H.IsHomogeneous 6) (hH_ne : H ≠ 0) (v : Label → K),
    eulerH3ToRationalQuot H hH hH_ne (griffithsSymbolMap H hH (vectorRealize H v)) =
      rationalRealize H hH_ne (vectorRealize H v)
  ker_griffithsVector_le_frameKernel : ∀ {K : Type u} [Field K] [CharZero K]
    (H : Poly4 K) (hH : H.IsHomogeneous 6) (hH_ne : H ≠ 0),
    LinearMap.ker ((griffithsSymbolMap H hH).comp (vectorRealize H)) ≤ frameKernel H hH_ne

end FptGriffithsSurj


