-- Prove2me | Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
-- name    : WeilConjectures_PoincareDuality_CurveTraceAux
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:18:32.299254+00:00
-- url     : https://prove2.me/theorems/459d5185-a49d-5141-9261-870f7b1f89e3
-- title:
--   The coefficients Q_ℓ/Z_ℓ as a colimit
-- statement:
--   `Lseq`: the sequence $\Lambda_0\to\Lambda_1\to\cdots$; $\mathbb Q_\ell/\mathbb Z_\ell$ is its colimit (`coconeQ`, `isColimitQ`), also as constant sheaves (`Dsh`, `isColimitQSh`); `Hq q` the cohomology functor, identified with $\mathrm{Ext}^q$ from the free sheaf (`extH`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3b.hex_7f.Def_WeilConjectures_CurveTrace_HcBasic
import Definitions.hex_68.hex_11.Def_WeilConjectures_PoincareDuality_CurveTraceExtDualAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The coefficients Q_ℓ/Z_ℓ as a colimit -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.CurveTr

open WeilConjectures.Etale WeilConjectures.TraceFormula.Assembly WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The sequence `Λ₀ ⟶ Λ₁ ⟶ ⋯` of coefficient groups. -/
abbrev Lseq : ℕ ⥤ Ab.{1} := Functor.ofSequence (fun ν ↦ iotaLam.{0} ℓ ν)

lemma iotaLam_iotaQ (ν : ℕ) : iotaLam.{0} ℓ ν ≫ iotaQ ℓ (ν + 1) = iotaQ ℓ ν := by
  ext ⟨a⟩
  change iotaQ0 ℓ (ν + 1) (mulEll ℓ ν a) = iotaQ0 ℓ ν a
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [iotaQ0_eq ℓ (ν + 1) _ ((ℓ : ℤ_[ℓ]) * (k : ℤ_[ℓ]))
      (by rw [map_mul, map_natCast, map_intCast, mulEll_intCast]),
    iotaQ0_eq ℓ ν _ (k : ℤ_[ℓ]) (map_intCast _ _), ← nsmul_eq_mul, map_nsmul,
    Padic.ell_smul_phi]

/-- `ℚ_ℓ/ℤ_ℓ` as a cocone over `Lseq ℓ`. -/
def coconeQ : Cocone (Lseq ℓ) where
  pt := qAb ℓ
  ι := NatTrans.ofSequence (fun ν ↦ iotaQ ℓ ν) (fun ν ↦ by
    rw [show (Lseq ℓ).map (homOfLE (ν.le_add_right 1)) = iotaLam.{0} ℓ ν from
      Functor.ofSequence_map_homOfLE_succ _ ν]
    simp only [Functor.const_obj_map, Category.comp_id]
    exact iotaLam_iotaQ ℓ ν)

lemma exists_pow_smul_eq_zero (z : QlZl ℓ) : ∃ n : ℕ, ℓ ^ n • z = 0 := by
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective (PadicInt.subring ℓ).toAddSubgroup z
  by_cases hw : ‖w‖ ≤ 1
  · exact ⟨0, by rw [pow_zero, one_smul]; exact (QuotientAddGroup.eq_zero_iff w).2 hw⟩
  · set n := Int.toNat (-w.valuation) with hn
    have hn_coe : (n : ℤ) = -w.valuation := by
      rw [hn, Int.toNat_of_nonneg]
      rw [Right.nonneg_neg_iff]
      rw [_root_.Padic.norm_le_one_iff_val_nonneg, not_le] at hw
      exact hw.le
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hw
      exact hw zero_le_one
    refine ⟨n, ?_⟩
    have h1 : ‖ℓ ^ n • w‖ = 1 := by
      rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, _root_.Padic.norm_p_pow,
        _root_.Padic.norm_eq_zpow_neg_valuation hw0, ← zpow_add', hn_coe, neg_neg,
        add_neg_cancel, zpow_zero]
      exact Or.inl (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
    have h2 : QuotientAddGroup.mk' (PadicInt.subring ℓ).toAddSubgroup (ℓ ^ n • w) = 0 := by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact h1.le
    rw [map_nsmul] at h2
    exact h2

/-- `ℚ_ℓ/ℤ_ℓ` is the colimit of `Lseq ℓ`. -/
def isColimitQ : IsColimit (coconeQ ℓ) := by
  have : ReflectsColimit (Lseq ℓ) (forget Ab.{1}) := reflectsColimit_of_reflectsIsomorphisms _ _
  refine isColimitOfReflects (forget Ab.{1}) (Types.FilteredColimit.isColimitOf _ _ ?_ ?_)
  · rintro ⟨z⟩
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero ℓ z
    obtain ⟨b, hb⟩ := Padic.exists_phi ℓ n z (by rw [pow_succ', mul_smul, hn, smul_zero])
    exact ⟨n, ULift.up (PadicInt.toZModPow (n + 1) b),
      ULift.ext _ _ ((iotaQ0_eq ℓ n _ b rfl).trans hb).symm⟩
  · intro i j xi xj h
    refine ⟨max i j, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), ?_⟩
    have := SQ_mono ℓ (max i j)
    have inj : Function.Injective (iotaQ ℓ (max i j)) :=
      (AddCommGrpCat.mono_iff_injective _).1 inferInstance
    apply inj
    have h1 := ConcreteCategory.congr_hom ((coconeQ ℓ).w (homOfLE (le_max_left i j))) xi
    have h2 := ConcreteCategory.congr_hom ((coconeQ ℓ).w (homOfLE (le_max_right i j))) xj
    rw [ConcreteCategory.comp_apply] at h1 h2
    exact h1.trans ((show (coconeQ ℓ).ι.app i xi = (coconeQ ℓ).ι.app j xj from h).trans h2.symm)

variable (X : Scheme.{0})

/-- The sequence of constant sheaves `Λ_ν` on `X`. -/
abbrev Dsh : ℕ ⥤ SmallEtaleAbelianSheaf X :=
  Lseq ℓ ⋙ constantSheaf (smallEtaleSiteTopology X) Ab.{1}

/-- The constant sheaf `ℚ_ℓ/ℤ_ℓ` is the colimit of the constant sheaves `Λ_ν`. -/
def isColimitQSh :
    IsColimit ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).mapCocone (coconeQ ℓ)) := by
  haveI : PreservesColimitsOfSize.{0, 0} (constantSheaf (smallEtaleSiteTopology X) Ab.{1}) :=
    (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal).leftAdjoint_preservesColimits
  exact isColimitOfPreserves _ (isColimitQ ℓ)

/-- The functor `F ↦ H^q(X, F)`. -/
def Hq (q : ℕ) : SmallEtaleAbelianSheaf X ⥤ AddCommGrpCat.{1} where
  obj F := AddCommGrpCat.of (SmallEtaleCohomology X F q)
  map f := AddCommGrpCat.ofHom (Sheaf.H.map f q)
  map_id F := by
    ext x
    exact Sheaf.H.map_id_apply x
  map_comp f g := by
    ext x
    exact Sheaf.H.map_comp_apply f g x

/-- `Ext^q` from the free sheaf on `X` is `H^q(X, -)`. -/
def extH (q : ℕ) :
    extFunctorObj.{1} (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) q ≅
      Hq X q :=
  NatIso.ofComponents (fun F ↦ (P1Proper.ElemFib.extTopEquiv F q).toAddCommGrpIso) (by
    intro F G f
    ext x
    exact (Ext.comp_assoc (a := q) _ _ _ (zero_add q) (add_zero q) (by omega)).symm)

section Curve

variable {K : Type} [Field K] [IsAlgClosed K] {Cb : Scheme.{0}} [IsIntegral Cb]
  (c : Cb ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  {ℓ} (hℓ : (ℓ : K) ≠ 0)
  {ζ : ℕ → K} (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1))) (hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)

end Curve

end WeilConjectures.PoincareDuality.CurveTr


