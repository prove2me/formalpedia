-- Prove2me | Definitions.hex_91.hex_12.Def_WeilConjectures_P1Proper_JShriek
-- name    : WeilConjectures_P1Proper_JShriek
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:27:22.007605+00:00
-- url     : https://prove2.me/theorems/91122cad-10b5-558e-a07a-939924fd412d
-- title:
--   Extension by zero and finite locally constant higher direct images
-- statement:
--   The file proves: in an exact sequence $A\to B\to C\to D\to E$ of abelian sheaves with $A,B,D,E$ finite locally constant, $C$ is finite locally constant; the zero sheaf is finite locally constant; $f_*$ preserves monomorphisms. It introduces `RqLcc f F` ($R^qf_*F$ is finite locally constant for every $q$) and `shriekConstIso`: $j_!\underline M\cong$ the first term of the excision sequence $0\to j_!j^*F\to F\to i_*i^*F\to0$ for $F=\underline M$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.6 (tag 03RX), p. 101. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L), p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_24.hex_0d.Def_WeilConjectures_P1Proper_HigherDirectImageExactnessComplement
import Definitions.hex_c7.hex_c8.Def_WeilConjectures_P1Proper_N18Finite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero and finite locally constant higher direct images -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject

namespace WeilConjectures.P1Proper.JShriek

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section AbelianLemma

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {A B C D E : 𝒜} (a : A ⟶ B) (b : B ⟶ C)
  (c : C ⟶ D) (d : D ⟶ E) (hab : a ≫ b = 0) (hbc : b ≫ c = 0) (hcd : c ≫ d = 0)

include hbc in
lemma cokernelDesc_kernelLift :
    cokernel.desc a b hab ≫ kernel.lift d c hcd = 0 := by
  rw [← cancel_epi (cokernel.π a), ← cancel_mono (kernel.ι d)]
  simp [hbc]

theorem shortExact_coker_ker (h₁ : (ShortComplex.mk a b hab).Exact)
    (h₂ : (ShortComplex.mk b c hbc).Exact) (h₃ : (ShortComplex.mk c d hcd).Exact) :
    (ShortComplex.mk _ _ (cokernelDesc_kernelLift a b c d hab hbc hcd)).ShortExact := by
  have hm : Mono (cokernel.desc a b hab) := h₁.mono_cokernelDesc
  have he : Epi (kernel.lift d c hcd) := h₃.epi_kernelLift
  have hz : b ≫ kernel.lift d c hcd = 0 := by
    rw [← cancel_mono (kernel.ι d)]
    simp [hbc]
  let S₀ : ShortComplex 𝒜 := ShortComplex.mk b (kernel.lift d c hcd) hz
  let φ₁ : S₀ ⟶ ShortComplex.mk b c hbc :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := kernel.ι d }
  have h₀ : S₀.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₁).2 h₂
  let φ₂ : S₀ ⟶ ShortComplex.mk _ _ (cokernelDesc_kernelLift a b c d hab hbc hcd) :=
    { τ₁ := cokernel.π a
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _ }
  have : Epi φ₂.τ₁ := inferInstanceAs (Epi (cokernel.π a))
  exact { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₂).1 h₀ }

end AbelianLemma

section Lcc

variable {X : Scheme.{u}}

lemma isFiniteLocallyConstant_of_isZero {Z : SmallEtaleAbelianSheaf X} (hZ : IsZero Z) :
    IsFiniteLocallyConstant Z :=
  (isFiniteLocallyConstant_iso hZ.isoZero).mpr (isFiniteLocallyConstant_zero X)

theorem isFiniteLocallyConstant_of_exact₅ {A B C D E : SmallEtaleAbelianSheaf X} (a : A ⟶ B)
    (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E) (hab : a ≫ b = 0) (hbc : b ≫ c = 0) (hcd : c ≫ d = 0)
    (h₁ : (ShortComplex.mk a b hab).Exact) (h₂ : (ShortComplex.mk b c hbc).Exact)
    (h₃ : (ShortComplex.mk c d hcd).Exact) (hA : IsFiniteLocallyConstant A)
    (hB : IsFiniteLocallyConstant B) (hD : IsFiniteLocallyConstant D)
    (hE : IsFiniteLocallyConstant E) : IsFiniteLocallyConstant C :=
  isFiniteLocallyConstant_extension _ (shortExact_coker_ker a b c d hab hbc hcd h₁ h₂ h₃)
    (isFiniteLocallyConstant_cokernel a hA hB) (isFiniteLocallyConstant_kernel d hD hE)

end Lcc

section N24

variable {Xb V D : Scheme.{u}} (f : Xb ⟶ V) (i : D ⟶ Xb)

/-- All higher direct images `R^q f_* F` are finite locally constant. -/
def RqLcc (F : SmallEtaleAbelianSheaf Xb) : Prop :=
  ∀ q, IsFiniteLocallyConstant ((higherDirectImage f q).obj F)

variable [IsFinite i] [IsFinite (i ≫ f)] [AlgebraicGeometry.Etale (i ≫ f)]

lemma mono_higherDirectImage_zero_map {G G' : SmallEtaleAbelianSheaf Xb} (φ : G ⟶ G') [Mono φ] :
    Mono ((higherDirectImage f 0).map φ) := by
  have : (smallEtalePushforward f).IsRightAdjoint :=
    (smallEtalePullbackPushforwardAdjunction f).isRightAdjoint
  have e := NatIso.naturality_2 (higherDirectImageZeroIso f) φ
  rw [← e]
  infer_instance

end N24

section N24Main

variable {Xb V D : Scheme.{u}} (f : Xb ⟶ V) (i : D ⟶ Xb) [IsClosedImmersion i]
  [IsFinite (i ≫ f)] [AlgebraicGeometry.Etale (i ≫ f)]

/-- `j_! M ≅` the first term of the excision sequence of the constant sheaf `M`. -/
def shriekConstIso (M : Ab.{u + 1}) :
    (shriek (jCompl i)).obj (const _ M) ≅ (excisionComplex i (const Xb M)).X₁ :=
  (shriek (jCompl i)).mapIso
    ((restrIsoPullback (jCompl i)).app (const Xb M) ≪≫ constIso (jCompl i) M).symm

end N24Main

end WeilConjectures.P1Proper.JShriek


