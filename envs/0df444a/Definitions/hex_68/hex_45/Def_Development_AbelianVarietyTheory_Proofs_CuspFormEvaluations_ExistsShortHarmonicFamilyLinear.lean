-- Prove2me | Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:31:02.504048+00:00
-- url     : https://prove2.me/theorems/6845c8fb-6d7f-4e5b-838d-a1bc57bf8b7d
-- title:
--   Exists Short Harmonic Family Linear
-- statement:
--   Definitions and structural lemmas for Exists Short Harmonic Family Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsShortHarmonicFamilyLinear.lean

import Mathlib
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TraceHermNondegenerate
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SpanGridPerpVecEqOrbitSpanOfLe
import Definitions.hex_20.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L1NormRowBlockLeadingMinorProductLe
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_ce.hex_a5.Thm_GlobalTheory_Harm_herm_one_eq_sum
import Theorems.hex_ad.hex_b4.Thm_GlobalTheory_TraceDualMin_cc_cc
import Theorems.hex_6b.hex_01.Thm_GlobalTheory_TraceDualMin_herm_smul_left
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.pairingMatrix_apply


set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.TB (perpVec)
namespace GlobalTheory.Harm
open GlobalTheory.MvPoly GlobalTheory.GridSize
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (E n) in

noncomputable def conjVec : (Fin n → E) →ₛₗ[((IsCMField.ringOfIntegersComplexConj E).toRingEquiv :
    𝓞 E →+* 𝓞 E)] (Fin n → E) where
  toFun v k := cc (v k)
  map_add' v w := funext fun k => map_add (IsCMField.complexConj E) (v k) (w k)
  map_smul' a v := funext fun k => map_mul (IsCMField.complexConj E) (a : E) (v k)
@[simp] theorem conjVec_apply (v : Fin n → E) (k : Fin n) : conjVec E n v k = cc (v k) := rfl
open NumberField in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} in

@[simp] theorem _root_.GlobalTheory.Harm.conjVec_conjVec (v : Fin n → E) :
    _root_.GlobalTheory.Harm.conjVec E n (_root_.GlobalTheory.Harm.conjVec E n v) = v := by
  funext k
  exact _root_.GlobalTheory.TraceDualMin.cc_cc (v k)
noncomputable def conjLattice (Λ : Submodule (𝓞 E) (Fin n → E)) : Submodule (𝓞 E) (Fin n → E) :=
  Λ.map (conjVec E n)
variable {Λ : Submodule (𝓞 E) (Fin n → E)}
open NumberField in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} in
variable {Λ : Submodule (𝓞 E) (Fin n → E)} in

theorem _root_.GlobalTheory.Harm.mem_conjLattice {v : Fin n → E} :
    v ∈ _root_.GlobalTheory.Harm.conjLattice Λ ↔ _root_.GlobalTheory.Harm.conjVec E n v ∈ Λ := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [_root_.GlobalTheory.Harm.conjVec_conjVec]
    exact hw
  · intro hv
    exact ⟨_, hv, _root_.GlobalTheory.Harm.conjVec_conjVec v⟩
@[simp] theorem conjLattice_conjLattice : conjLattice (conjLattice Λ) = Λ := by
  ext v; rw [mem_conjLattice, mem_conjLattice, conjVec_conjVec]
variable (E n) in

noncomputable def hermPairing : (Fin n → E) →ₗ[E] ((Fin n → E) → E) where
  toFun x y := herm 1 x y
  map_add' x x' := funext fun y => by simp [herm_one_eq_sum, add_mul, Finset.sum_add_distrib]
  map_smul' r x := funext fun y => TraceDualMin.herm_smul_left r x y
end GlobalTheory.Harm


