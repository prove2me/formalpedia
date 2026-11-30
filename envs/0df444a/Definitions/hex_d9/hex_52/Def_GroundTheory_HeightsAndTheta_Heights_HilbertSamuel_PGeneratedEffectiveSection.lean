-- Prove2me | Definitions.hex_d9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedEffectiveSection
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedEffectiveSection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:25:42.200276+00:00
-- url     : https://prove2.me/theorems/d9520c7d-6825-5c8c-9b0d-fc6642e6d8f1
-- title:
--   PGenerated Effective Section
-- statement:
--   Definitions and structural lemmas for PGenerated Effective Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean

import Mathlib
import Definitions.hex_71.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedEffectiveSection
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_96.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_DivCycleEqZeroOfFormNotMem
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GeneratedEffectiveSection
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver F ι)}
theorem smul_quot (r : MRingOver F ι) (a : MRingOver F ι ⧸ V) : r • a = Ideal.Quotient.mk V r * a :=
  Algebra.smul_def r a
theorem cellMon_le_primeCompl {P : Ideal (MRingOver F ι)} [P.IsPrime] {I : ∀ k, Finset (ι k)}
    (h : ∀ k, ∀ j ∈ I k, (X ⟨k, j⟩ : MRingOver F ι) ∉ P) : KH.cellMon F I ≤ P.primeCompl := by
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨k, j, hj, rfl⟩
  exact h k j hj
section Frac
variable [V.IsPrime]
def toFrac (T : Submonoid (MRingOver F ι)) (hT : T ≤ V.primeCompl)
    (x : LocalizedModule T (MRingOver F ι ⧸ V)) : FractionRing (MRingOver F ι ⧸ V) :=
  x.liftOn (fun p => algebraMap _ (FractionRing (MRingOver F ι ⧸ V)) p.1 /
      algebraMap _ (FractionRing (MRingOver F ι ⧸ V)) (Ideal.Quotient.mk V (p.2 : MRingOver F ι))) (by
    rintro ⟨m, t⟩ ⟨m', t'⟩ ⟨u, hu⟩
    have nz : ∀ s : T, Ideal.Quotient.mk V (s : MRingOver F ι) ≠ 0 := fun s h =>
      hT s.2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have nz' : ∀ s : T, algebraMap (MRingOver F ι ⧸ V) (FractionRing (MRingOver F ι ⧸ V))
        (Ideal.Quotient.mk V (s : MRingOver F ι)) ≠ 0 := fun s =>
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nz s)
    simp only [Submonoid.smul_def, smul_quot] at hu
    have h := mul_left_cancel₀ (nz u) hu
    simp only
    rw [div_eq_div_iff (nz' t) (nz' t'), ← map_mul, ← map_mul, mul_comm m, h, mul_comm])
end Frac
def chart (c : ∀ k, ι k) : KH.Cell K ι 0 :=
  ⟨fun k => {c k}, fun k => Finset.singleton_nonempty _, by simp⟩
def pairCell (c : ∀ k, ι k) (k : K) (j : ι k) (hj : j ≠ c k) : KH.Cell K ι 1 :=
  ⟨Function.update (fun l => ({c l} : Finset (ι l))) k {c k, j}, fun l => by
      by_cases hl : l = k
      · subst hl
        simp
      · simp [Function.update_of_ne hl], by
      rw [Finset.sum_eq_single k]
      · simp [Finset.card_pair hj.symm]
      · intro l _ hl
        simp [Function.update_of_ne hl]
      · simp⟩
theorem chart_le {P : Ideal (MRingOver F ι)} [P.IsPrime] {c : ∀ k, ι k}
    (hc : ∀ l, (X ⟨l, c l⟩ : MRingOver F ι) ∉ P) : KH.cellMon F (chart c).1 ≤ P.primeCompl :=
  cellMon_le_primeCompl fun l j hj => by
    simp only [chart, Finset.mem_singleton] at hj
    subst hj
    exact hc l
section Chain
variable [V.IsPrime]
end Chain
end GeneratedEffectiveSection
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


