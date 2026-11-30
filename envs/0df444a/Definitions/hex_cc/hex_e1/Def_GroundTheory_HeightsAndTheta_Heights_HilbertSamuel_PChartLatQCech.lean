-- Prove2me | Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:25:18.251288+00:00
-- url     : https://prove2.me/theorems/cce11320-4349-5bb9-b969-8d59a7eb7442
-- title:
--   PChart Lat QCech
-- statement:
--   Definitions and structural lemmas for PChart Lat QCech, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_48.hex_69.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_smul
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_99.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_aeval_eq_eval_mConeMap_09679deb91e9
import Theorems.hex_d3.hex_04.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_smul_quot_7cd1a7644ca1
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def cmq (c : ∀ k, ι k) (e : K → ℕ) : MRingOver ℚ ι :=
  MvPolynomial.map (Int.castRingHom ℚ) (cmon c e)
section Eval
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}
theorem aeval_eq_zero_of_memQ {f : MRingOver ℚ ι} (hf : f ∈ idealOver y ℚ) : aeval y f = 0 := by
  have h : idealOver y ℚ ≤ RingHom.ker (aeval y : MRingOver ℚ ι →ₐ[ℚ] Ω) := by
    refine Ideal.map_le_iff_le_comap.mpr fun g hg => ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap,
      aeval_eq_eval_mConeMap y g, RingHom.mem_ker.mp hg, map_zero]
  exact RingHom.mem_ker.mp (h hf)
variable (y) in

def evQ : (MRingOver ℚ ι ⧸ idealOver y ℚ) →ₐ[ℚ] Ω :=
  Ideal.Quotient.liftₐ (idealOver y ℚ) (aeval y) fun _ ha => aeval_eq_zero_of_memQ ha
theorem evQ_mk (p : MRingOver ℚ ι) : evQ y (Ideal.Quotient.mk _ p) = aeval y p := rfl
theorem evQ_smul (r : MRingOver ℚ ι) (m : MRingOver ℚ ι ⧸ idealOver y ℚ) :
    evQ y (r • m) = aeval y r * evQ y m := by
  rw [smul_quot, map_mul, evQ_mk]
variable (y) in
open Classical in

def val (T : Submonoid (MRingOver ℚ ι)) (x : LocalizedModule T (MRingOver ℚ ι ⧸ idealOver y ℚ)) : Ω :=
  if hT : ∀ t ∈ T, aeval y t ≠ 0 then
    x.liftOn (fun p => evQ y p.1 / aeval y (p.2 : MRingOver ℚ ι)) (by
      rintro ⟨m, s⟩ ⟨m', s'⟩ ⟨u, hu⟩
      have h := congrArg (evQ y) hu
      simp only [Submonoid.smul_def, evQ_smul] at h
      have hu0 := hT _ u.2
      have hs := hT _ s.2
      have hs' := hT _ s'.2
      dsimp only
      rw [div_eq_div_iff hs hs']
      have h' := mul_left_cancel₀ hu0 h
      linear_combination h')
  else 0
theorem val_mk {T : Submonoid (MRingOver ℚ ι)} (hT : ∀ t ∈ T, aeval y t ≠ 0) (m : MRingOver ℚ ι ⧸ idealOver y ℚ)
    (t : T) : val y T (LocalizedModule.mk m t) = evQ y m / aeval y (t : MRingOver ℚ ι) := by
  rw [val, dif_pos hT]
  rfl
theorem val_add (T : Submonoid (MRingOver ℚ ι)) (x x' : LocalizedModule T (MRingOver ℚ ι ⧸ idealOver y ℚ)) :
    val y T (x + x') = val y T x + val y T x' := by
  by_cases hT : ∀ t ∈ T, aeval y t ≠ 0
  · induction x using LocalizedModule.induction_on with
    | h m s =>
      induction x' using LocalizedModule.induction_on with
      | h m' s' =>
        rw [LocalizedModule.mk_add_mk, val_mk hT, val_mk hT, val_mk hT]
        simp only [Submonoid.coe_mul, map_add, Submonoid.smul_def, evQ_smul, map_mul]
        have hs := hT _ s.2
        have hs' := hT _ s'.2
        field_simp
  · simp only [val, dif_neg hT, add_zero]
theorem val_smul (T : Submonoid (MRingOver ℚ ι)) (r : ℚ)
    (x : LocalizedModule T (MRingOver ℚ ι ⧸ idealOver y ℚ)) : val y T (r • x) = r • val y T x := by
  by_cases hT : ∀ t ∈ T, aeval y t ≠ 0
  · induction x using LocalizedModule.induction_on with
    | h m s =>
      rw [LocalizedModule.smul'_mk, val_mk hT, val_mk hT, map_smul, smul_div_assoc]
  · simp only [val, dif_neg hT, smul_zero]
variable (y) in

def valL (T : Submonoid (MRingOver ℚ ι)) : LocalizedModule T (MRingOver ℚ ι ⧸ idealOver y ℚ) →ₗ[ℚ] Ω where
  toFun := val y T
  map_add' := val_add T
  map_smul' := fun r x => val_smul T r x
end Eval
section Chart
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}
end Chart
section Cocycle
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}
variable {v : KH.CechC ℚ ι (MRingOver ℚ ι ⧸ idealOver y ℚ) 0}
end Cocycle
end ChartLatQCech
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


