-- Prove2me | Definitions.hex_7b.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpreadRead
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpreadRead
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:14:55.668321+00:00
-- url     : https://prove2.me/theorems/7be1b26b-ba50-5ea2-9e63-610d26839a15
-- title:
--   PLift Spread Read
-- statement:
--   Definitions and structural lemmas for PLift Spread Read, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean

import Mathlib
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_71.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GenRead
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
theorem aeval_eq_eval_mConeMap (f : MRing ι) :
    aeval y f = MvPolynomial.eval (fun _ : K => (1 : Ω)) (mConeMap y f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [mConeMap]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp [mConeMap]
theorem genIdeal_le_ker : KH.genIdeal y ≤ RingHom.ker (aeval y : MRingOver ℚ ι →ₐ[ℚ] Ω) := by
  rw [KH.genIdeal, Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, RingHom.mem_ker]
  have h0 : mConeMap y f = 0 := RingHom.mem_ker.mp hf
  rw [← algebraMap_int_eq]
  erw [MvPolynomial.aeval_map_algebraMap]
  rw [aeval_eq_eval_mConeMap, h0, map_zero]
def evQ : (MRingOver ℚ ι ⧸ KH.genIdeal y) →ₐ[ℚ] Ω :=
  Ideal.Quotient.liftₐ (KH.genIdeal y) (aeval y) fun _ hf => genIdeal_le_ker y hf
theorem evQ_mk (f : MRingOver ℚ ι) : evQ y (Ideal.Quotient.mk _ f) = aeval y f := rfl
theorem evQ_smul (t : MRingOver ℚ ι) (m : MRingOver ℚ ι ⧸ KH.genIdeal y) :
    evQ y (t • m) = aeval y t * evQ y m := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective m
  rw [show t • Ideal.Quotient.mk (KH.genIdeal y) f = Ideal.Quotient.mk (KH.genIdeal y) (t * f) from rfl,
    evQ_mk, evQ_mk, map_mul]
open Classical in

def evL (T : Submonoid (MRingOver ℚ ι)) (x : LocalizedModule T (MRingOver ℚ ι ⧸ KH.genIdeal y)) : Ω :=
  if h : ∀ t ∈ T, aeval y t ≠ 0 then
    x.liftOn (fun p => evQ y p.1 / aeval y (p.2 : MRingOver ℚ ι)) (by
      rintro ⟨m, s⟩ ⟨m', s'⟩ ⟨u, hu⟩
      have h1 := congrArg (evQ y) hu
      simp only [Submonoid.smul_def, evQ_smul] at h1
      have hu0 := h u u.2
      have hs := h s s.2
      have hs' := h s' s'.2
      show evQ y m / aeval y (s : MRingOver ℚ ι) = evQ y m' / aeval y (s' : MRingOver ℚ ι)
      rw [div_eq_div_iff hs hs']
      have h2 := mul_left_cancel₀ hu0 h1
      linear_combination h2)
  else 0
variable {y}
theorem evL_mk {T : Submonoid (MRingOver ℚ ι)} (hT : ∀ t ∈ T, aeval y t ≠ 0)
    (m : MRingOver ℚ ι ⧸ KH.genIdeal y) (t : T) :
    evL y T (LocalizedModule.mk m t) = evQ y m / aeval y (t : MRingOver ℚ ι) := by
  rw [evL, dif_pos hT, LocalizedModule.liftOn_mk]
def evLHom {T : Submonoid (MRingOver ℚ ι)} (hT : ∀ t ∈ T, aeval y t ≠ 0) :
    LocalizedModule T (MRingOver ℚ ι ⧸ KH.genIdeal y) →+* Ω where
  toFun := evL y T
  map_one' := by
    rw [OreLocalization.one_def]
    erw [evL_mk hT]
    simp
  map_mul' x x' := by
    induction x using LocalizedModule.induction_on with
    | h m s =>
    induction x' using LocalizedModule.induction_on with
    | h m' s' =>
    rw [LocalizedModule.mk_mul_mk, evL_mk hT, evL_mk hT, evL_mk hT]
    simp only [Submonoid.coe_mul, map_mul]
    field_simp [hT s s.2, hT s' s'.2]
  map_zero' := by
    rw [← LocalizedModule.zero_mk 1, evL_mk hT]
    simp
  map_add' x x' := by
    induction x using LocalizedModule.induction_on with
    | h m s =>
    induction x' using LocalizedModule.induction_on with
    | h m' s' =>
    rw [LocalizedModule.mk_add_mk, evL_mk hT, evL_mk hT, evL_mk hT]
    simp only [Submonoid.coe_mul, map_add, Submonoid.smul_def, evQ_smul, map_mul]
    field_simp [hT s s.2, hT s' s'.2]
def chartCell (c : ∀ k, ι k) : KH.Cell K ι 0 :=
  ⟨fun k => {c k}, fun _ => Finset.singleton_nonempty _, by simp⟩
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
variable (y) in

def val (z : KH.CechC ℚ ι (MRingOver ℚ ι ⧸ KH.genIdeal y) 0) (J : KH.Cell K ι 0) : Ω :=
  evL y (KH.cellMon ℚ J.1) (z J)
end GenRead
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


