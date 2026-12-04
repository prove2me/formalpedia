-- Prove2me | Definitions.hex_2a.hex_2a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_NormLtOneOfMemMax
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_NormLtOneOfMemMax
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:07:03.70588+00:00
-- url     : https://prove2.me/theorems/2a2abe71-82f9-5a6d-95c0-9c30ef64881d
-- title:
--   Norm Lt One Of Mem Max
-- statement:
--   Definitions and structural lemmas for Norm Lt One Of Mem Max, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TiltSectionUnits/NormLtOneOfMemMax.lean

import Mathlib
import Definitions.hex_6f.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_09.hex_5b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_ResAbs
import Theorems.hex_e8.hex_55.Thm_CrystallineSemistableComparison_OK_eq
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
theorem norm_algebraMap_Zl (z : ℤ_[l]) : ‖((algebraMap ℤ_[l] K z : K) : PadicAlgCl l)‖ = ‖z‖ := by
  have h : ((algebraMap ℤ_[l] K z : K) : PadicAlgCl l) = algebraMap ℚ_[l] (PadicAlgCl l) (z : ℚ_[l]) := rfl
  rw [h, PadicAlgCl.norm_extends, PadicInt.norm_def]
def zToOK : ℤ_[l] →+* OK l K :=
  (algebraMap ℤ_[l] K).codRestrict (OK l K) fun z => (mem_OK _).2 (by
    rw [norm_algebraMap_Zl]; exact PadicInt.norm_le_one z)
abbrev algZ : Algebra ℤ_[l] (OK l K) := (zToOK (K := K)).toAlgebra
attribute [local instance] algZ
theorem towZ : IsScalarTower ℤ_[l] (OK l K) K := by
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl
attribute [local instance] towZ
theorem closZ : IsIntegralClosure (OK l K) ℤ_[l] K := by
  have key : ∀ x : K, x ∈ OK l K ↔ IsIntegral ℤ_[l] x := fun x => by
    rw [OK_eq, Subalgebra.mem_toSubring, mem_integralClosure_iff]
  refine ⟨Subtype.coe_injective, fun {x} => ⟨fun hx => ⟨⟨x, (key x).2 hx⟩, rfl⟩, ?_⟩⟩
  rintro ⟨y, rfl⟩
  exact (key y).1 y.2
attribute [local instance] closZ
theorem norm_zToOK (z : ℤ_[l]) : ‖(((algebraMap ℤ_[l] (OK l K) z : OK l K) : K) : PadicAlgCl l)‖ = ‖z‖ := by
  exact norm_algebraMap_Zl z
variable [FiniteDimensional ℚ_[l] K]
theorem locZ : IsLocalHom (algebraMap ℤ_[l] (OK l K)) := by
  exact ⟨fun z hz => PadicInt.isUnit_iff.2 ((norm_zToOK z).symm.trans ((isUnit_OK_iff _).1 hz))⟩
attribute [local instance] locZ
theorem finZ : Module.Finite ℤ_[l] (OK l K) := by
  exact IsIntegralClosure.finite ℤ_[l] ℚ_[l] K (OK l K)
attribute [local instance] finZ
theorem finite_res : Finite (IsLocalRing.ResidueField (OK l K)) := by
  have : Finite (IsLocalRing.ResidueField ℤ_[l]) := Finite.of_equiv _ PadicInt.residueField.symm.toEquiv
  exact Module.finite_of_finite (IsLocalRing.ResidueField ℤ_[l])
theorem l_mem_max : ((l : ℕ) : OK l K) ∈ IsLocalRing.maximalIdeal (OK l K) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_OK_iff]
  have h : ((((l : ℕ) : OK l K) : K) : PadicAlgCl l) = algebraMap ℚ_[l] (PadicAlgCl l) (l : ℚ_[l]) := by
    simp
  rw [h, PadicAlgCl.norm_extends, Padic.norm_p]
  have h1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  exact (inv_lt_one_of_one_lt₀ h1).ne
instance charP_res : CharP (IsLocalRing.ResidueField (OK l K)) l :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).2 (by
    rw [← map_natCast (IsLocalRing.residue (OK l K)), IsLocalRing.residue_eq_zero_iff]
    exact l_mem_max)
instance perf_res : PerfectRing (IsLocalRing.ResidueField (OK l K)) l := by
  have := finite_res (l := l) (K := K)
  infer_instance
end CrystallineSemistableComparison


