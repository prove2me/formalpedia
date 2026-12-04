-- Prove2me | Definitions.hex_6c.hex_23.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ExistsEpsPeriodTUnit
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ExistsEpsPeriodTUnit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:44:27.306888+00:00
-- url     : https://prove2.me/theorems/6c23e7b1-f718-5a46-b62e-5e059cecc144
-- title:
--   Exists Eps Period TUnit
-- statement:
--   Definitions and structural lemmas for Exists Eps Period TUnit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/ExistsEpsPeriodTUnit.lean

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_c6.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaPeriod
import Theorems.hex_11.hex_a0.Thm_GroundTheory_PAdicHodge_AInf_isUnit_teichmuller_of_untilt_eq_one
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge Formalism.Per6 DeRhamPotentiallySemistable.DRPst
namespace CrystallineSemistableComparison.GlueBE
variable (l : ℕ) [Fact l.Prime]
theorem isUnit_epsilon : IsUnit (epsilon l : Ob l) := by
  have h := (AInf.isUnit_teichmuller_of_untilt_eq_one (K := ℂ_[l]) (p := l) (untilt_epsilon (p := l))).map
    (WittVector.constantCoeff (p := l) (R := Ob l))
  rwa [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at h
def eU (k : ℕ) : (Ob l)ˣ :=
  (Units.map ((frobeniusEquiv (Ob l) l).symm : Ob l →+* Ob l).toMonoidHom)^[k] (isUnit_epsilon l).unit
theorem eU_succ (k : ℕ) : eU l (k + 1) = Units.map ((frobeniusEquiv (Ob l) l).symm : Ob l →+* Ob l).toMonoidHom (eU l k) := by
  rw [eU, Function.iterate_succ_apply']
  rfl
theorem eU_zero : (eU l 0 : Ob l) = epsilon l := rfl
theorem eU_one : (eU l 1 : Ob l) = (frobeniusEquiv (Ob l) l).symm (epsilon l) := rfl
def eps : B.Eps l where
  e := eU l
  succ k := by
    ext
    rw [eU_succ, Units.val_pow_eq_pow_val, Units.coe_map]
    exact (frobenius_apply_frobeniusEquiv_symm (Ob l) l _)
  one := by
    rw [eU_zero, WittVector.fontaineTheta_teichmuller]
    exact untilt_epsilon
  prim := by
    rw [eU_one, WittVector.fontaineTheta_teichmuller]
    exact untilt_frobeniusEquiv_symm_epsilon_ne_one
end CrystallineSemistableComparison.GlueBE


