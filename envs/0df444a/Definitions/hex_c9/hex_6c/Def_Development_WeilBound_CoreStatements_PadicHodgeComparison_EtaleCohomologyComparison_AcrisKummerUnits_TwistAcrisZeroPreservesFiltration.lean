-- Prove2me | Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T20:04:30.717087+00:00
-- url     : https://prove2.me/theorems/c96c41e4-f5ab-53ee-8bd4-1af7e312d24f
-- title:
--   Twist Acris Zero Preserves Filtration
-- statement:
--   Definitions and structural lemmas for Twist Acris Zero Preserves Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/TwistAcrisZeroPreservesFiltration.lean

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Theorems.hex_0f.hex_68.Thm_CrystallineSemistableComparison_RL_base_ex
import Theorems.hex_34.hex_10.Thm_CrystallineSemistableComparison_RL_cont_ex
import Theorems.hex_7a.hex_53.Thm_CrystallineSemistableComparison_RL_pd_ex
import Theorems.hex_c0.hex_71.Thm_CrystallineSemistableComparison_RL_theta_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (l) in

def base : PAlg l where
  A := Ob l
  s := RingHom.id _
  perf := inferInstance
  compl := RL.base_ex.1
  tf := RL.base_ex.2
variable (A : PAlg l)
def fromBase : base l ⟶ A := ⟨A.s, rfl⟩
def pdFil (n : ℕ) : DividedPowers (A.Fil n 1) := (RL.pd_ex A n).1.choose
def pdPFil (n : ℕ) : DividedPowers (A.PFil n) := (RL.pd_ex A n).2.choose
def thetaN (n : ℕ) : A.Acr n →+* A.Un n := (RL.theta_ex A n).choose
variable {A} {B : PAlg l}
variable (A)
def baseTw (σ : Gal(PadicAlgCl l/K)) : base l ⟶ tw σ (base l) := (tw σ (base l)).fromBase
def galBase (σ : Gal(PadicAlgCl l/K)) (n : ℕ) : (base l).Acr n →+* (base l).Acr n :=
  (twAcr σ (base l) n).comp (mapAcr (baseTw σ) n)
def cont (Γ : Type) [TopologicalSpace Γ] : PAlg l where
  A := A.contR Γ
  s := (A.contC Γ).comp A.s
  perf := (RL.cont_ex A Γ).1
  compl := (RL.cont_ex A Γ).2.1
  tf := (RL.cont_ex A Γ).2.2.1
def toCont (Γ : Type) [TopologicalSpace Γ] : A ⟶ A.cont Γ := ⟨A.contC Γ, rfl⟩
def evCont {Γ : Type} [TopologicalSpace Γ] (γ : Γ) : A.cont Γ ⟶ A :=
  ⟨(Pi.evalRingHom (fun _ => A.A) γ).comp (A.contR Γ).subtype, rfl⟩
end CrystallineSemistableComparison.PAlg


