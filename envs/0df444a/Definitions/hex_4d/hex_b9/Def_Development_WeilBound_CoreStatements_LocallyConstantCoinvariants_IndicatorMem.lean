-- Prove2me | Definitions.hex_4d.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_IndicatorMem
-- name    : Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_IndicatorMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:56.712791+00:00
-- url     : https://prove2.me/theorems/4db9b47e-fe7b-5ef9-af85-af985afcffcd
-- title:
--   Indicator Mem
-- statement:
--   Definitions and structural lemmas for Indicator Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/IndicatorMem.lean

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_20.hex_91.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsNhdsInvariant
import Definitions.hex_b0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PureEqPureA
import Definitions.hex_70.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdeleCongruenceUnitCriterion
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.KCo
open Filter Topology NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.Ar.RT.Move
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
def ballAt (M : ℕ) (c : κ → Af F) (v : Pl F) : Set (κ → Fv F v) :=
  {z | ∀ i, Valued.v (z i - evalV F v (c i)) ≤ v.intValuation (M : 𝓞 F)}
def box (M : ℕ) (c : κ → Af F) (y : κ → Af F) : ℂ := ∏ᶠ v, (ballAt M c v).indicator (1 : (κ → Fv F v) → ℂ) fun i => evalV F v (y i)
def Near (M : ℕ) (c y : κ → Af F) : Prop := ∀ v i, Valued.v (evalV F v (y i) - evalV F v (c i)) ≤ v.intValuation (M : 𝓞 F)
end PositivityTheory.KCo


