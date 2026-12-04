-- Prove2me | Definitions.hex_2f.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMSLeaf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMSLeaf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:16:57.313908+00:00
-- url     : https://prove2.me/theorems/2f6c6fb0-af55-5c0a-b353-8b5558cd65e9
-- title:
--   Carrier Energy MSLeaf
-- statement:
--   Definitions and structural lemmas for Carrier Energy MSLeaf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyMSLeaf.lean

import Mathlib
import Definitions.hex_ef.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S IsDedekindDomain Function
namespace Formalism.L2.SG.Pf.Carrier.EnergyMS
open Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def StepGSplit : Prop := ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D), GSplitX X
def TypCount : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (i : Fin 2),
    (Finset.univ.filter (fun p : TypX X => gAt X p.1 = D.host.g i)).card = D.R.f
def DiscEF : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D),
    |((NumberField.discr X.B.I.E : ℤ) : ℝ)| = |((NumberField.discr X.B.I.F : ℤ) : ℝ)| ^ 2
def DegE : Prop := ∀ (D : D7), Module.finrank ℚ D.host.E = 2 * D.R.f
end Formalism.L2.SG.Pf.Carrier.EnergyMS


