-- Prove2me | Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:01:05.042055+00:00
-- url     : https://prove2.me/theorems/72252d60-bac8-4679-a347-c136f97e73e3
-- title:
--   Kpp Red W
-- statement:
--   Definitions and structural lemmas for Kpp Red W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppRedW.lean

import Mathlib
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.KppRedW
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst)
abbrev sg : I.E ⊗[I.F] Af I.F →+* I.E ⊗[I.F] Af I.F := Formalism.UG.sigR I.cm.sig (Af I.F)
variable (w : HeightOneSpectrum (𝓞 I.E))
def Wq : Submodule (IntAf I.F I.E) (I.E ⊗[I.F] Af I.F) :=
  Submodule.span (IntAf I.F I.E) (iE I '' (w.asIdeal : Set (𝓞 I.E)))
variable {I w}
variable {p : ℕ}
def CongW (p : ℕ) (t : I.E ⊗[I.F] Af I.F) (m : ZMod p) : Prop :=
  ∃ c : ℤ, (c : ZMod p) = m ∧ t - (c : I.E ⊗[I.F] Af I.F) ∈ Wq I w
end Formalism.L2.SG.Pf.KppRedW


