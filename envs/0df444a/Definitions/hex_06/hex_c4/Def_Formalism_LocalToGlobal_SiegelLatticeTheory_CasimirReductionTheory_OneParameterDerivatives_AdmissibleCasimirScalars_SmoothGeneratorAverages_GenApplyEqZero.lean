-- Prove2me | Definitions.hex_06.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_GenApplyEqZero
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_GenApplyEqZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:28:22.615878+00:00
-- url     : https://prove2.me/theorems/06c48e95-a7f0-5a86-bd7e-40e1e182c39c
-- title:
--   Gen Apply Eq Zero
-- statement:
--   Definitions and structural lemmas for Gen Apply Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/SmoothGeneratorAverages/GenApplyEqZero.lean

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
namespace TorusPowerExponential
variable {n : ℕ}
def cf (ε : Fin n → Bool) (p : Fin n × Fin n) : ℝ := wt p * sg ε p
def am {ε : Fin n → Bool} (g : UJ ε) (p : Fin n × Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  umat g * gen ε p * umat g⁻¹
def zc {ε : Fin n → Bool} (g : UJ ε) (p q : Fin n × Fin n) : ℝ :=
  -(cf ε q * (trace (am g p * gen ε q)).re)
section Ops
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
end Ops
end TorusPowerExponential
end Formalism.L2.SG.Pf.admitted


