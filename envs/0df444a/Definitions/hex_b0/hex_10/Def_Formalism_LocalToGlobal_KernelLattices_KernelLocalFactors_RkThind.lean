-- Prove2me | Definitions.hex_b0.hex_10.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkThind
-- name    : Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkThind
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:38:31.526962+00:00
-- url     : https://prove2.me/theorems/b010c25a-c078-587d-8cbc-5955035134b7
-- title:
--   Rk Thind
-- statement:
--   Definitions and structural lemmas for Rk Thind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RkThind.lean

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H
section Lift
variable {X : Fields} (A : Amb X) {a b : ℕ} (S : Finset (HeightOneSpectrum (𝓞 X.E)))
  (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))
end Lift
end Formalism.L2.Ker


