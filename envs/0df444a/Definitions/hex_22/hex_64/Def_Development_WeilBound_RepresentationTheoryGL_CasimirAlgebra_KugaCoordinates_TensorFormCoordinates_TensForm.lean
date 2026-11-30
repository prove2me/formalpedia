-- Prove2me | Definitions.hex_22.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_TensorFormCoordinates_TensForm
-- name    : Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_TensorFormCoordinates_TensForm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:27:43.688307+00:00
-- url     : https://prove2.me/theorems/2264bd5d-0f6e-5125-b389-eab0a630185f
-- title:
--   Tens Form
-- statement:
--   Definitions and structural lemmas for Tens Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/TensorFormCoordinates/TensForm.lean

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct MatrixOrder ComplexOrder
open Matrix
namespace PositivityTheory.Rg.Cz.J
section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {d : ℕ}
noncomputable abbrev ec (d : ℕ) : V ⊗[ℂ] (Fin d → ℂ) →ₗ[ℂ] (Fin d → V) :=
  TensorProduct.piScalarRightHom ℂ ℂ V (Fin d)
end
end PositivityTheory.Rg.Cz.J


