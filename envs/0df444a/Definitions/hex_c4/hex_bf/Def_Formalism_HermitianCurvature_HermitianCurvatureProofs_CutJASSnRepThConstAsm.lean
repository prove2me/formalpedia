-- Prove2me | Definitions.hex_c4.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConstAsm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConstAsm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:48:28.703597+00:00
-- url     : https://prove2.me/theorems/c4bfb439-6ba6-50be-9249-473ef14ec8d9
-- title:
--   Cut JASSn Rep Th Const Asm
-- statement:
--   Definitions and structural lemmas for Cut JASSn Rep Th Const Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThConstAsm.lean

import Definitions.hex_b7.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC
noncomputable section
section hs
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end hs
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC


