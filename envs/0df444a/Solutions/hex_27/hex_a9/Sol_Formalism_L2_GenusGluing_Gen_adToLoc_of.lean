-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.adToLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:25:39.601745+00:00
-- url     : https://prove2.me/submissions/29a68b34-d6fd-4cde-8b9b-6a7edfd17efd

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_17.hex_f2.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_AsmOfMemComplF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution (hP : PointToGenus) : AdToLoc := by
  intro F E _ _ _ _ _ _ hc n hW hU _ N hN hUni
  obtain ⟨x, hx, rfl⟩ := hU N hN hUni
  exact hP F E hc n hW x hx
end Formalism.L2.GenusGluing.Gen
