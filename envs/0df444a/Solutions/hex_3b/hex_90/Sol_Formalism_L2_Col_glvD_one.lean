-- Prove2me | solution 1 for Formalism.L2.Col.glvD_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:53:00.211726+00:00
-- url     : https://prove2.me/submissions/de9c2889-5ee5-4ae5-8379-26778134f5bc

import Definitions.hex_ff.hex_4d.Def_Formalism_LocalToGlobal_Columns_TiedGl
import Definitions.hex_49.hex_67.Def_Formalism_LocalToGlobal_Columns_TiedGlev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.UG.P Formalism.L2.DIV
open Formalism.L2.Forms (kv redM InJ)
variable {F : Type} [Field F] [NumberField F] (n : ℕ) [NeZero n] (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.Col
theorem _root_.solution : glvD n v 1 = 1 := by
  apply Units.ext
  show Matrix.diagonal _ = 1
  rw [← Matrix.diagonal_one]
  congr 1
  funext b
  unfold glvU
  split_ifs <;> rfl
end Formalism.L2.Col
