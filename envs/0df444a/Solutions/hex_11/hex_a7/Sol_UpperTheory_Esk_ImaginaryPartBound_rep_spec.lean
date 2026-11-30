-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.rep_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:31:35.357532+00:00
-- url     : https://prove2.me/submissions/57c4f37f-bfd2-4cd7-9af1-8311706b9901

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.ImaginaryPartBound
theorem _root_.solution (ω : D.Om) : ((D.rep ω : Gf) : Gf ⧸ D.H) = ω := by
  unfold Dat.rep
  exact Quotient.out_eq ω
end UpperTheory.Esk.ImaginaryPartBound
