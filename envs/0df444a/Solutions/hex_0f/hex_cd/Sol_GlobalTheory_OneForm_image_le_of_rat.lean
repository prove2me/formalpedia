-- Prove2me | solution 1 for GlobalTheory.OneForm.image_le_of_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:27:56.64502+00:00
-- url     : https://prove2.me/submissions/eec0ecef-f5f3-4540-ab4b-dab3ef031368

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Theorems.hex_a5.hex_d4.Thm_GlobalTheory_OneForm_iC_cpt
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
namespace GlobalTheory.OneForm
theorem _root_.solution (h2 : X.H2 cr b) (hr : X.RATmu cr b) (t : Bs.Tup) :
    ∀ y ∈ LinearMap.range (cr.toR X.zs b t), ∃ y₀ ∈ LinearMap.range (cr.toR X.zs b Bs.μ0),
      X.Θ Bs.μ0 (X.jR Bs.μ0 y₀) = X.Θ t (X.jR t y) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨_, ⟨(X.rowMat cr b t).mulVec x, rfl⟩, ?_⟩
  rw [← iC_cpt, ← iC_cpt, X.key_row cr b h2 hr]
end GlobalTheory.OneForm
