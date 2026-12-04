-- Prove2me | solution 1 for GlobalTheory.RealWeilF.rhoBF_rhoBF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:36:41.819447+00:00
-- url     : https://prove2.me/submissions/dcabf92b-2053-445f-a28a-7efd23264ea1

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Theorems.hex_97.hex_b2.Thm_GlobalTheory_RealWeilF_heisOF_heisOF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix BoundedContinuousFunction
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix
open GlobalTheory GlobalTheory.RealWeilF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.RealWeil
variable (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E) (xi0 : E)
  (ψ : AddChar (AF F) ℂ)
variable {σ JS JT xi0 ψ}
namespace GlobalTheory.RealWeilF
theorem _root_.solution (hψ : IsCharAF F ψ) (w w' : WOF F E nS nT) (f : BBF σ JS JT xi0 ψ) :
    rhoBF σ JS JT xi0 ψ hψ w (rhoBF σ JS JT xi0 ψ hψ w' f) =
      ψ (symplOHF σ JS JT xi0 w w') • rhoBF σ JS JT xi0 ψ hψ (w + w') f :=
  QB_ext fun x => congrFun (heisOF_heisOF w w' f.1) x
end GlobalTheory.RealWeilF
