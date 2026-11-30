-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PTieB.mrel_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:14:19.446487+00:00
-- url     : https://prove2.me/submissions/7a5d993e-2792-4a49-8bfc-6f1295652219

import Definitions.hex_57.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevTransportHer
import Definitions.hex_78.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SiteTransport
import Theorems.hex_b4.hex_7b.Thm_Formalism_FourierDecayAlt_P_PTieB_rel_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PTieB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBH
variable {V V' V'' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V'']
  [Module ℂ V''] {T : V →ₗ[ℂ] V'} {T' : V' →ₗ[ℂ] V''}
namespace Formalism.FourierDecayAlt.P.PTieB
theorem _root_.solution {M : Matrix (Fin 2) (Fin 2) (Pr V)} {M' : Matrix (Fin 2) (Fin 2) (Pr V')}
    {M'' : Matrix (Fin 2) (Fin 2) (Pr V'')} (h : MRel T M M') (h' : MRel T' M' M'') : MRel (T' ∘ₗ T) M M'' :=
  fun a b => rel_comp (h a b) (h' a b)
end Formalism.FourierDecayAlt.P.PTieB
