-- Prove2me | solution 2 for GlobalTheory.Prism.ModelChange.ofAinf_comp_toAinf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:44:42.921903+00:00
-- url     : https://prove2.me/submissions/b60c8119-b31f-4bf6-b272-967ef088959d

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_03.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRealisationIndepAinfModel
import Theorems.hex_86.hex_b4.Thm_P2M_GlobalTheory_Prism_Hom_ext__fc72cc082215


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.Prism GlobalTheory.Prism.ModelChange
variable {l : ℕ} [Fact l.Prime] {K : FinExt l}
namespace GlobalTheory.Prism.ModelChange
theorem _root_.solution {P : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l} (H : IsAinf K P e) :
    (ofAinf H).comp (toAinf H) = Hom.id P :=
  Hom.ext' (RingHom.ext fun a => e.symm_apply_apply a)
end GlobalTheory.Prism.ModelChange
