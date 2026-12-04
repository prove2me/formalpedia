-- Prove2me | solution 1 for GlobalTheory.DefU.algForms.val_algRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:29:17.736505+00:00
-- url     : https://prove2.me/submissions/c5407dfc-fae2-430c-aaed-77921b3fdc2d

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.DefU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.DefU
namespace algForms
theorem _root_.solution {W : Wt E n} (f : algForms W) (k : finU E n) (g : UA E n) :
    algForms.val (algRep W k f) g = algForms.val f (g * k) := rfl
end algForms
end GlobalTheory.DefU
