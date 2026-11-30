-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.Comp_piV_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:14:18.908033+00:00
-- url     : https://prove2.me/submissions/dde66802-79d4-4993-9da8-662a07e9b3db

import Mathlib
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (v : HeightOneSpectrum (𝓞 I.F)) (h : HA (Af I.F) I.cm.sig I.J) :
    ((HA.mat (Fv I.F v) I.cm.sig I.J (piV I v h) : GL (Fin I.n) (Fv I.F v ⊗[I.F] I.E)) :
      Matrix (Fin I.n) (Fin I.n) (Fv I.F v ⊗[I.F] I.E)) =
    ((HA.mat (Af I.F) I.cm.sig I.J h : GL (Fin I.n) (Af I.F ⊗[I.F] I.E)) :
      Matrix (Fin I.n) (Fin I.n) (Af I.F ⊗[I.F] I.E)).map (tensMap (E := I.E) (evalV I.F v)) := rfl
end PI.MassDataKppVolLemmas
