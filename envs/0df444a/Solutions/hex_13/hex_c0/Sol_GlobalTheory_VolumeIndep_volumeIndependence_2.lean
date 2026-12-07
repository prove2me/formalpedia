-- Prove2me | solution 2 for GlobalTheory.VolumeIndep.volumeIndependence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:15:23.758604+00:00
-- url     : https://prove2.me/submissions/168f9031-c973-49f4-8234-bd2a12620787

import Mathlib
import Definitions.hex_5a.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureLatticeIndependence
import Definitions.hex_2a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightInvariantOfFiniteCovolume
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsVolumeTransportOfLatticeIsometry
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_87.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFundamentalDomainMap
import Theorems.hex_f3.hex_52.Thm_GlobalTheory_VolumeIndep_latticeIndependence
import Theorems.hex_38.hex_85.Thm_GlobalTheory_VolumeIndep_isometryTransport
import Theorems.hex_f5.hex_ed.Thm_GlobalTheory_VolumeIndep_volumeInvariance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolumeIndep
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open GlobalTheory.VolTransport GlobalTheory.IndefiniteRowSideFullHecke.SignatureLatticeIndependence
open scoped TensorProduct Matrix ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.VolumeIndep
theorem _root_.solution (D : D7) : VolumeIndependence D :=
  ⟨latticeIndependence D, isometryTransport D, volumeInvariance D⟩
end GlobalTheory.VolumeIndep
