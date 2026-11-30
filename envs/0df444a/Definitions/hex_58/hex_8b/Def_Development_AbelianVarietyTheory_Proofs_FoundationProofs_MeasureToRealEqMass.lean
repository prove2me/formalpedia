-- Prove2me | Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T21:37:22.426867+00:00
-- url     : https://prove2.me/theorems/588b9578-68f3-5d61-8786-c716e5f74d4d
-- title:
--   Measure To Real Eq Mass
-- statement:
--   Definitions and structural lemmas for Measure To Real Eq Mass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasureToRealEqMass.lean

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Lev MeasureTheory NumberField Matrix
open Formalism.UG (bc inclE stabAt IsTotDef Jpq)
open Formalism.L2.DIV (UA UQ UR Cl Gam)
open scoped TensorProduct
namespace GlobalTheory.Mass.Levels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def toLev (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D))) :
    Subgroup (HA (Af D.host.F) D.sp.cm.sig V.gram) :=
  (K.subgroupOf (UA D.sp.cm V.gram)).comap
    (swapPts (Af D.host.F) D.sp.cm.sig V.gram : HA (Af D.host.F) D.sp.cm.sig V.gram →* UA D.sp.cm V.gram)
variable (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D)))
variable {V K}
variable (V)
def latStab : Subgroup (HA (Af D.host.F) D.sp.cm.sig V.gram) :=
  GlobalTheory.Mem.Vol.StabGroup.stabGrp D.host.F D.sp.cm.sig V.gram (L0c D V)
def latLev : Subgroup (GL (Fin V.rank) (EAf D)) :=
  ((latStab V).map (swapPts (Af D.host.F) D.sp.cm.sig V.gram :
    HA (Af D.host.F) D.sp.cm.sig V.gram →* UA D.sp.cm V.gram)).map (UA D.sp.cm V.gram).subtype
end GlobalTheory.Mass.Levels


