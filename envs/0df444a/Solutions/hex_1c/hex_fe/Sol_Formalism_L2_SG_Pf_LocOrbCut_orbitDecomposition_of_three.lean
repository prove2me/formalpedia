-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbCut.orbitDecomposition_of_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:54:18.545528+00:00
-- url     : https://prove2.me/submissions/37be966f-8172-4769-8003-6481b015fd9c

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Theorems.hex_b9.hex_5b.Thm_Formalism_L2_SG_Pf_LocOrbCut_orbCut_of
import Theorems.hex_05.hex_2f.Thm_Formalism_L2_SG_Pf_LocOrbCut_orbFin_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable [IsTopologicalRing E]
namespace Formalism.L2.SG.Pf.LocOrbCut
theorem _root_.solution (M : Loc.Model F E) (hOK : M.OK) {m : ℕ} (a : Loc.Pt E (m + 1)) (c : M.Cls m)
    (hW : OrbitMeasureCosetCount M a) (hR : IntegralOrbitOfCoset M a) (hV : IntegrandConstantOnOrbit M a c) : OrbCut M a c :=
  orbCut_of M a c (orbFin_of M hOK a c hW hR hV)
end Formalism.L2.SG.Pf.LocOrbCut
