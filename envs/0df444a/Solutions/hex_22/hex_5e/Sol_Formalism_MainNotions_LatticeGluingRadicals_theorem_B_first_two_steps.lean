-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.theorem_B_first_two_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:37.913012+00:00
-- url     : https://prove2.me/submissions/0801ec31-4cd3-4112-a104-a66d25fdc07e

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_31.hex_b5.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_step1
import Theorems.hex_ca.hex_55.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_step2_congr
import Theorems.hex_b6.hex_ea.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_termHyp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (D : D7) (hGl : Formalism.MainNotions.S.UnitaryVolumeMass.stGlue D) (hA3 : Formalism.MainNotions.S.UnitaryVolumeMass.DefiniteRankOneAllWords D) :
    TheoremBFirstTwoSteps D := by
  intro u T' Λ F F' F'' β hF hPr hT' hT'' hp hs hG' hG'' a b c d G1
  have H' := d_termHyp hGl hF hT' hG'
  have H'' := d_termHyp hGl hF hT'' hG''
  have h3 := hA3 u T' Λ F F' F'' β hF hPr hT' hT'' hp hs
  refine ⟨d_step1 H' H'' hp h3.1 h3.2 G1, ?_⟩
  intro P hP hTP
  exact d_step2_congr H' H'' hp h3.1 h3.2 G1 (by have := hPr.2.1; omega)
    (by have := hPr.2.2.2.1; omega) hPr.2.2.2.2.2.2.2.1 P hP hTP
end Formalism.MainNotions.LatticeGluingRadicals
