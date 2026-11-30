-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.theorem_B_of_lemma_two_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:45:15.589957+00:00
-- url     : https://prove2.me/submissions/7e85d56d-90b3-4dd4-96f1-546cf7b75d1a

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
import Theorems.hex_a7.hex_dc.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_thmB_of_gamma
import Theorems.hex_f8.hex_5b.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_gamma_exists
import Theorems.hex_b9.hex_3d.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_gS_pos
import Theorems.hex_a9.hex_cd.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_normals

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
variable {D : D7} {Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D} {T T' : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (D : D7) (h2 : VanishingOnXAndXPlusGluing.Conclusion2 D) (hA3 : VanishingOnXAndXPlusGluing.DefiniteRankOne D) (h12 : TheoremBFirstTwoSteps D) :
    VanishingOnXAndXPlusGluing.Conclusion4 D := by
  intro u T' Λ F F' F'' β hF hPr hT' hT'' hp hs hG' hG''
  have h2' := h2 u T' Λ F F' hF hPr hT'
  have h2'' := h2 u T' Λ F F'' hF hPr hT''
  have hN := d_normals hF hT'' hp (hA3 u T' Λ F F' F'' β hF hPr hT' hT'' hp hs)
  obtain ⟨a, b, c, d, G1⟩ := d_gamma_exists h2' h2'' hp hN
  obtain ⟨G2, G3⟩ := h12 u T' Λ F F' F'' β hF hPr hT' hT'' hp hs hG' hG'' a b c d G1
  exact d_thmB_of_gamma D Λ (Tu D u) T' (gS D) F F' F'' β hPr.2.1 hPr.2.2.2.1 (d_gS_pos D) h2' h2''
    hp.1.1 hN a b c d G1 G2 G3
end Formalism.MainNotions.LatticeGluingRadicals
