-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.lemma_one_of_determinant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:25:08.344122+00:00
-- url     : https://prove2.me/submissions/c5703e6b-6a23-4a50-9feb-2549cef6e78e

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
import Theorems.hex_c2.hex_1c.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_HInd
import Theorems.hex_3e.hex_f9.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_disj
import Theorems.hex_32.hex_76.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_X_le
import Theorems.hex_a3.hex_76.Thm_Formalism_MainNotions_LatticeGluingRadicals_m_BQ_finite
import Theorems.hex_f1.hex_0c.Thm_Formalism_MainNotions_LatticeGluingRadicals_m_i_le_gB
import Theorems.hex_52.hex_f8.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_one_quotient_embedding
import Theorems.hex_5e.hex_b1.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_one_card_bound_local
import Theorems.hex_ff.hex_d3.Thm_Formalism_MainNotions_LatticeGluingRadicals_z_gS_pos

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (D : D7) (h : Lem1Det D) : VanishingOnXAndXPlusGluing.Conclusion1 D := by
  intro u T' Λ F F' hF hPr hT
  have hU := a_HU Λ hF.1 F F' hF.2.2.1.2 hT.1.2
  have hfin : Finite (BQ Λ F F') := m_BQ_finite Λ F F' hF.1
  obtain ⟨φ, h1, h2, h3⟩ := lemma_one_quotient_embedding (z_gS_pos D) hF.2.2.1 hT.1 (a_disj (a_HInd F F' hT.2.2))
    (a_X_le hU).1 (a_X_le hU).2
  exact ⟨hfin, m_i_le_gB Λ F F' (gS D) hfin φ h1, lemma_one_card_bound_local D Λ F F' hF hT,
    h u T' Λ F F' hF hPr hT, φ, h1, h2, h3⟩
end Formalism.MainNotions.LatticeGluingRadicals
