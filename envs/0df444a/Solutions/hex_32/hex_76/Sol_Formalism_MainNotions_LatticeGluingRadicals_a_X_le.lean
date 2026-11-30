-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.a_X_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:15:53.107611+00:00
-- url     : https://prove2.me/submissions/bae1f9da-881c-4ee1-a71c-a997146c2b24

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
import Theorems.hex_1c.hex_78.Thm_Formalism_MainNotions_LatticeGluingRadicals_flag_span_le_double_span
import Theorems.hex_99.hex_b1.Thm_Formalism_MainNotions_LatticeGluingRadicals_second_flag_span_le_double_span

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'}
    (hU : HU Λ F F') : Xsp F ≤ UUE Λ F F' ∧ Xsp F' ≤ UUE Λ F F' := by
  unfold HU at hU
  rw [hU]
  exact ⟨flag_span_le_double_span F F', second_flag_span_le_double_span F F'⟩
end Formalism.MainNotions.LatticeGluingRadicals
