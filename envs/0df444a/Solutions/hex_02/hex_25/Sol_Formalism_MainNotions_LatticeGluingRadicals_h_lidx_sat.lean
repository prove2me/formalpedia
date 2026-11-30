-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.h_lidx_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:24:08.613984+00:00
-- url     : https://prove2.me/submissions/922ab8ea-005a-4877-844e-9a0910309e87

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
import Theorems.hex_cd.hex_68.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_inf_sat
import Theorems.hex_47.hex_96.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_locLen_sat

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (p : Ideal (𝓞 E)) [p.IsPrime] {U X : Submodule E S.V} (hUX : U ⊓ X = ⊥)
    {A B : Submodule (𝓞 E) S.V} (hA : A ≤ toO S U) (hB : B ≤ toO S U) :
    lidx p (A ⊔ toO S X) (B ⊔ toO S X) = lidx p A B := by
  unfold lidx
  rw [h_inf_sat hUX hA hB, h_locLen_sat p hUX hA inf_le_left, h_locLen_sat p hUX hB inf_le_right]
end Formalism.MainNotions.LatticeGluingRadicals
