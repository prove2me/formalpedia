-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.c_finrank_Xplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:51:07.518633+00:00
-- url     : https://prove2.me/submissions/ffd54225-d9ec-4c3b-87fd-a2c2d864cbe0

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
import Theorems.hex_f0.hex_55.Thm_Formalism_MainNotions_LatticeGluingRadicals_flag_span_orth_normal_left
import Theorems.hex_c9.hex_65.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_X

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
variable {T T' : E}
variable (Λ : Submodule (𝓞 E) S.V) (g : ℕ)
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (F : LFlag S r T) (hT : T ≠ 0) : r + 1 ≤ finrank E (Xplus F) := by
  have hlt : Xsp F < Xplus F := by
    refine lt_of_le_of_ne (c_X_le_Xplus F) ?_
    intro h
    have hz : F.fl.z ∈ Xsp F := by rw [h]; exact c_z_mem_Xplus F
    have : S.hT F.fl.z F.fl.z = 0 := flag_span_orth_normal_left F hz
    rw [F.fl.z_norm] at this
    exact hT (neg_eq_zero.1 this)
  have := Submodule.finrank_lt_finrank_of_lt hlt
  rw [c_finrank_X] at this
  omega
end Formalism.MainNotions.LatticeGluingRadicals
