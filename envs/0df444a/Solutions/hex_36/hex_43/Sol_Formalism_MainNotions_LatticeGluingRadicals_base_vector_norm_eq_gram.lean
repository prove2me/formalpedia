-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.base_vector_norm_eq_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:32:01.85459+00:00
-- url     : https://prove2.me/submissions/75dab1e8-a56e-45b2-9f38-5bf6284fa937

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
import Theorems.hex_b4.hex_12.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_iv_E
import Theorems.hex_ea.hex_fa.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_Gval
import Theorems.hex_83.hex_2a.Thm_Formalism_MainNotions_LatticeGluingRadicals_base_vector_mem_orth
import Theorems.hex_ad.hex_a0.Thm_Formalism_MainNotions_LatticeGluingRadicals_base_vector_sign_relation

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
theorem _root_.solution {T T' : ℕ} (hT : 0 < T) (F : LFlag S r (T : E)) (F' : LFlag S r (T' : E))
    (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) :
    (T : E) * S.hT (normalLiftBaseVector F F') (normalLiftBaseVector F F') = Gval F F' := by
  have hT' : (T : E) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  have h := b_iv_E F F' hz hz' (base_vector_mem_orth hT' F F') (Submodule.zero_mem _) (base_vector_sign_relation F F' hz hz')
  rw [map_zero, sub_zero] at h
  rw [h, b_Gval, star_div₀, star_natCast]
  field_simp
end Formalism.MainNotions.LatticeGluingRadicals
