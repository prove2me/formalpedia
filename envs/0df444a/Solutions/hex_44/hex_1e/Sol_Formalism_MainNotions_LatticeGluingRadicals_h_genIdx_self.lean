-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.h_genIdx_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:57:41.447998+00:00
-- url     : https://prove2.me/submissions/8ebe2aa6-2071-404f-9865-3849bc33ca0e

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
import Theorems.hex_c8.hex_44.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_inf
import Theorems.hex_5f.hex_0f.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_of_span
import Theorems.hex_1e.hex_cc.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_genIdx_via
import Theorems.hex_82.hex_29.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_dual_facts
import Theorems.hex_a2.hex_23.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_starInt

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
theorem _root_.solution {U : Submodule E S.V} (hU : U ⊓ orth S U = ⊥) {M : Submodule (𝓞 E) S.V}
    (hfg : M.FG) (hM : spanE S M = U) :
    g_Comm (dualIn S M) (dualIn S M ⊓ M) ∧ g_Comm M (dualIn S M ⊓ M) ∧
      genIdx S (dualIn S M) M =
        (g_idx (dualIn S M) (dualIn S M ⊓ M) : ℝ) / (g_idx M (dualIn S M ⊓ M) : ℝ) := by
  obtain ⟨f, s, -⟩ := g_dual_facts g_starInt hU hfg hM
  have cA : g_Comm (dualIn S M) (dualIn S M ⊓ M) :=
    g_Comm_inf (g_Comm_of_span f le_rfl) (g_Comm_of_span f (by rw [s, hM]))
  have cB : g_Comm M (dualIn S M ⊓ M) :=
    g_Comm_inf (g_Comm_of_span hfg (by rw [s, hM])) (g_Comm_of_span hfg le_rfl)
  exact ⟨cA, cB, g_genIdx_via f hfg inf_le_left inf_le_right cA cB⟩
end Formalism.MainNotions.LatticeGluingRadicals
