-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.g_dualIn_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:55:58.209965+00:00
-- url     : https://prove2.me/submissions/29e91502-4326-442f-95b4-eba91d033880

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
import Theorems.hex_7d.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_le_span
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual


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
theorem _root_.solution {U : Submodule E S.V} {M : Submodule (𝓞 E) S.V} (hs : spanE S M = U) :
    dualIn S M = (dual (g_hU S U) (M.comap (g_iota U))).map (g_iota U) := by
  have hle : M ≤ toO S U := hs ▸ g_le_span M
  ext x
  unfold dualIn dualInH
  rw [Submodule.mem_inf, dualBasic_mem_dual]
  constructor
  · rintro ⟨h1, h2⟩
    have hxU : x ∈ U := by rw [← hs]; exact h2
    refine ⟨⟨x, hxU⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, dualBasic_mem_dual]
    intro y hy
    exact h1 y hy
  · rintro ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, dualBasic_mem_dual] at hu
    refine ⟨fun y hy => hu ⟨y, hle hy⟩ hy, ?_⟩
    show (u : S.V) ∈ spanE S M
    rw [hs]; exact u.2
end Formalism.MainNotions.LatticeGluingRadicals
