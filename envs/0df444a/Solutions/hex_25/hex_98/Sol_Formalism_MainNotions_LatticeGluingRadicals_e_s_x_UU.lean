-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.e_s_x_UU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:27:30.540146+00:00
-- url     : https://prove2.me/submissions/1e27ada5-87cb-4b73-8bd9-262d1cb8fefb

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
import Theorems.hex_32.hex_1d.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_frameAct
import Theorems.hex_e2.hex_f5.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_s_frame_UU
import Theorems.hex_ae.hex_22.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_e_s_frame_UU__141ee7f142a6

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {g : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hz : IsLift Λ F) (hz' : IsLift Λ F') {s : 𝓞 E} (h : ∀ a, s • frame F a ∈ Λ)
    (h' : ∀ a, s • frame F' a ∈ Λ) (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)) (b : Fin (r + 1)) :
    s • frameDifference F F' ξ b ∈ UU Λ F F' := by
  unfold frameDifference
  rw [smul_sub, e_frameAct, Finset.smul_sum]
  refine sub_mem (e_s_frame_UU' hz' h' b) (Submodule.sum_mem _ fun a _ => ?_)
  rw [smul_comm]
  exact Submodule.smul_mem _ _ (e_s_frame_UU hz h a)
end Formalism.MainNotions.LatticeGluingRadicals
