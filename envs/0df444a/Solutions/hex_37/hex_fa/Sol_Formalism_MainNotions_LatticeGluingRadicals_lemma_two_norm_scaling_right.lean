-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.lemma_two_norm_scaling_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:43:35.799192+00:00
-- url     : https://prove2.me/submissions/75132062-849c-46d1-a0bb-f3f9afe0d276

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
import Theorems.hex_1e.hex_e7.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_norm_scaling
import Theorems.hex_a5.hex_14.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_sg_symm
import Theorems.hex_44.hex_8f.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_Gval_symm
import Theorems.hex_23.hex_d3.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_chSh_symm
import Theorems.hex_d0.hex_7a.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_invSh_symm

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
theorem _root_.solution (hc : StarConj E) {T T' : ℕ} (hT : 0 < T) (hT' : 0 < T') (F : LFlag S r (T : E))
    (F' : LFlag S r (T' : E)) (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) (hG : Gval F F' ≠ 0)
    (hP' : PosX F') (τ : E →+* ℂ) {y y' : S.V} (hy : y ∈ Xsp F) (hy' : y' ∈ orth S (Xplus F'))
    {al al' : E} (h : SgRel F F' y y' al al') :
    (T : ℝ) * ‖τ al‖ ^ 2 = invSh T T' F F' τ ^ 2 * nrm S τ y' ∧
      (T' : ℝ) * ‖τ al'‖ ^ 2 = chSh T T' F F' τ ^ 2 * nrm S τ y' := by
  have h1 := lemma_two_norm_scaling hc hT' hT F' F hz' hz (by rw [b_Gval_symm]; exact hG) hP' τ hy' hy
    (b_sg_symm F F' h)
  rw [map_neg, map_neg, norm_neg, norm_neg, b_chSh_symm hc, b_invSh_symm hc] at h1
  exact ⟨h1.2, h1.1⟩
end Formalism.MainNotions.LatticeGluingRadicals
