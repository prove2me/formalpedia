-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_b_bound_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:51:53.385549+00:00
-- url     : https://prove2.me/submissions/e9e4303b-2d74-4577-bae5-6997dad2e877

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
import Theorems.hex_1f.hex_de.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthXplus
import Theorems.hex_b0.hex_f5.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthXplus__c4288ce1ecc7
import Theorems.hex_3d.hex_05.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_iso
import Theorems.hex_b4.hex_36.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_beta_orthXplus
import Theorems.hex_6f.hex_95.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_CS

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hS : StarConj E) (hP : IsPair Λ F F' F'' β g) (hU' : HU Λ F F') (hU'' : HU Λ F F'')
    (hPos : PosX F) (hPos'' : PosX F'') (τ : E →+* ℂ) {X Y : S.V} (hX : X ∈ Hp Λ F F')
    (hY : Y ∈ Hp Λ F F'') :
    ‖τ (bForm β X Y)‖ ≤ 2 * Real.sqrt (nrm S τ X) * Real.sqrt (nrm S τ Y) := by
  have c1 := c_CS hS hPos τ (c_Hp_orthXplus Λ hU' hX) (c_Hp_orthXplus Λ hU'' hY)
  have c2 := c_CS hS hPos'' τ (c_beta_orthXplus hP (c_Hp_orthXplus' Λ hU' hX)) (c_Hp_orthXplus' Λ hU'' hY)
  have n3 : nrm S τ (β X) = nrm S τ X := by unfold nrm; rw [c_iso hP]
  rw [n3] at c2
  unfold bForm
  rw [map_sub]
  calc ‖τ (S.hT X Y) - τ (S.hT (β X) Y)‖ ≤ ‖τ (S.hT X Y)‖ + ‖τ (S.hT (β X) Y)‖ := norm_sub_le _ _
    _ ≤ 2 * Real.sqrt (nrm S τ X) * Real.sqrt (nrm S τ Y) := by linarith
end Formalism.MainNotions.LatticeGluingRadicals
