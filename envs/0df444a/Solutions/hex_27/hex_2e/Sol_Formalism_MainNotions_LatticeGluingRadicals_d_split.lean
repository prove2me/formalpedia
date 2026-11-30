-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:15:16.788953+00:00
-- url     : https://prove2.me/submissions/ed21c074-8adc-4654-904d-d691fbff4c8f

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
import Theorems.hex_37.hex_43.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_sg_add
import Theorems.hex_01.hex_e1.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_nrm_zero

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D} {T T' : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {F : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T} {F' : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T'} (h2 : Formalism.MainNotions.S.UnitaryVolumeMass.Lem2 D Λ T T' F F')
    (τ : D.host.E →+* ℂ) {y y' : (hS D).V} (hy : y ∈ Ylift Λ F F') (hy' : y' ∈ Ylift' Λ F F')
    {al al' : D.host.E} (h : SgRel F F' y y' al al') :
    ∃ a₁ a₁' a₂ a₂' : D.host.E, al = a₁ + a₂ ∧ al' = a₁' + a₂' ∧
      (T : ℝ) * ‖τ a₁‖ ^ 2 = chSh T T' F F' τ ^ 2 * nrm (hS D) τ y ∧
      (T' : ℝ) * ‖τ a₁'‖ ^ 2 = invSh T T' F F' τ ^ 2 * nrm (hS D) τ y ∧
      (T : ℝ) * ‖τ a₂‖ ^ 2 = invSh T T' F F' τ ^ 2 * nrm (hS D) τ y' ∧
      (T' : ℝ) * ‖τ a₂'‖ ^ 2 = chSh T T' F F' τ ^ 2 * nrm (hS D) τ y' ∧
      nrm (hS D) τ y = (T : ℝ) * ‖τ a₁‖ ^ 2 - (T' : ℝ) * ‖τ a₁'‖ ^ 2 ∧
      - nrm (hS D) τ y' = (T : ℝ) * ‖τ a₂‖ ^ 2 - (T' : ℝ) * ‖τ a₂'‖ ^ 2 := by
  obtain ⟨hi, -, -, hiv, hv1, hv2⟩ := h2
  obtain ⟨p1, hp1, -⟩ := hi y hy 0 (zero_mem _)
  obtain ⟨p2, hp2, -⟩ := hi 0 (zero_mem _) y' hy'
  have hadd := d_sg_add hp1 hp2
  rw [add_zero, zero_add] at hadd
  have huniq := (hi y hy y' hy').unique (y₁ := (al, al')) (y₂ := (p1.1 + p2.1, p1.2 + p2.2)) h hadd
  have e1 : al = p1.1 + p2.1 := congrArg Prod.fst huniq
  have e2 : al' = p1.2 + p2.2 := congrArg Prod.snd huniq
  have v1 := hv1 τ y hy 0 (zero_mem _) p1.1 p1.2 hp1
  have v2 := hv2 τ 0 (zero_mem _) y' hy' p2.1 p2.2 hp2
  have iv1 := hiv τ y hy 0 (zero_mem _) p1.1 p1.2 hp1
  have iv2 := hiv τ 0 (zero_mem _) y' hy' p2.1 p2.2 hp2
  rw [d_nrm_zero, sub_zero] at iv1
  rw [d_nrm_zero, zero_sub] at iv2
  exact ⟨p1.1, p1.2, p2.1, p2.2, e1, e2, v1.1, v1.2, v2.1, v2.2, iv1, iv2⟩
end Formalism.MainNotions.LatticeGluingRadicals
