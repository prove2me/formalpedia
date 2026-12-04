-- Prove2me | Definitions.hex_cf.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CenterEnvelopingGLLeAdjoinQuantumDet
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CenterEnvelopingGLLeAdjoinQuantumDet
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T20:34:04.300404+00:00
-- url     : https://prove2.me/theorems/cf68b313-2ac1-56b4-8125-1f160e039ea3
-- title:
--   Center Enveloping GLLe Adjoin Quantum Det
-- statement:
--   Definitions and structural lemmas for Center Enveloping GLLe Adjoin Quantum Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CenterEnvelopingGLLeAdjoinQuantumDet.lean

import Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
import Definitions.hex_5d.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HarishChandraProjQuantumDetEqProd
import Definitions.hex_9c.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SymmetricSubalgebraLeAdjoinRangeProdCAddXComplex
import Theorems.hex_2e.hex_4a.Thm_Formalism_REAL_qDetCentral
import Theorems.hex_a4.hex_ba.Thm_GroundTheory_Automorphic_HarishChandra_e_mul_sub_mul
import Theorems.hex_24.hex_9c.Thm_GroundTheory_Automorphic_HarishChandra_mem_center_of_commute_e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic.HarishChandra in
theorem qdet_mem_center (n : ℕ) (u : ℂ) :
    Formalism.REAL.qdet (fun i j : Fin n => e (i, j)) u ∈ Subalgebra.center ℂ (U n) := by
  have hgl : Formalism.REAL.GlRel (fun i j : Fin n => e (i, j)) := by
    intro i j k l
    exact e_mul_sub_mul (i, j) (k, l)
  refine mem_center_of_commute_e fun a => ?_
  exact (Formalism.REAL.qDetCentral (U n) n _ hgl u a.1 a.2).symm


