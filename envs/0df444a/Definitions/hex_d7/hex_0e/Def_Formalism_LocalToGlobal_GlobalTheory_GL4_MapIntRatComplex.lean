-- Prove2me | Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T20:02:51.633986+00:00
-- url     : https://prove2.me/theorems/d70ec3ff-a027-596e-821f-0a5c459b3db1
-- title:
--   Map Int Rat Complex
-- statement:
--   Definitions and structural lemmas for Map Int Rat Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/MapIntRatComplex.lean

import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Definitions.hex_09.hex_bc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowAct
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Theorems.hex_df.hex_a7.Thm_Formalism_GradedWeylDivisibility_fockQBilin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
def dpowR (R : Type) [CommRing R] (n c : ℕ) : MvPolynomial (Fin n × Fin n) R :=
  lpMinor R (r := n) (n := n) n le_rfl le_rfl ^ c
def fockQLin {κ : Type} (G : MvPolynomial κ ℚ) : MvPolynomial κ ℚ →ₗ[ℚ] ℚ where
  toFun F := fockQ F G
  map_add' F F' := (Formalism.GradedWeylDivisibility.fockQBilin κ F F' G 0).1
  map_smul' c F := by rw [(Formalism.GradedWeylDivisibility.fockQBilin κ F 0 G c).2, smul_eq_mul, RingHom.id_apply]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


