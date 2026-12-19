-- Prove2me | Definitions.hex_9c.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_NatCastNeOfCop
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_NatCastNeOfCop
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T17:50:54.005486+00:00
-- url     : https://prove2.me/theorems/9c448852-c5e4-5ae6-a513-3ef164549969
-- title:
--   Nat Cast Ne Of Cop
-- statement:
--   Definitions and structural lemmas for Nat Cast Ne Of Cop, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/NatCastNeOfCop.lean

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_ThetaConj_CjF_bar
import Theorems.hex_2e.hex_3d.Thm_GlobalTheory_ThetaConj_GalRel_bar
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix Classical
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.Kd.K4
namespace UpperTheory.V.Z.Kato.Nb
def rz (M : ℕ) (a : Fin 2 → ℤ) : Row M := fun i => ((a i : ℤ) : ZMod M)
def aU (l L N : ℕ) (x : ZMod N) : Fin 2 → ℤ := ![(N : ℤ) + (x.val : ℤ) * (topT l L N : ℤ) * (l : ℤ) ^ L, 0]
def aV (l L N : ℕ) : Fin 2 → ℤ := ![(topT l L N : ℤ) * (l : ℤ) ^ L, (N : ℤ)]
def aUT (l L N p : ℕ) (x : ZMod N) : Fin 2 → ℤ :=
  ![bar l L N p * ((N : ℤ) + (x.val : ℤ) * (topT l L N : ℤ) * (l : ℤ) ^ L) * p + N * (l : ℤ) ^ L, 0]
def aVT (l L N p : ℕ) : Fin 2 → ℤ :=
  ![bar l L N p * (topT l L N : ℤ) * (l : ℤ) ^ L * p, bar l L N p * N * p + N * (l : ℤ) ^ L]
end UpperTheory.V.Z.Kato.Nb
end


