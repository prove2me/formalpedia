-- Prove2me | Definitions.hex_9f.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsEvenPositiveDefiniteIntMatrixDetSq
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsEvenPositiveDefiniteIntMatrixDetSq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T13:42:27.115199+00:00
-- url     : https://prove2.me/theorems/9ffe16bb-5323-5322-abbd-cb4242cc951b
-- title:
--   Exists Even Positive Definite Int Matrix Det Sq
-- statement:
--   Definitions and structural lemmas for Exists Even Positive Definite Int Matrix Det Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsEvenPositiveDefiniteIntMatrixDetSq.lean

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HilbertThetaSeries
open scoped Matrix
namespace GlobalTheory.HilbertThetaSeries.EvenLat
def Jm (R : Type) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R := Matrix.of fun _ _ => (1 : R)
def Cm (R : Type) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R := 1 + Jm R n
def Am (R : Type) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  ((n : R) + 1) • (1 : Matrix (Fin n) (Fin n) R) - Jm R n
def Gm (R : Type) [CommRing R] (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks (Am R n) ((n : R) • 1) ((n : R) • 1) ((n : R) • Cm R n)
end GlobalTheory.HilbertThetaSeries.EvenLat
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix


