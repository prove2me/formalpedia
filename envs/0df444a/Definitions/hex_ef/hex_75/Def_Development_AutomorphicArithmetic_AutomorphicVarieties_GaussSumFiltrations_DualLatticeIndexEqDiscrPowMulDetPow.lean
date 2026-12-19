-- Prove2me | Definitions.hex_ef.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_DualLatticeIndexEqDiscrPowMulDetPow
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_DualLatticeIndexEqDiscrPowMulDetPow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T13:44:16.095149+00:00
-- url     : https://prove2.me/theorems/ef752655-de69-55b8-98bf-5e437fb6675b
-- title:
--   Dual Lattice Index Eq Discr Pow Mul Det Pow
-- statement:
--   Definitions and structural lemmas for Dual Lattice Index Eq Discr Pow Mul Det Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/DualLatticeIndexEqDiscrPowMulDetPow.lean

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_8f.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramFormIntegralLatticeProperties
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_7e.hex_97.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_traceDual
import Theorems.hex_29.hex_e9.Thm_Formalism_InvariantFactorPaths_G7_Top_traceDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
namespace GlobalTheory.HilbertThetaSeries.DualLevel
def trD (F : Type) [Field F] [NumberField F] : AddSubgroup F :=
  (Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F)).toAddSubgroup
def intG (F : Type) [Field F] [NumberField F] : AddSubgroup F := (1 : Submodule (𝓞 F) F).toAddSubgroup
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type} [Fintype κ] [DecidableEq κ]
end GlobalTheory.HilbertThetaSeries.DualLevel
end
noncomputable section
namespace GlobalTheory.HilbertThetaSeries.DualLevel
end GlobalTheory.HilbertThetaSeries.DualLevel
end
noncomputable section
namespace GlobalTheory.HilbertThetaSeries.DualLevel
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] [DecidableEq κ]
end GlobalTheory.HilbertThetaSeries.DualLevel
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix


