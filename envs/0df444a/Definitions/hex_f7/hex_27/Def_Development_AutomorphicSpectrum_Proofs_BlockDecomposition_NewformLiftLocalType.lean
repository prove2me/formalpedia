-- Prove2me | Definitions.hex_f7.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalType
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalType
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:11:34.50405+00:00
-- url     : https://prove2.me/theorems/f7271437-fcff-5106-adcb-538111e682e6
-- title:
--   Newform Lift Local Type
-- statement:
--   Definitions and structural lemmas for Newform Lift Local Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSum
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift toReal)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate Classical
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RSq
end GlobalTheory.CompanionTheory.RSq
namespace GlobalTheory.CompanionTheory.RSq
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical
end GlobalTheory.CompanionTheory.RSq
namespace GlobalTheory.CompanionTheory.RSq
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical
abbrev uOf (γ : GL (Fin 2) ℚ) (h : G2) : FiniteAdelicGL ℚ 2 := (finiteDiagonal ℚ 2 γ)⁻¹ * (prodEquiv ℚ 2 h).2
abbrev pu (v' : Pl) (P : ℚˣ) : (Qv v')ˣ := Units.map (algebraMap ℚ (Qv v')).toMonoidHom P
end GlobalTheory.CompanionTheory.RSq
namespace GlobalTheory.CompanionTheory.RSq
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical UpperHalfPlane
end GlobalTheory.CompanionTheory.RSq
namespace GlobalTheory.CompanionTheory.RSq
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical UpperHalfPlane
end GlobalTheory.CompanionTheory.RSq
namespace GlobalTheory.CompanionTheory.RSq
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical UpperHalfPlane
end GlobalTheory.CompanionTheory.RSq
namespace GlobalTheory.CompanionTheory.RSq
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical UpperHalfPlane
end GlobalTheory.CompanionTheory.RSq


