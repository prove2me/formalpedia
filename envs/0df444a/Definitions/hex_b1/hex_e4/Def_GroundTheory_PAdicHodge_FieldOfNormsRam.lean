-- Prove2me | Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
-- name    : GroundTheory_PAdicHodge_FieldOfNormsRam
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:25:11.233435+00:00
-- url     : https://prove2.me/theorems/b1e4df5f-f43e-51a4-9e64-5379b4ae4be0
-- title:
--   Field Of Norms Ram
-- statement:
--   Definitions and structural lemmas for Field Of Norms Ram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsRam.lean

import Mathlib
import Definitions.hex_14.hex_51.Def_GroundTheory_PAdicHodge_FieldOfNormsTower
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology
section LocalNrm
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable (F : IntermediateField K Ω) [FiniteDimensional K F]
def unif : 𝒪[F] := (IsDiscreteValuationRing.exists_irreducible 𝒪[F]).choose
def unifNrm : ℝ := nrm K (((unif F : F) : Ω))
variable (K) in

def baseUnif : 𝒪[K] := (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose
variable (K Ω) in

def baseUnifNrm : ℝ := nrm K (algebraMap K Ω (baseUnif K : K))
section Relative
variable {F} (σ : Gal(Ω/K)) (r : ℝ)
def Moves (a : Ω) : Prop := nrm K (σ a - a) ≤ r * nrm K a
variable {σ r}
end Relative
end LocalNrm
section Psi
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable (K L) in

def upperIndex (w : ℝ) : ℕ :=
  (upperRamificationGroup K L w).relIndex (lowerRamificationGroup K L 0)
end Psi
end GroundTheory.PAdicHodge


