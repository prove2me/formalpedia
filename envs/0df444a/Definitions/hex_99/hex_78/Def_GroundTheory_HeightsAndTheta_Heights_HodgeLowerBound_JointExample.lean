-- Prove2me | Definitions.hex_99.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_JointExample
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_JointExample
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:24:31.033511+00:00
-- url     : https://prove2.me/theorems/9978c454-5a3f-5268-8e5e-a945e9bdf1e9
-- title:
--   Joint Example
-- statement:
--   Definitions and structural lemmas for Joint Example, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/JointExample.lean

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_30.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjLineAmple
import Theorems.hex_d9.hex_5f.Thm_ReciprocityTheory_AnForm_A_mollifierInhabit_thm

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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric
open scoped ContDiff
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace Line
open GroundTheory.Heights₂.Heights (CP)
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi (phi sqSum)
def lineBW (t : ℝ) : CP 1 → ℝ :=
  cpBounded.regularised (ReciprocityTheory.AnForm.A.mollifierInhabit_thm 1).some t t cpEta
def lineMUFun (t : ℝ) (p q : ℕ) (z : (Σ _ : Unit, Fin 2) → ℂ) : ℝ :=
  Real.exp (lineBW t (projL z)) ^ q * (fsLine 2).h z ^ p
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
omit II hII in

def chartQ (k : Fin 2) (y : (Σ _ : Unit, Fin 2) → ℂ) : Fin 1 → ℂ :=
  fun j => (2 : ℂ)⁻¹ * (y ⟨(), k.succAbove j⟩ * (y ⟨(), k⟩)⁻¹)
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


