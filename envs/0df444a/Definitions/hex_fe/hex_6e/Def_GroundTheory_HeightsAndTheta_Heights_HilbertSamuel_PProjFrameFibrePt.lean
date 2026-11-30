-- Prove2me | Definitions.hex_fe.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameFibrePt
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameFibrePt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:41:24.642349+00:00
-- url     : https://prove2.me/theorems/fe6e60fc-5a55-4804-971d-3a1afe17cccb
-- title:
--   PProj Frame Fibre Pt
-- statement:
--   Definitions and structural lemmas for PProj Frame Fibre Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameFibrePt.lean

import Mathlib
import Definitions.hex_ea.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameFibrePt
import Definitions.hex_50.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_POneBlockPointDeg
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
namespace ProjFrameFibrePt
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ] {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {x : Ix κ → Ω}
  {e : Fin (D + 1) → Ix κ}
abbrev graphP (x : Ix κ → Ω) (e : Fin (D + 1) → Ix κ) : Ideal (MRing (Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1))))) :=
  graphIdeal (coordIdeal ℤ x) (linForm (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1))) (projMat e))
abbrev aV (D : ℕ) (i : κ) : Σ k, Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1))) k := ⟨Sum.inl (), i⟩
abbrev bV (κ : Type) (k : Fin (D + 1)) : Σ k, Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1))) k := ⟨Sum.inr (), k⟩
variable (G : GenFibre (inrV (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1)))) (graphP x e))
end ProjFrameFibrePt
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


