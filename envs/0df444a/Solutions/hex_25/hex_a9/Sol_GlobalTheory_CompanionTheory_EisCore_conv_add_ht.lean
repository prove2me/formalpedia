-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisCore.conv_add_ht
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:45:36.989231+00:00
-- url     : https://prove2.me/submissions/51981260-ee92-4d17-9eb1-e467f37e5d4b

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_c6.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrincipalIdentityAssembly
import Theorems.hex_b8.hex_16.Thm_GlobalTheory_CompanionTheory_EisCore_ht_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCore
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.CompanionTheory.EisCore
theorem _root_.solution {Γ K : Subgroup G} {l : G → ℝ} (hl : IsHt Γ K ⊤ l) {P : Subgroup G} {f : G → ℝ}
    (h : Conv Γ P f) : Conv Γ P fun g => l g + f g := by
  intro g
  refine ((h g).mul_left (Real.exp (l g))).congr fun q => ?_
  show _ = Real.exp (l (rep q * g) + f (rep q * g))
  rw [ht_rep hl, Real.exp_add]
end GlobalTheory.CompanionTheory.EisCore
