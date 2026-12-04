-- Prove2me | Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T18:31:58.902098+00:00
-- url     : https://prove2.me/theorems/9cb310aa-108d-561a-9f8e-fde239b0f87b
-- title:
--   Theta2 Integral
-- statement:
--   Definitions and structural lemmas for Theta2 Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/RankOneEisenstein/Theta2Integral.lean

import Definitions.hex_7c.hex_31.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_GodementEis
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped NumberField.AdeleRing
namespace PositivityTheory.EisRk1
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2 GroundTheory.Automorphic.GodementSection
  IdeleGroup
variable {K : Type*} [Field K] [NumberField K]
noncomputable def theta2 (F : (Fin 2 → 𝔸[K]) → ℂ) (h : GL (Fin 2) 𝔸[K]) : ℂ :=
  ∑' ξ : Fin 2 → K, F ((fun i ↦ algebraMap K 𝔸[K] (ξ i)) ᵥ* (h : Matrix (Fin 2) (Fin 2) 𝔸[K]))
noncomputable def scal (a : IdeleGroup K) : GL (Fin 2) 𝔸[K] := borelElt a a 0
noncomputable def theta2Integral (w : InfinitePlace K) (F : (Fin 2 → 𝔸[K]) → ℂ)
    (μ : HeckeCharacter K) (t : {r : ℝ // 0 < r}) : ℂ :=
  ∫ u in normOneFundamentalDomain K,
    theta2 F (scal (moduleSection w t * (u : IdeleGroup K))) * (μ.toIdele (u : IdeleGroup K) : ℂ)
      ∂normOneMeasure K
noncomputable def theta2Fun (w : InfinitePlace K) (F : (Fin 2 → 𝔸[K]) → ℂ)
    (μ : HeckeCharacter K) (x : ℝ) : ℂ :=
  if hx : 0 < x then theta2Integral w F μ ⟨x, hx⟩ else 0
noncomputable def theta2Const (F : (Fin 2 → 𝔸[K]) → ℂ) (μ : HeckeCharacter K) : ℂ :=
  F 0 * ∫ u in normOneFundamentalDomain K, (μ.toIdele (u : IdeleGroup K) : ℂ) ∂normOneMeasure K
end PositivityTheory.EisRk1


