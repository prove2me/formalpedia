-- Prove2me | Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T18:28:54.452657+00:00
-- url     : https://prove2.me/theorems/c1da6e48-3df1-5dde-b967-afb646993d1a
-- title:
--   Theta C
-- statement:
--   Definitions and structural lemmas for Theta C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/HeisenbergTheta/HeisenbergThetaConstant/ThetaC.lean

import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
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
namespace PositivityTheory.He2M1
open GroundTheory.Global GroundTheory.Automorphic IdeleGroup PositivityTheory.RgEis
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def ltr (A : GL ι 𝔸[k]) (F : (ι → 𝔸[k]) → ℂ) : (ι → 𝔸[k]) → ℂ :=
  fun x ↦ F ((A : Matrix ι ι 𝔸[k]) *ᵥ x)
noncomputable def thetaC (F : (ι → 𝔸[k]) → ℂ) (h : GL ι 𝔸[k]) : ℂ :=
  ∑' ξ : ι → k, F ((h : Matrix ι ι 𝔸[k]) *ᵥ ratV ξ)
noncomputable def scalC (a : IdeleGroup k) : GL ι 𝔸[k] :=
  Units.map (Matrix.scalar ι : 𝔸[k] →+* Matrix ι ι 𝔸[k]).toMonoidHom a
noncomputable def thetaCInt (w : InfinitePlace k) (F : (ι → 𝔸[k]) → ℂ) (ω : HeckeCharacter k)
    (t : {r : ℝ // 0 < r}) : ℂ :=
  ∫ u in normOneFundamentalDomain k,
    thetaC F (scalC (moduleSection w t * (u : IdeleGroup k))) * (ω.toIdele (u : IdeleGroup k) : ℂ)
      ∂normOneMeasure k
noncomputable def thetaCFun (w : InfinitePlace k) (F : (ι → 𝔸[k]) → ℂ) (ω : HeckeCharacter k)
    (x : ℝ) : ℂ :=
  if hx : 0 < x then thetaCInt w F ω ⟨x, hx⟩ else 0
noncomputable def volChar (ω : HeckeCharacter k) : ℂ :=
  ∫ u in normOneFundamentalDomain k, (ω.toIdele (u : IdeleGroup k) : ℂ) ∂normOneMeasure k
noncomputable def thetaCConst (F : (ι → 𝔸[k]) → ℂ) (ω : HeckeCharacter k) : ℂ :=
  F 0 * volChar ω
end PositivityTheory.He2M1


