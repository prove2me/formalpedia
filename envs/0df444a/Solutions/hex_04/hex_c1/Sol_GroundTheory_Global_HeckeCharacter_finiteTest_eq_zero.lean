-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.finiteTest_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:34:25.656429+00:00
-- url     : https://prove2.me/submissions/bce47c32-5fdb-4ced-9082-529220a047d0

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)} {x : v.adicCompletion K}
    (hx : 1 < Valued.v x) : χ.finiteTest v x = 0 := by
  unfold finiteTest
  split_ifs with h1 h2 h3
  · exact absurd h2 hx.ne'
  · rfl
  · exact absurd h3 (not_le.2 hx)
  · rfl
end GroundTheory.Global.HeckeCharacter
