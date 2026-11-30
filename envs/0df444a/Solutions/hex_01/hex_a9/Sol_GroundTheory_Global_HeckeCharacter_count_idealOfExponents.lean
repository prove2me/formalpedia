-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.count_idealOfExponents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:32:31.486822+00:00
-- url     : https://prove2.me/submissions/8297dbc6-307f-4ae7-8739-8f385daf18c8

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Theorems.hex_b7.hex_64.Thm_GroundTheory_Global_coeIdeal_idealOfExponents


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
theorem _root_.solution {n : HeightOneSpectrum (𝓞 K) →₀ ℤ} (hn : ∀ v, 0 ≤ n v)
    (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K v ((idealOfExponents n : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      n v := by
  rw [coeIdeal_idealOfExponents hn, FractionalIdeal.count_finsuppProd]
end GroundTheory.Global.HeckeCharacter
