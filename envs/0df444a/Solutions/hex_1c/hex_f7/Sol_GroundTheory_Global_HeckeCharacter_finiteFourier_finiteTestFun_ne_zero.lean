-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.finiteFourier_finiteTestFun_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:07:58.638245+00:00
-- url     : https://prove2.me/submissions/3cb28867-6b2c-4dbc-906a-cc7c1a4ce0cc

import Mathlib
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Theorems.hex_ba.hex_1a.Thm_GroundTheory_Global_HeckeCharacter_finiteTestFun_one
import Theorems.hex_8f.hex_c0.Thm_GroundTheory_Global_HeckeCharacter_finiteFourier_finiteTestFun
import Theorems.hex_6e.hex_34.Thm_GroundTheory_Global_HeckeCharacter_finiteTestFun_mem
import Theorems.hex_8a.hex_8e.Thm_GroundTheory_Global_finiteFourier_finiteFourier
import Theorems.hex_b1.hex_6c.Thm_GroundTheory_Global_finiteFourier_zero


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
theorem _root_.solution (δ : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (hδ : ∀ v, Valued.v ((δ : FiniteAdeleRing (𝓞 K) K) v) = exp (-(χ.condExp v + differentExp v))) :
    finiteFourier K χ.finiteTestFun ((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) ≠
      0 := by
  intro h0
  have hF : finiteFourier K χ.finiteTestFun = 0 := funext fun y ↦ by
    rw [χ.finiteFourier_finiteTestFun δ hδ y, h0, zero_mul]
    rfl
  have h := congrFun (finiteFourier_finiteFourier χ.finiteTestFun_mem) (-1)
  rw [hF, finiteFourier_zero, neg_neg, χ.finiteTestFun_one] at h
  exact zero_ne_one h
end GroundTheory.Global.HeckeCharacter
