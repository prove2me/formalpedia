-- Prove2me | solution 1 for GroundTheory.BlockD.ThmBHecke.isPlaceIdem_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T04:50:23.21711+00:00
-- url     : https://prove2.me/submissions/db023699-af43-4b14-8d92-10a9cbd17a71

import Definitions.hex_42.hex_0b.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeIdem
import Definitions.hex_ab.hex_79.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeTensor
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GroundTheory.BlockD GroundTheory.BlockD.ThmBHecke HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct NumberField.AdeleRing

theorem aux_single {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) :
    (finSingleOne w : FiniteAdeleRing (𝓞 K) K) * finSingleOne w = finSingleOne w := by
  classical
  refine RestrictedProduct.ext _ _ (fun u => ?_)
  show (Pi.single (M := fun u : HeightOneSpectrum (𝓞 K) ↦ u.adicCompletion K) w 1) u
      * (Pi.single (M := fun u : HeightOneSpectrum (𝓞 K) ↦ u.adicCompletion K) w 1) u
      = (Pi.single (M := fun u : HeightOneSpectrum (𝓞 K) ↦ u.adicCompletion K) w 1) u
  by_cases h : u = w
  · subst h; rw [Pi.single_eq_same, mul_one]
  · rw [Pi.single_eq_of_ne h, mul_zero]
end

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
open scoped TensorProduct NumberField.AdeleRing
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  GroundTheory.Global.SemiLocal
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.ThmBHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {ε : AF F} (h : IsPlaceIdem F v ε) :
    ε * ε = ε  := by
  obtain ⟨α, rfl, h1, h0⟩ := h
  refine Prod.ext (mul_zero _) ?_
  show α * α = α
  refine RestrictedProduct.ext _ _ (fun u => ?_)
  show evalV F u (α * α) = evalV F u α
  rw [map_mul]
  by_cases hu : u = v
  · subst hu; rw [h1, mul_one]
  · rw [h0 u hu, mul_zero]

