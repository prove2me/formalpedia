-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.TameConj.conj_quot_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:14:55.277813+00:00
-- url     : https://prove2.me/submissions/55a1af79-f01f-46d0-ae70-b967c6ba3393

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProduct
import Theorems.hex_8d.hex_12.Thm_GlobalTheory_IdemSupport_finPart_cA_mem
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_IdemSupport_mem_intAE_iff
import Theorems.hex_9f.hex_02.Thm_GlobalTheory_IdemSupport_parts_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameConj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (idealHat CongMod)
open GlobalTheory.IdemSupport (mem_intAE_iff parts_cA finPart_cA_mem)
variable {D : D7}
namespace GlobalTheory.GeoActCompare.TameConj
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : R →+* R) (O A B : AddSubgroup S)
    (hA : ∀ z ∈ A, ∀ y ∈ O, z * y ∈ A) (hO : ∀ z, f z ∈ O → f (c z) ∈ O)
    (hAB : ∀ z, f z ∈ A → f (c z) ∈ B) (hBA : ∀ z, f z ∈ B → f (c z) ∈ A) (x X Xi : R) (hX : X * Xi = 1)
    (a a' : S) (ha' : a' ∈ O) (h1 : f x - a ∈ A) (h2 : f X - a ∈ A) (h3 : f X - 1 ∈ B) (h4 : f Xi ∈ O)
    (h5 : f (c x) - a' ∈ A) : f (c (x * Xi)) - a' ∈ A ∧ f (c (x * Xi)) - 1 ∈ B := by
  have e1 : f X * f Xi = 1 := by rw [← map_mul, hX, map_one]
  have e2 : f (c X) * f (c Xi) = 1 := by rw [← map_mul, ← map_mul, hX, map_one, map_one]
  constructor
  · have h6 := hBA (X - 1) (by rwa [map_sub, map_one])
    rw [map_sub, map_one, map_sub, map_one] at h6
    have h8 := hA _ (sub_mem h5 (hA _ h6 _ ha')) _ (hO _ h4)
    convert h8 using 1
    rw [map_mul, map_mul]
    linear_combination a' * e2
  · have h6 := hAB (x * Xi - 1) (by
      convert hA _ (sub_mem h1 h2) _ h4 using 1
      rw [map_sub, map_mul, map_one]
      linear_combination e1)
    rwa [map_sub, map_one, map_sub, map_one] at h6
end GlobalTheory.GeoActCompare.TameConj
