-- Prove2me | solution 1 for GlobalTheory.Mass.UnimodLoc.mem_locR_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:01:08.892654+00:00
-- url     : https://prove2.me/submissions/f9aa89b8-07f4-48d6-8f32-158b013f1349

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_ba.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignature
import Definitions.hex_4f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPositiveAdd
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Theorems.hex_50.hex_c7.Thm_GlobalTheory_LocalLattice_mem_one_ringOfIntegers_iff
import Theorems.hex_34.hex_6c.Thm_GlobalTheory_Mass_UnimodLoc_mem_loc_iff
import Theorems.hex_c5.hex_bb.Thm_GlobalTheory_SelfDualGenus_mem_semiLoc_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.UnimodLoc
variable {K V : Type} [Field K] [NumberField K] [IsCMField K] [StarRing K] (hst : ∀ x : K, star x = cc x)
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield K))) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
  (hPv : P.comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v.asIdeal)
include hst hP hPv
theorem solution (z : K) : z ∈ locR (K := K) P ↔ z ∈ semiLoc v := by
  rw [locR, mem_loc_iff hst v hP hPv, mem_semiLoc_iff]
  simp only [GlobalTheory.LocalLattice.mem_one_ringOfIntegers_iff]
  rfl
