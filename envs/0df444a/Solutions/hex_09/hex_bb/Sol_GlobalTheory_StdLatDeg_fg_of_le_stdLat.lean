-- Prove2me | solution 1 for GlobalTheory.StdLatDeg.fg_of_le_stdLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:48:23.622111+00:00
-- url     : https://prove2.me/submissions/03838c4d-b97c-4bd4-ba05-416b5be1f566

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImageStatement
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeStdSublatticeNonpos
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.StdLatDeg
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.StdLatDeg
theorem _root_.solution {n : ℕ} {W : Submodule (𝓞 K) (Fin n → K)} (hW : W ≤ stdLat K n) :
    W.FG := by
  have hFG : (stdLat K n).FG := Submodule.fg_span (Set.finite_range _)
  haveI : IsNoetherian (𝓞 K) (stdLat K n) := isNoetherian_of_fg_of_noetherian _ hFG
  have h2 := (IsNoetherian.noetherian (W.comap (stdLat K n).subtype)).map (stdLat K n).subtype
  rwa [Submodule.map_comap_eq_of_le (by simpa using hW)] at h2
end GlobalTheory.StdLatDeg
