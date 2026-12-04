-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerEx.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:51:31.132127+00:00
-- url     : https://prove2.me/submissions/24e921c8-c6c9-4384-9bcb-55c9e0d9ddff

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
import Definitions.hex_8c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueLiftOfNilpotent
import Definitions.hex_7d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleRootExt
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_31.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompletionComplete
import Definitions.hex_62.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsComplNonZeroDivisor
import Definitions.hex_27.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfOfIsCompl
import Definitions.hex_36.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSpanIffOfBijective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerEx
namespace GlobalTheory.CompanionTheory.TowerEx
theorem _root_.solution {O Λ V : Type} [CommRing O] [CommRing Λ] [CommRing V] (q : Λ →+* V)
    (hq : Function.Surjective q) (I : Ideal Λ) (hI : RingHom.ker q = I) (φ : O →+* V) :
    ∃ κf : O →+* Λ ⧸ I, ∀ o x, Ideal.Quotient.mk I x = κf o ↔ q x = φ o := by
  subst hI
  let e := RingHom.quotientKerEquivOfSurjective hq
  refine ⟨e.symm.toRingHom.comp φ, fun o x => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [RingEquiv.eq_symm_apply]
  exact Iff.rfl
end GlobalTheory.CompanionTheory.TowerEx
