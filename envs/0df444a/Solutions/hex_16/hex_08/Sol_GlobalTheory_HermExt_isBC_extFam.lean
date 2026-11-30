-- Prove2me | solution 1 for GlobalTheory.HermExt.isBC_extFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:38:36.676774+00:00
-- url     : https://prove2.me/submissions/05a979b5-3efb-4c86-bca1-9c89a851d9dc

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFamilyBaseChangeExists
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
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HermExt
open Matrix
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {m : ℕ}
namespace GlobalTheory.HermExt
theorem _root_.solution (h : HermFam K (Fin m → K)) : IsBC h (extFam (K' := K') h) := by
  intro σ i j
  have e : ∀ j : Fin m, (fun k => σ ((Pi.single j (1 : K') : Fin m → K') k)) = Pi.single j 1 := by
    intro j; funext k; by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_apply, hk]
  show extForm h σ _ _ = _
  simp only [extForm, e]
  simp [stdGram, Matrix.mulVec_single_one, dotProduct, Pi.single_apply]
end GlobalTheory.HermExt
