-- Prove2me | solution 2 for GlobalTheory.exists_isAmpleLB_tens_lbPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:21.455023+00:00
-- url     : https://prove2.me/submissions/7cdb7ef4-71dc-41a4-b163-ccb76a5eb810

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_59.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsAmpleTensorAmplePowProjective
import Theorems.hex_da.hex_09.Thm_GlobalTheory_IsAmpleLB_eventually_isAmpleLB_tens_lbPow_succ
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (k : Type) [Field k] [Infinite k] (X : Scheme.{0}) [Algebra k Γ(X, ⊤)], IsProjOver (strHom k X) → ∀ A N : LB X, IsAmpleLB A → N.IsLB → ∃ c : ℕ, 1 ≤ c ∧ IsAmpleLB (tens N (lbPow A c)) := by
  intro k _ _ X _ _ A N hA hN
  obtain ⟨n, hn⟩ := (hA.eventually_isAmpleLB_tens_lbPow_succ hN).exists
  exact ⟨n + 1, Nat.succ_pos n, hn⟩
end GlobalTheory
