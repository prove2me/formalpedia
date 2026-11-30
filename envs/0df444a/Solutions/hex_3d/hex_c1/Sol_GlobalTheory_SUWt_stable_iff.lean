-- Prove2me | solution 1 for GlobalTheory.SUWt.stable_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:23:53.182222+00:00
-- url     : https://prove2.me/submissions/615b7c22-334b-430b-9738-f445c1680aed

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtension
import Theorems.hex_ba.hex_c8.Thm_GlobalTheory_SUWt_KS_sub_SUset
import Theorems.hex_e1.hex_09.Thm_GlobalTheory_SUWt_Kset_decomp
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_SUWt_ext_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUWt
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {m : ℤ} {π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.SUWt
theorem _root_.solution (hn : 1 ≤ n) (he : Ext ε m π' π) (S : Submodule ℂ H) :
    Stable (Kset ε) π S ↔ Stable (KS ε) π' S := by
  constructor
  · intro h g hg v hv
    rw [← ext_eq he (KS_sub_SUset ε hg)]
    exact h g hg.1 v hv
  · intro h k hk v hv
    obtain ⟨z, hz, g, hg, rfl⟩ := Kset_decomp hn ε hk
    rw [he z hz g (KS_sub_SUset ε hg), ContinuousLinearMap.smul_apply]
    exact S.smul_mem _ (h g hg v hv)
end GlobalTheory.SUWt
