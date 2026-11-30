-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Model.det_gramHead_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:00:26.073642+00:00
-- url     : https://prove2.me/submissions/746599b2-0bf4-4b4f-96b1-cec060fc8f55

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Model
open Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.Model
theorem _root_.solution {N j k : ℕ} {g : Matrix (Fin N) (Fin N) ℂ} (hg : InFlagDomain N j g)
    (hk : k ≤ N - j) : (gramHead (sigForm N j) k g).det ≠ 0 := by
  let e : {a : Fin N // (a : ℕ) < k} → {a : Fin N // (a : ℕ) < N - j} := fun a => ⟨a.1, lt_of_lt_of_le a.2 hk⟩
  have he : Function.Injective e := fun a b h => Subtype.ext (congrArg Subtype.val h : (e a).1 = (e b).1)
  have h1 : (-gramHead (sigForm N j) k g).PosDef := by
    have h0 : -gramHead (sigForm N j) k g = (-gramHead (sigForm N j) (N - j) g).submatrix e e := by
      ext a b; simp only [gramHead, Matrix.neg_apply, submatrix_apply, e]
    rw [h0]; exact Matrix.PosDef.submatrix hg.2 he
  have h2 := h1.det_pos.ne'
  rw [det_neg] at h2
  exact right_ne_zero_of_mul h2
end GlobalTheory.CompanionTheory.Ar.PB.Model
