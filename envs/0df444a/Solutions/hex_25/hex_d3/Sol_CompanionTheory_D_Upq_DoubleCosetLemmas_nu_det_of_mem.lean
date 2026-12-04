-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.nu_det_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:53:54.687885+00:00
-- url     : https://prove2.me/submissions/6c5eb9e6-a315-4aff-a1bd-214ac46ef9d5

import Definitions.hex_14.hex_8c.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterCongrOfTame
import Definitions.hex_43.hex_fa.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_NeZeroOfIsUnifV
import Theorems.hex_1d.hex_11.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_v_det_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
variable {ν : (Cv v)ˣ →* ℂˣ} {z : ℂˣ}
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
theorem _root_.solution (hν : ¬ IsRam v ν) {k : GL (Fin n) (Cv v)} (hk : k ∈ KGL v n) :
    ν (GeneralLinearGroup.det k) = 1 := by
  by_contra h
  exact hν ⟨GeneralLinearGroup.det k, by
    rw [GeneralLinearGroup.val_det_apply]; exact v_det_of_mem hk, h⟩
end CompanionTheory.D.Upq.DoubleCosetLemmas
