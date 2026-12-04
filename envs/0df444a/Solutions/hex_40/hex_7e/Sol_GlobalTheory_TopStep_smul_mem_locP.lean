-- Prove2me | solution 1 for GlobalTheory.TopStep.smul_mem_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:50:21.308212+00:00
-- url     : https://prove2.me/submissions/4720b04d-9490-43f7-8709-26c4328f72cb

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.TopStep
theorem _root_.solution {N : Submodule (𝓞 E) (Sp E n)} {a : E} (ha : IntAt P a) {x : Sp E n} (hx : x ∈ localization₂ P.asIdeal N) :
    a • x ∈ localization₂ P.asIdeal N := by
  obtain ⟨r, s, hs, h⟩ := ha
  obtain ⟨s', hs', h'⟩ := (mem_locP P N x).1 hx
  refine (mem_locP P N _).2 ⟨s * s', fun hm => (P.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have : (s * s') • a • x = r • s' • x := by
    rw [← algebraMap_smul E (s * s'), ← algebraMap_smul E r, ← algebraMap_smul E s', smul_smul, smul_smul, map_mul, ← h]
    congr 1
    ring
  rw [this]
  exact N.smul_mem r h'
end GlobalTheory.TopStep
