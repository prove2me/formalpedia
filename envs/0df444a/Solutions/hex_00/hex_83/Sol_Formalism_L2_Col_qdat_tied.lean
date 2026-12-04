-- Prove2me | solution 1 for Formalism.L2.Col.qdat_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:35:37.759285+00:00
-- url     : https://prove2.me/submissions/6595ebd1-8312-457b-8ba7-8315a3e49343

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Theorems.hex_af.hex_56.Thm_Formalism_L2_Col_mem_QE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.EigenvalueLevelCeiling
variable {X : Fields} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
variable {sel}
namespace Formalism.L2.Col
theorem _root_.solution (hsel : IsSel X sel) :
    QDat.TiedTo (⟨QE sel (mu : Chr X.F X.E X.K), fun P => resChar (mu : Chr X.F X.E X.K) P.1⟩ : QDat X) (mu : Chr X.F X.E X.K) where
  places := by
    intro v
    constructor
    · intro hv
      exact ⟨sel v, (mem_QE sel mu _).mpr ⟨v, hv, rfl⟩, hsel v⟩
    · rintro ⟨P, hP, e⟩
      obtain ⟨v', hv', rfl⟩ := (mem_QE sel mu P).mp hP
      have : v' = v := HeightOneSpectrum.ext ((hsel v').symm.trans e)
      exact this ▸ hv'
  res := fun _ => rfl
end Formalism.L2.Col
