-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.C3.Fl.iota_leviEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:16:02.647583+00:00
-- url     : https://prove2.me/submissions/b32c5d32-2051-4abe-9fe9-89087499be7e

import Definitions.hex_67.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_FlDefs
import Definitions.hex_0f.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_AwayPartMulIotaWPart
import Theorems.hex_ca.hex_af.Thm_PositivityTheory_Rg_Rs_C3_Fl_cornerGL_leviEmb
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.C3 PositivityTheory.Rg.Rs.C3.Fl
variable {E : Type} [Field E] [NumberField E]
variable {N : ℕ} {w : HeightOneSpectrum (𝓞 E)}
variable {c : ℕ} {n : Fin c → ℕ} (h : ∑ i, n i = N)
namespace PositivityTheory.Rg.Rs.C3.Fl
theorem _root_.solution (x : ∀ i, GL (Fin (n i)) (w.adicCompletion E)) :
    iota N w (leviEmb (w.adicCompletion E) (stdBlocks n h) x) =
      leviEmb (Ad E) (stdBlocks n h) fun i => iota (n i) w (x i) := by
  change cornerGL N (sFin E) (cornerGL N (sLoc E w) _) = _
  rw [cornerGL_leviEmb, cornerGL_leviEmb]
  rfl
end PositivityTheory.Rg.Rs.C3.Fl
