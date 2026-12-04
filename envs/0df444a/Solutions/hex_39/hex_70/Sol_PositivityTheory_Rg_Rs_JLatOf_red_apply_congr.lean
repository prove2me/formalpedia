-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.JLatOf.red_apply_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:05:20.387132+00:00
-- url     : https://prove2.me/submissions/95d9df23-0d83-4dd3-9ee2-3d6733f8b82f

import Definitions.hex_34.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_LatticeHeightZeroEq
import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_9c.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_RedApplyCongr
import Theorems.hex_2c.hex_86.Thm_Formalism_UG_P_tjcosets_bc_apply
import Theorems.hex_6f.hex_ba.Thm_Formalism_UG_P_tjcosets_iso_coe
import Theorems.hex_31.hex_83.Thm_Formalism_UG_P_tjcosets_red_iso
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Module
open Formalism.UG Formalism.UG.P
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JLatOf
open PositivityTheory.Rg.Rs
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {ϖ : w.adicCompletion E}
namespace PositivityTheory.Rg.Rs.JLatOf
theorem _root_.solution {N : ℕ} (κ κ' : GLint (Fin N) (Ov E w)) (a b : Fin N)
    (h : ((κ : GL (Fin N) (w.adicCompletion E)) : Matrix (Fin N) (Fin N) (w.adicCompletion E)) a b =
      ((κ' : GL (Fin N) (w.adicCompletion E)) : Matrix (Fin N) (Fin N) (w.adicCompletion E)) a b) :
    ((tjcosets_red (Ov E w) N κ : GL (Fin N) (Res E w)) : Matrix (Fin N) (Fin N) (Res E w)) a b =
      ((tjcosets_red (Ov E w) N κ' : GL (Fin N) (Res E w)) : Matrix (Fin N) (Fin N) (Res E w)) a b := by
  obtain ⟨g, rfl⟩ := (tjcosets_iso N (Ov E w)).surjective κ
  obtain ⟨g', rfl⟩ := (tjcosets_iso N (Ov E w)).surjective κ'
  rw [tjcosets_red_iso, tjcosets_red_iso, tjcosets_bc_apply, tjcosets_bc_apply]
  rw [tjcosets_iso_coe, tjcosets_iso_coe, tjcosets_bc_apply, tjcosets_bc_apply] at h
  congr 1
  exact Subtype.ext h
end PositivityTheory.Rg.Rs.JLatOf
