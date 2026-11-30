-- Prove2me | solution 1 for PositivityTheory.Xgn.CharZeroFreeModule.conj_of_charpoly_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:03:57.619844+00:00
-- url     : https://prove2.me/submissions/201d2479-4180-4974-a31e-9d8420a5095e

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule
import Theorems.hex_97.hex_54.Thm_PositivityTheory_Xgn_CharZeroFreeModule_equiv_of_chi_eq
import Theorems.hex_e1.hex_ea.Thm_PositivityTheory_Xgn_CharZeroFreeModule_chi_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial
namespace PositivityTheory.Xgn.CharZeroFreeModule
theorem _root_.solution {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (f : Module.End k V) (g : Module.End k W) (hf : f.IsSemisimple) (hg : g.IsSemisimple)
    (h : f.charpoly = g.charpoly) : ∃ e : V ≃ₗ[k] W, ∀ v, e (f v) = g (e v) := by
  haveI : IsSemisimpleModule k[X] (Module.AEval' f) := hf
  haveI : IsSemisimpleModule k[X] (Module.AEval' g) := hg
  obtain ⟨e⟩ := equiv_of_chi_eq (k := k) _ (Module.AEval' f) (Module.AEval' g) rfl
    (by rw [chi_aeval, chi_aeval, h])
  refine ⟨(Module.AEval'.of f).trans ((e.restrictScalars k).trans (Module.AEval'.of g).symm),
    fun v => ?_⟩
  apply (Module.AEval'.of g).injective
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.restrictScalars_apply]
  rw [← Module.AEval'.X_smul_of, ← Module.AEval'.X_smul_of, map_smul,
    LinearEquiv.apply_symm_apply]
end PositivityTheory.Xgn.CharZeroFreeModule
