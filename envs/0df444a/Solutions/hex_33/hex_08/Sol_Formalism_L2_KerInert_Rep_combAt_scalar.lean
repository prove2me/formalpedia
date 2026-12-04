-- Prove2me | solution 1 for Formalism.L2.KerInert.Rep.combAt_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:38:01.793582+00:00
-- url     : https://prove2.me/submissions/a253bf7e-4ec3-421f-a6e2-a3285fc0d13f

import Definitions.hex_6b.hex_f2.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRep
import Definitions.hex_7c.hex_c2.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_IteratedFDerivConstSmul
import Definitions.hex_ca.hex_82.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepScal
import Theorems.hex_3e.hex_63.Thm_Formalism_L2_KerInert_Rep_isComb_scalar
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Rep
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.MainNotions.FormalGroupSystem (Sys)
namespace Formalism.L2.KerInert.Rep
theorem _root_.solution {p : ℕ} [Fact p.Prime] (X : Sys p) (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (D : D7)
    (large₂ : ∀ j, X.Lt j → X.Lt (j + 1) → Submodule (𝓞 D.host.E) (Fin ((X.Pj j).m + 1) → D.host.E))
    (Lg' : ∀ j, X.Lt j → X.Lt (j + 1) → Submodule (𝓞 D.host.E) (Fin ((X.Pj (j + 1)).m + 1) → D.host.E))
    (T : Tor D) (e : FamE D) (lam : Qbar →+* ℂ_[p])
    (G : ∀ j, X.Lt j → X.Lt (j + 1) → VC D ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) → ℂ)
    (s : ∀ j, X.Lt j → X.Lt (j + 1) → ℂ) (k : ∀ j, X.Lt j → X.Lt (j + 1) → ℤ)
    (h : CombAt X hfin D large₂ Lg' (fun j La La' => pSer D lam (G j La La')) T e lam)
    (hs : ∀ j (L0 : X.Lt j), L0 ∈ Formalism.L2.G.Pend.repOf X.Lv hfin j → ∀ La' : X.Lt (j + 1),
      (X.Pj (j + 1)).IsLatTup La'.2 → s j L0 La' ∈ Qbar ∧ ‖(p : ℂ_[p]) ^ k j L0 La' * lamC lam (s j L0 La')‖ ≤ 1) :
    CombAt X hfin D large₂ Lg'
      (fun j La La' => ((p : ℂ_[p]) ^ k j La La') • pSer D lam (fun z => s j La La' * G j La La' z)) T e lam := by
  intro j L0 h0 La' hL'
  obtain ⟨hA, hC⟩ := h j L0 h0 La' hL'
  exact ⟨hA, isComb_scalar D T e lam _ hC (hs j L0 h0 La' hL').1 _ (hs j L0 h0 La' hL').2⟩
end Formalism.L2.KerInert.Rep
