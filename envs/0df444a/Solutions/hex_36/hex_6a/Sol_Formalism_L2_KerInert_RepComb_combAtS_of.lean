-- Prove2me | solution 1 for Formalism.L2.KerInert.RepComb.combAtS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:22.309072+00:00
-- url     : https://prove2.me/submissions/2cfed20f-7646-4ddf-ba8e-c128e8062466

import Definitions.hex_bb.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepComb
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Theorems.hex_1f.hex_09.Thm_Formalism_L2_KerInert_RepComb_combined_kernel_scaled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepComb
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.KerInert.RepComb
theorem _root_.solution {p : ℕ} [Fact p.Prime] (X : Formalism.MainNotions.FormalGroupSystem.Sys p) [IsFractionRing X.G.O X.G.Kf]
    (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (D : D7) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
    (χ : TaylorLogMetric.IdE D → ℂ) (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ) (lam : TaylorLogMetric.Qbar →+* ℂ_[p])
    (S : Finset ℕ) (hS : SNum S cl) (hp : p ∉ S)
    (large₂ : ∀ j, X.Lt j → X.Lt (j + 1) → Submodule (𝓞 D.host.E) (Fin ((X.Pj j).m + 1) → D.host.E))
    (Lg' : ∀ j, X.Lt j → X.Lt (j + 1) → Submodule (𝓞 D.host.E) (Fin ((X.Pj (j + 1)).m + 1) → D.host.E))
    (Ξ : ∀ j, X.Lt j → X.Lt (j + 1) → Formalism.L2.Col.HomE D.host.E ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) → ℂ)
    (hΞ : ∀ j La La' x, IntOff S (Ξ j La La' x))
    (h : ∀ j (L0 : X.Lt j), L0 ∈ Formalism.L2.G.Pend.repOf X.Lv hfin j → ∀ La' : X.Lt (j + 1), (X.Pj (j + 1)).IsLatTup La'.2 →
      TaylorLogMetric.admitted D _ _ (large₂ j L0 La') (Lg' j L0 La') ∧
        LatInt (hK D cc δ _ _) (Real.sqrt D.host.d / 2) (lamK cc δ (large₂ j L0 La') (Lg' j L0 La')) ∧
        FinIdx cc δ SS cl (large₂ j L0 La') (Lg' j L0 La') ∧ LamIn cc δ (large₂ j L0 La') (Lg' j L0 La') ∧
        AlgTr B χ (large₂ j L0 La') (Lg' j L0 La') p) :
    Rep.CombAt X hfin D large₂ Lg'
      (fun j La La' => Formalism.L2.PairingIndexBounds.F.serP lam (Formalism.L2.PairingIndexBounds.F.kerTh B χ SS cl (large₂ j La La') (Lg' j La La') (Ξ j La La')))
      B.tor (B.eNat χ) lam := by
  intro j L0 h0 La' hL'
  obtain ⟨hA, hL, hF, hLa, hG⟩ := h j L0 h0 La' hL'
  exact ⟨hA, combined_kernel_scaled D cc δ B χ _ _ SS cl _ _ _ S p lam hA hL hF hS (hΞ j L0 La') hp hLa hG⟩
end Formalism.L2.KerInert.RepComb
