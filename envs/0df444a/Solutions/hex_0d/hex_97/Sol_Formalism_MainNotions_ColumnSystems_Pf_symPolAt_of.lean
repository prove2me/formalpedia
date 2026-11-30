-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.symPolAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:24:18.560716+00:00
-- url     : https://prove2.me/submissions/be4be2b4-f509-4d24-ad34-16f005a76147

import Definitions.hex_4e.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_WeightWLet
import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
import Definitions.hex_b9.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FactorialExponentEqProd
import Definitions.hex_b3.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymbolFormOfOrthogonality
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_53.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_TD_wLet
import Theorems.hex_98.hex_b0.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioBlock_wh
import Theorems.hex_1d.hex_0a.Thm_Formalism_MainNotions_ColumnSystems_Pf_natPartSum
import Theorems.hex_c7.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_weight_wLet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ}
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 1 X)
    (hO : OPlusAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) : SymPolAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  classical
  intro X _ O _ _ hD1 hH hc mm β hβ s hs
  have St := hstd X hD1 hH hc
  unfold Pol
  rw [mem_restrictSupport_iff]
  intro μ hμ x
  have hwh : IsWeightedHomogeneous (wLet X x) (symFam (KK O) X.p C0 CE1 CE2 X β s)
      (∑ j, TD C0 CE1 CE2 X j (β j) (wLet X x)) :=
    IsWeightedHomogeneous.prod _ _ _ (fun j _ => ioBlock_wh C0 CE1 CE2 X j O mm (β j) (wLet X x) (fun _ _ _ => rfl)
      (fun _ => rfl) rfl (s j) (hs j))
  have h1 := hwh (mem_support_iff.1 (Finset.mem_coe.1 hμ))
  rw [weight_wLet] at h1
  rw [h1, Finset.sum_congr rfl fun j _ => TD_wLet C0 CE1 CE2 X j x (β j) (hβ j) (hO X hD1 hH hc j (β j) (hβ j)),
    ← natPartSum X.TT St.seg2 (fun s => if s = x.1.val then hhDegs X.TT X.aT X.bT x else 0), Finset.sum_ite_eq',
    if_pos x.1.2]
end Formalism.MainNotions.ColumnSystems.Pf
