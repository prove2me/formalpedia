-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCmpLiftDesc.vsp_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:39:33.675477+00:00
-- url     : https://prove2.me/submissions/14d31f60-1301-48d2-af20-f7d286dcabfd

import Definitions.hex_3f.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLift
import Definitions.hex_f0.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLiftDesc
import Theorems.hex_dd.hex_8a.Thm_Formalism_MainNotions_G_CmpJ_PCmpLiftDesc_dw_span
import Theorems.hex_90.hex_f5.Thm_Formalism_MainNotions_G_CmpJ_PCmpLiftDesc_span_prod_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCmpLiftDesc
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Module Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PCard Formalism.MainNotions.G.CmpJ.PRankGe Formalism.MainNotions.G.CmpJ.PInvLe Formalism.MainNotions.G.CmpJ.PFormsCl Formalism.MainNotions.G.CmpJ.PCmpLift
variable {LL K : Type} [Field LL] [Field K] (e : LL →+* K)
namespace Formalism.MainNotions.G.CmpJ.PCmpLiftDesc
theorem _root_.solution {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) :
    Vsp K lam0 ≤ Submodule.span K (MvPolynomial.map e '' (Vsp LL lam0 : Set (MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) LL))) := by
  have hM : ∀ s : Fin n', (if Antitone (lamAt lam0 s) then Formalism.GradedWeylDivisibility.dualWeyl K (m + 1) (m + 1) (nuOf (lamAt lam0 s)) else ⊥) ≤
      Submodule.span K (MvPolynomial.map e '' (((if Antitone (lamAt lam0 s) then
        Formalism.GradedWeylDivisibility.dualWeyl LL (m + 1) (m + 1) (nuOf (lamAt lam0 s)) else ⊥ : Submodule LL _)) : Set (MvPolynomial (Fin (m + 1) × Fin (m + 1)) LL))) := by
    intro s
    split_ifs
    · exact dw_span e _
    · exact bot_le
  exact span_prod_le e (σ := fun _ => Fin (m + 1) × Fin (m + 1)) (fun s v => (s, v)) _ _ hM
end Formalism.MainNotions.G.CmpJ.PCmpLiftDesc
