-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.forward
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:59:47.743689+00:00
-- url     : https://prove2.me/submissions/52bc34e2-960b-4146-a39e-46ecc21cfc23

import Definitions.hex_34.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CoeffOfSpan
import Definitions.hex_6d.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsAdmissibleIntegralBasisChangeOne
import Theorems.hex_e3.hex_80.Thm_Formalism_L2_SG_Pf_Cnt_R3_UU_eq
import Theorems.hex_21.hex_fe.Thm_Formalism_L2_SG_Pf_Cnt_R3_blat_eq
import Theorems.hex_a4.hex_b0.Thm_Formalism_L2_SG_Pf_Cnt_R3_mplus1_loc
import Theorems.hex_0b.hex_9b.Thm_Formalism_L2_SG_Pf_Cnt_R3_loc_BB_ng
import Theorems.hex_a3.hex_99.Thm_Formalism_L2_SG_Pf_Mplus_eq_MplusInt
import Theorems.hex_83.hex_43.Thm_Formalism_L2_SG_Pf_UU_eq
import Theorems.hex_9b.hex_4b.Thm_Formalism_L2_SG_Pf_eq_of_locP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {F' : LFlag (VS D) D.R.rS T'}
  {Λ : Submodule (𝓞 D.host.E) (VS D).V}
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution {Z : MatZ D} (hz : F'.zt = F'.fl.z) (hR : IsRowLat D F0 Λ) (hE : F' ∈ EZ T' F0 Λ Z) :
    Λ ⊓ (UPair D F0 F').restrictScalars (𝓞 D.host.E) = BB D F0 F' := by
  obtain ⟨-, ⟨-, -, hL, hF⟩, hX0⟩ := hR
  obtain ⟨⟨hL', -, -⟩, h1, ⟨ξ, hξ, hgen⟩, ⟨hF', hX1⟩, -⟩ := hE
  rw [← blat_eq hX0 hX1 hz]
  apply Formalism.L2.SG.Pf.eq_of_locP
  intro P
  have := P.isPrime
  by_cases hg : ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal
  · rw [(hgen P).1 hg, Formalism.L2.SG.Pf.Mplus_eq_MplusInt hL hF hL' hF' P hg ξ hξ,
      ← Formalism.L2.SG.Pf.Mplus_eq_MplusInt hL hF hL' hF' P hg 1 h1, mplus1_loc hX0 P.asIdeal hg]
  · rw [(hgen P).2 hg, UU_eq hX0 hX1 hz, ← loc_BB_ng D F0 F' P.asIdeal hg]
end Formalism.L2.SG.Pf.Cnt.R3
