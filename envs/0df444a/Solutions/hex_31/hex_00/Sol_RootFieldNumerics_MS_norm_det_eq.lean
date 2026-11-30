-- Prove2me | solution 1 for RootFieldNumerics.MS.norm_det_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:21:17.343127+00:00
-- url     : https://prove2.me/submissions/57cc06d6-2485-4a4c-929a-8b4a29a94407

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_96.hex_56.Def_Development_WeilBound_CoreStatements_FlagImmersions_NormDetEq
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open RootFieldNumerics.MS
namespace RootFieldNumerics.MS
theorem _root_.solution {r s : ℕ} {Γ : Matrix (Fin r) (Fin r) ℂ} (hΓ : Γ.PosDef) (h : s ≤ r) :
    ‖(Γ.submatrix (Fin.castLE h) (Fin.castLE h)).det‖ = leadMinor Γ s := by
  have h1 := (hΓ.submatrix (Fin.castLE_injective h)).det_pos
  unfold leadMinor
  rw [dif_pos h]
  exact (Complex.re_eq_norm.2 h1.le).symm
end RootFieldNumerics.MS
