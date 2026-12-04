-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.IdBlocks.idOffBlocks_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:58:47.057167+00:00
-- url     : https://prove2.me/submissions/2acfe3ac-35ed-460a-9a83-56a2f839debf

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Theorems.hex_aa.hex_6d.Thm_Formalism_L2_SG_TermOp_IdBlocks_oot_off_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.TermOp.IdBlocks
theorem _root_.solution (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
    (hFE : FundExists X u u' F0 F0' what₂ rows') (hOI : OOIntAll X u u' F0 F0' what₂ rows')
    (hHf : X.muH u Set.univ ≠ ⊤) (hC : IdOffConj F0 F0' what₂ rows' (X := X))
    (hI : IdOffIneq F0 F0' what₂ rows' (X := X)) (hR : IdOffRO F0 F0' what₂ rows' (X := X)) :
    IdOffBlocks F0 F0' cs cs' FdN FdN' := by
  intro hu ρ ρ'
  have hz : (fun t : {t : GTerm X u u' F0 F0' what₂ rows' // t.isId} => blk cs cs' FdN FdN' t.1 ρ ρ') =
      fun _ => 0 := by
    funext t
    have hΩ : IsSFund X.B.I (ROinf t.1) (FundOf t.1) := by
      have h := hFE t.1
      unfold FundOf
      rw [dif_pos h]
      exact h.choose_spec
    obtain ⟨hS, hN⟩ := hC hu t.1 t.2
    obtain ⟨hRc, hRm, hRi, hRN⟩ := hR hu t.1 t.2
    have h0 := oot_off_eq_zero t.1 hΩ (hOI t.1) hHf hS hN (hI hu t.1 t.2) hRc hRm hRi hRN
    unfold blk
    split_ifs
    · rw [h0, smul_zero, smul_zero]
    · rfl
  rw [hz]
  exact hasSum_zero
end Formalism.L2.SG.TermOp.IdBlocks
