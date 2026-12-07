-- Prove2me | solution 1 for GlobalTheory.ProjFml.nonempty_iso_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:03:35.122869+00:00
-- url     : https://prove2.me/submissions/a2b904bc-5fdb-4920-b05d-d6f3a4ae3559

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistHomModuleIsoStatement
import Definitions.hex_5b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardHomAdjunctionIsoStatement
import Definitions.hex_6d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardTwistHomDualIso
import Theorems.hex_df.hex_b7.Thm_GlobalTheory_DualPull_isIso_theta
import Theorems.hex_ae.hex_d4.Thm_GlobalTheory_T_pushforward_hom_adjunction_iso
import Theorems.hex_3e.hex_d0.Thm_GlobalTheory_T_twist_hom_module_iso
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_0b.hex_16.Thm_GlobalTheory_VB_IsVB_isIso_toBidual_of_local_frames
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjFml
namespace GlobalTheory.ProjFml
theorem _root_.solution (X Y : Scheme.{0}) (ρ : Y ⟶ X) (E : X.Modules) (r : ℕ) (h : IsVB E r)
    (M : LB Y) :
    Nonempty ((Scheme.Modules.pushforward ρ).obj (twist ((Scheme.Modules.pullback ρ).obj E) M) ≅
      homMod (dual E) ((Scheme.Modules.pushforward ρ).obj (twist (structureModule Y) M))) := by
  have := h.isIso_toBidual_of_local_frames
  have hθ : IsIso (DualPull.theta ρ (dual E)) := DualPull.isIso_theta ρ h.dual
  let e₁ : (Scheme.Modules.pullback ρ).obj E ≅
      homMod ((Scheme.Modules.pullback ρ).obj (dual E)) (structureModule Y) :=
    (Scheme.Modules.pullback ρ).mapIso (asIso (cartierDualToBidual E)) ≪≫
      @asIso _ _ _ _ (DualPull.theta ρ (dual E)) hθ
  obtain ⟨e₂⟩ := GlobalTheory.T.twist_hom_module_iso Y ((Scheme.Modules.pullback ρ).obj (dual E)) (structureModule Y) M
  obtain ⟨e₃⟩ := GlobalTheory.T.pushforward_hom_adjunction_iso X Y ρ (dual E) (twist (structureModule Y) M)
  exact ⟨(Scheme.Modules.pushforward ρ).mapIso ((twistFunctor M).mapIso e₁ ≪≫ e₂) ≪≫ e₃⟩
end GlobalTheory.ProjFml
