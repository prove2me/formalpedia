-- Prove2me | Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
-- name    : Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:44:56.922486+00:00
-- url     : https://prove2.me/theorems/21f12427-36f6-50ef-aa1c-682c427bbedb
-- title:
--   Proof Row Tie Vals E
-- statement:
--   Definitions and structural lemmas for Proof Row Tie Vals E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsE.lean

import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Theorems.hex_bc.hex_94.Thm_Formalism_BaseCaseIdentities_HasWt_add
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_a8.hex_27.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_act
import Theorems.hex_e1.hex_8d.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_add
import Theorems.hex_2d.hex_a7.Thm_Formalism_L2_FormalSeriesBounds_VP_actAt_addAt
import Theorems.hex_cc.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_exAt
import Theorems.hex_e7.hex_40.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_pt
import Theorems.hex_fc.hex_1c.Thm_Formalism_L2_FormalSeriesBounds_VP_coordinateChange_comp1_intertwines_action
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_94.hex_83.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_add
import Theorems.hex_35.hex_ff.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_act
import Theorems.hex_85.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_add
import Theorems.hex_de.hex_ef.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_cc
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_18.hex_e9.Thm_Formalism_L2_FormalSeriesBounds_endoLog_holds
import Theorems.hex_b8.hex_31.Thm_P2M_Formalism_L2_FormalSeriesBounds_VP_addOf_eq__cf4b6669b69a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
namespace VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
section Defs
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
def eW (w : WVO (IS I0)) : Fin dd → C := (p w.1).e w.2.2
def tyW (w : WVO (IS I0)) : ZMod d := (p w.1).ty0 w.2.2
def zeK (κ : WVO (IS I0) → C) (m : Fin dd) : MvPowerSeries (WVO (IS I0)) C :=
  ∑ w, (κ w * eW Y p w m) • (MvPowerSeries.X w : MvPowerSeries (WVO (IS I0)) C)
def EK (κ : WVO (IS I0) → C) : Fin dd → MvPowerSeries (WVO (IS I0)) C := VP.exAt Y (zeK Y p κ)
def AA : Fin 2 × Fin dd → MvPowerSeries (WVO (IS I0)) C := VP.linPt Y (uS Y p)
def GK (κ : WVO (IS I0) → C) : Prop := GImg V (AA Y p) (EK Y p κ)
def HK (κ κ' : WVO (IS I0) → C) : MvPowerSeries (WVO (IS I0)) C := VP.hAt Y (EK Y p κ) (EK Y p κ')
def kCol (col : Fin 2) (w : WVO (IS I0)) : C := (p w.1).gm (tyW Y p w) col w.2.1
def lamAct (x : O) (w : WVO (IS I0)) : C := (p w.1).em (tyW Y p w) x
def lamG (o : Orb) (r s : Fin 2) (w : WVO (IS I0)) : C := if w.1 = o then (p w.1).gm (tyW Y p w) r s else 0
def lamG' (o : Orb) (r s : Fin 2) (w : WVO (IS I0)) : C :=
  if w.1 = o then (p w.1).gm (tyW Y p w + (p w.1).hd) r s else 0
end Defs
def ind (s : Orb × Fin 2) (w : WVO (IS I0)) : C := if (w.1, w.2.1) = s then 1 else 0
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
theorem cc_zeK (κ : WVO (IS I0) → C) (m : Fin dd) : MvPowerSeries.constantCoeff (zeK Y p κ m) = 0 := by
  simp [zeK]
theorem cc_EK (κ : WVO (IS I0) → C) (i : Fin dd) : MvPowerSeries.constantCoeff (EK Y p κ i) = 0 := by
  apply VP.cc_exAt
  intro m
  exact cc_zeK Y p κ m
theorem cc_AA (s : Fin 2 × Fin dd) : MvPowerSeries.constantCoeff (AA Y p s) = 0 := by
  obtain ⟨col, i⟩ := s
  exact cc_EK Y p (kCol Y p col) i
theorem EK_map {φ : Pt C 1 dd} (hφ : IsEndo Y φ) {lam : WVO (IS I0) → C}
    (hl : ∀ w, linAct φ (eW Y p w) = lam w • eW Y p w) (κ : WVO (IS I0) → C) :
    VP.mapAt φ (EK Y p κ) = EK Y p (lam * κ) := by
  funext i
  rw [show VP.mapAt φ (EK Y p κ) i = _ from
    endoLog_holds Y φ hφ.cc hφ.add (WVO (IS I0)) (zeK Y p κ) (cc_zeK Y p κ) i]
  show VP.exAt Y _ i = VP.exAt Y _ i
  congr 1
  funext m
  unfold zeK
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h := congrFun (hl w) m
  unfold linAct at h
  rw [Pi.smul_apply, smul_eq_mul] at h
  rw [Pi.mul_apply, mul_right_comm, ← h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem isEndo_act (x : O) : IsEndo Y (Y.B.A.act x) where
  int := Y.intAct x
  cc := Y.B.A.const x
  add := by
    simp only [VP.coordinateChange_comp1_intertwines_action, VP.addOf_eq']
    exact VP.actAt_addAt Y x (VP.cc_pt 0) (VP.cc_pt 1)
theorem EK_act (x : O) (κ : WVO (IS I0) → C) : VP.actAt Y x (EK Y p κ) = EK Y p (lamAct Y p x * κ) :=
  EK_map Y p (isEndo_act Y x) (fun w => (p w.1).e_eig w.2.2 x) κ
theorem GK.act (x : O) {κ : WVO (IS I0) → C} (h : GK Y p κ) : GK Y p (lamAct Y p x * κ) := by
  have h2 : GImg V (AA Y p) (VP.actAt Y x (EK Y p κ)) := by
    first
      | exact GImg.act (Y := Y) (cc_AA Y p) x h
      | exact GImg.act (Y := Y) x (cc_AA Y p) h
      | exact GImg.act (Y := Y) x h
  rw [EK_act] at h2
  exact h2
section Pack
variable {Y p} {γ γ' : Orb → Fin 2 → Fin 2 → Pt C 1 dd} (hs : SelfSep Y p) (hG : ∀ o, GmPack Y (p o) (γ o) (γ' o))
include hs hG
end Pack
section Pack2
variable {Y p} {γ γ' : Orb → Fin 2 → Fin 2 → Pt C 1 dd} (hs : SelfSep Y p) (hG : ∀ o, GmPack Y (p o) (γ o) (γ' o))
include hs hG
end Pack2
end VS
end Formalism.L2.FormalSeriesBounds


