-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DefLatBC.lvlIdem_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:56.415969+00:00
-- url     : https://prove2.me/submissions/4c84ded1-b4aa-4834-8a39-619402d5738d

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
import Theorems.hex_06.hex_3a.Thm_GlobalTheory_Mem_R3_DefLatBC_gaMat_sum_single
import Theorems.hex_51.hex_c2.Thm_GlobalTheory_Mem_R3_DefLatBC_sum_baseChange
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [NumberField K] [StarRing K] [Field K'] [NumberField K'] [StarRing K']
  {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G'] {Pl0 Pl0' : Type}
variable (φ : K →+* K') (e : G ≃* G') (S : CSD K) (r : Representation K G S.Forms) (S' : CSD K') (r' : Representation K' G' S'.Forms)
  (C : Matrix (Fin S'.dim) (Fin S.dim) K') (hact : ∀ g : G, S'.actMat r' (e g) * C = C * (S.actMat r g).map φ)
include hact
namespace GlobalTheory.Mem.R3.DefLatBC
theorem _root_.solution (P : Subgroup G) (ψ : P →* Kˣ) (ψ' : P.map e.toMonoidHom →* K'ˣ)
    (hψ : ∀ h : P, ((ψ' ⟨e h, Subgroup.mem_map_of_mem e.toMonoidHom h.2⟩ : K'ˣ) : K') = φ (ψ h : K)) :
    S'.gaMat r' (lvlIdem (P.map e.toMonoidHom) ψ') * C = C * (S.gaMat r (lvlIdem P ψ)).map φ := by
  classical
  unfold lvlIdem
  rw [gaMat_sum_single, gaMat_sum_single, ← sum_baseChange φ e S r S' r' C hact]
  congr 1
  symm
  have hc : Nat.card (P.map e.toMonoidHom) = Nat.card P :=
    (Nat.card_congr (P.equivMapOfInjective e.toMonoidHom e.injective).toEquiv).symm
  refine Fintype.sum_equiv (P.equivMapOfInjective e.toMonoidHom e.injective).toEquiv _ _ fun t => ?_
  have h1 : (P.equivMapOfInjective e.toMonoidHom e.injective).toEquiv t = ⟨e t, Subgroup.mem_map_of_mem e.toMonoidHom t.2⟩ := rfl
  rw [h1, hc, map_inv, map_inv, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, hψ]
  simp
end GlobalTheory.Mem.R3.DefLatBC
