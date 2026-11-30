-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.h_a2det_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:10.344381+00:00
-- url     : https://prove2.me/submissions/95ddd9d1-0783-442f-9610-3edaa5f12db6

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_98.hex_cc.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_HNd
import Theorems.hex_91.hex_3a.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_X_iso
import Theorems.hex_1f.hex_de.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthXplus
import Theorems.hex_26.hex_77.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthX
import Theorems.hex_d6.hex_34.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Th_le_Hp
import Theorems.hex_0a.hex_b9.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Th___le_Hp_30e5666f760f
import Theorems.hex_a8.hex_e8.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_M_eq
import Theorems.hex_19.hex_46.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Thp_le_La
import Theorems.hex_16.hex_69.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Th___sup_X_694fc6f85313
import Theorems.hex_7d.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_le_span
import Theorems.hex_f5.hex_e5.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_span_La
import Theorems.hex_3c.hex_88.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_span_le
import Theorems.hex_fb.hex_ca.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_latDet_shift
import Theorems.hex_dd.hex_c8.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_latDet_pos
import Theorems.hex_13.hex_20.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_det_proj_aniso
import Theorems.hex_31.hex_32.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_latDet_Psi
import Theorems.hex_e6.hex_8f.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_La_fg
import Theorems.hex_31.hex_f7.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_Hp_aniso
import Theorems.hex_02.hex_2b.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_Hp_inf_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hΛ : Submodule.IsLattice E Λ) (hg : 0 < g) (hz : IsLift Λ F) (hz' : IsLift Λ F')
    (hz'' : IsLift Λ F'') (hG' : Gval F F' ≠ 0) (hG'' : Gval F F'' ≠ 0)
    (hP : IsPair Λ F F' F'' β g) (hPos : PosX F) {W : Submodule E S.V} {k : ℕ} (hW : WHypG F W k) :
    latDet S (Mlat Λ F F' F'' β g) ^ 2 =
      latDet S (La Λ g F F') * latDet S (La Λ g F F'') /
        (latDet S (Psi Λ F F' F'' β W (La Λ g F F')) * latDet S (Psi Λ F F' F'' β W (La Λ g F F''))) := by
  have hU' : HU Λ F F' := a_HU Λ hΛ F F' hz.2 hz'.2
  have hU'' : HU Λ F F'' := a_HU Λ hΛ F F'' hz.2 hz''.2
  have hN' : HNd F F' := a_HNd F F' hG'
  have hN'' : HNd F F'' := a_HNd F F'' hG''
  have s' := (g_span_La Λ F F' g hΛ (c_Thp_le_La hU')).1
  have s'' := (g_span_La Λ F F'' g hΛ (c_Thp_le_La hU'')).1
  have hL' : La Λ g F F' ≤ toO S (Hp Λ F F') := s' ▸ g_le_span _
  have hL'' : La Λ g F F'' ≤ toO S (Hp Λ F F'') := s'' ▸ g_le_span _
  have A : latDet S (La Λ g F F') = latDet S (Mlat Λ F F' F'' β g) *
      latDet S (h_Pr (La Λ g F F') (Hp Λ F F') (Th Λ F F' F'' β)) :=
    h_det_proj_aniso c_Th_le_Hp (h_Hp_aniso hU' hN' hPos) (h_La_fg hΛ hg hz hz' hG') s'
  have B : latDet S (La Λ g F F'') = latDet S (Mlat'' Λ F F' F'' β g) *
      latDet S (h_Pr (La Λ g F F'') (Hp Λ F F'') (Th'' Λ F F' F'' β)) :=
    h_det_proj_aniso c_Th''_le_Hp (h_Hp_aniso hU'' hN'' hPos) (h_La_fg hΛ hg hz hz'' hG'') s''
  have hM' : Mlat Λ F F' F'' β g ≤ toO S (Hp Λ F F') := inf_le_left.trans hL'
  have hM'' : Mlat'' Λ F F' F'' β g ≤ toO S (Hp Λ F F'') := inf_le_left.trans hL''
  have C : latDet S (Mlat Λ F F' F'' β g) = latDet S (Mlat'' Λ F F' F'' β g) := by
    refine h_latDet_shift (c_X_iso F) (hM'.trans (c_Hp_orthX Λ hU')) ?_ (hM''.trans (c_Hp_orthX Λ hU'')) ?_
      (c_M_eq hP)
    · rw [eq_bot_iff, ← h_Hp_inf_X hU' hN']
      exact inf_le_inf_right _ (h_span_le hM')
    · rw [eq_bot_iff, ← h_Hp_inf_X hU'' hN'']
      exact inf_le_inf_right _ (h_span_le hM'')
  have D' := h_latDet_Psi (Λ := Λ) (F' := F') (F'' := F'') (β := β) hW (c_Hp_orthXplus Λ hU')
    (h_Hp_inf_X hU' hN') c_Th_le_Hp rfl hL'
  have D'' := h_latDet_Psi (Λ := Λ) (F' := F') (F'' := F'') (β := β) hW (c_Hp_orthXplus Λ hU'')
    (h_Hp_inf_X hU'' hN'') c_Th''_le_Hp c_Th''_sup_X hL''
  rw [D', D'', A, B, ← C]
  have p1 := h_latDet_pos (h_Pr (La Λ g F F') (Hp Λ F F') (Th Λ F F' F'' β))
  have p2 := h_latDet_pos (h_Pr (La Λ g F F'') (Hp Λ F F'') (Th'' Λ F F' F'' β))
  field_simp
end Formalism.MainNotions.LatticeGluingRadicals
