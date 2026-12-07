-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.shrink
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:17:37.794536+00:00
-- url     : https://prove2.me/submissions/02240823-d8b3-449b-a753-76008c33bcc8

import Definitions.hex_7a.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_HodgeTateFromSandwich
import Definitions.hex_e6.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_Shrink
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_05.hex_7c.Thm_GlobalTheory_WeilDeligne_WDRep_conj_N
import Theorems.hex_20.hex_9e.Thm_UpperTheory_V_Hi_GlAx_conj_Kc
import Theorems.hex_05.hex_3c.Thm_UpperTheory_V_Hi_GlAx_conj_N
import Theorems.hex_f0.hex_e7.Thm_UpperTheory_V_Hi_GlAx_conj_Nm
import Theorems.hex_75.hex_53.Thm_UpperTheory_V_Hi_GlAx_low_sub_one
import Theorems.hex_04.hex_70.Thm_UpperTheory_V_Hi_GlAx_mem_Kc
import Theorems.hex_f7.hex_2e.Thm_UpperTheory_V_Hi_GlAx_up_sub_one
import Theorems.hex_b5.hex_05.Thm_UpperTheory_V_Hi_GlAx_val_div_ord
import Theorems.hex_6b.hex_94.Thm_UpperTheory_V_Hi_GlAx_val_zpow
import Theorems.hex_d7.hex_c5.Thm_UpperTheory_V_Lev_Cmp_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob
private theorem vo {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (x : kˣ) :
    valuation k (x : k) = uniformizer k ^ ord k x := by
  have h1 := GlAx.val_div_ord x
  have h2 := GlAx.val_zpow (k := k) (ord k x)
  have e : (x : k) = ((x / unif k ^ ord k x : kˣ) : k) * ((unif k ^ ord k x : kˣ) : k) := by
    rw [← Units.val_mul, div_mul_cancel]
  rw [e, map_mul, h1, h2, one_mul]
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob
namespace UpperTheory.V.Z.Sym.Sig
theorem _root_.solution : UpperTheory.V.Z.Sym.Sig.Shrink := by
  intro k _ _ _ _ n d hd m
  set a : Fin n → ℤ := fun i => ord k (d i) with ha
  have hv : ∀ i, valuation k (d i : k) = uniformizer k ^ a i := fun i => vo (d i)
  have hlt : ∀ i j : Fin n, i < j → a j < a i := by
    intro i j hij
    have h := hd i j hij
    rw [hv, hv] at h
    exact (zpow_right_strictAnti₀ GlAx.unif_pos ValuativeRel.uniformizer_lt_one).lt_iff_gt.1 h
  have hanti : Antitone a := by
    intro i j hij
    rcases hij.lt_or_eq with h | h
    · exact (hlt i j h).le
    · rw [h]
  have hv' : ∀ i, valuation k ((d⁻¹) i : k) = uniformizer k ^ (-a i) := by
    intro i
    rw [Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv₀, hv, _root_.zpow_neg]
  refine ⟨fun x hx hxm => ?_, fun c y hy hym => ?_⟩
  · have hx' : x ∈ unipB k (Fin n) ⊓ KO k (Fin n) := hx
    refine Subgroup.mem_inf.2 ⟨GlAx.conj_N hv hanti hx, ?_⟩
    rw [GlAx.mem_Kc] at hxm ⊢
    refine GlAx.conj_Kc (c' := ((m + 1 : ℕ) : ℤ)) (Subgroup.mem_inf.1 hx').1 hxm d a hv ?_
    intro i j
    rcases le_or_gt j i with h | h
    · exact Or.inl fun z hz => GlAx.up_sub_one hz h
    · right
      have := hlt i j h
      push_cast
      omega
  · have hy' : y ∈ Subgroup.comap (GlobalTheory.CuspRep.invT n k) (unipB k (Fin n)) ⊓ Kc k n (c + 1) := hy
    have e1 : (dg d)⁻¹ = diagT k (Fin n) d⁻¹ := (map_inv _ _).symm
    have e2 : dg d = (diagT k (Fin n) d⁻¹)⁻¹ := by
      rw [← map_inv, inv_inv]
    rw [e1, e2]
    refine Subgroup.mem_inf.2 ⟨GlAx.conj_Nm (a := fun i => -a i) hv' (c := c) (c' := c) ?_ hy, ?_⟩
    · intro i j h
      have := hlt j i h
      omega
    · rw [GlAx.mem_Kc] at hym ⊢
      refine GlAx.conj_Kc (c' := ((m + 1 : ℕ) : ℤ)) (Subgroup.mem_inf.1 hy').1 hym d⁻¹
        (fun i => -a i) hv' ?_
      intro i j
      rcases le_or_gt i j with h | h
      · exact Or.inl fun z hz => GlAx.low_sub_one hz h
      · right
        have := hlt j i h
        push_cast
        omega
end UpperTheory.V.Z.Sym.Sig
