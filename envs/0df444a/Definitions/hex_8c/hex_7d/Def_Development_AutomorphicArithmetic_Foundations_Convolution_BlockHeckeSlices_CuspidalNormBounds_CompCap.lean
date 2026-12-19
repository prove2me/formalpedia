-- Prove2me | Definitions.hex_8c.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompCap
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompCap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T01:37:13.365486+00:00
-- url     : https://prove2.me/theorems/8c7d7dbe-ad93-59a2-b04d-c8b605849c2b
-- title:
--   Comp Cap
-- statement:
--   Definitions and structural lemmas for Comp Cap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/CompCap.lean

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_47.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_DatBasics
import Definitions.hex_48.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceUmg
import Definitions.hex_47.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceBound
import Definitions.hex_57.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceCap
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_29.hex_08.Thm_UpperTheory_ConvolutionTheory_BW_sliceBound
import Theorems.hex_82.hex_52.Thm_UpperTheory_ConvolutionTheory_BW_umgOps
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
namespace UpperTheory.ConvolutionTheory.BW
open GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin UpperTheory.V.Cm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {S : Set (Pl E)} {n r s : ℕ}
def relAlg (b : Blo S r) (s : ℕ) (t : ℝ) :
    Subalgebra ℂ (Module.End ℂ (Sm E s) × Module.End ℂ (Sm E (r + s))) where
  carrier := {p | ∀ (φ : Sm E (r + s)) (ψ : Sm E s), Umg φ → ψ.1 = slice b.f.1 t φ.1 →
    Umg (p.2 φ) ∧ (p.1 ψ).1 = slice b.f.1 t (p.2 φ).1}
  mul_mem' := fun {p q} hp hq φ ψ hφ h => hp _ _ (hq φ ψ hφ h).1 (hq φ ψ hφ h).2
  add_mem' := fun {p q} hp hq φ ψ hφ h => by
    obtain ⟨p1, p2⟩ := hp φ ψ hφ h
    obtain ⟨q1, q2⟩ := hq φ ψ hφ h
    refine ⟨((umgOps E _).2 _ p1).2.1 _ q1, funext fun m => ?_⟩
    have := (sliceBound E S r s b).2 _ _ 1 p1 q1 t m
    rw [one_smul, one_mul, ← p2, ← q2] at this
    exact this.symm
  algebraMap_mem' := fun c φ ψ hφ h => by
    refine ⟨((umgOps E _).2 _ hφ).2.2.1 c, funext fun m => ?_⟩
    have := (sliceBound E S r s b).2 _ _ (c - 1) hφ hφ t m
    rw [← h, sub_smul, one_smul, sub_add_cancel, sub_mul, one_mul, sub_add_cancel] at this
    exact this.symm
def z0 (b : Blo S r) (d : Dat S s) : Fin (Dat.cons b d).len := (0 : Fin (d.len + 1))
def sc (b : Blo S r) (d : Dat S s) (j : Fin d.len) : Fin (Dat.cons b d).len := (j.succ : Fin (d.len + 1))
end UpperTheory.ConvolutionTheory.BW


