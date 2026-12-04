-- Prove2me | solution 1 for GlobalTheory.IsomModN.hermLoc_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:43:53.953265+00:00
-- url     : https://prove2.me/submissions/7352e8f1-6e33-4d1b-bb4c-a281625e6f9a

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsIsometryModPrimePow
import Theorems.hex_52.hex_d1.Thm_GlobalTheory_IsomModN_vec_mem
import Theorems.hex_15.hex_66.Thm_GlobalTheory_IsomModN_hermLoc_vec
import Theorems.hex_38.hex_7d.Thm_GlobalTheory_IsomModN_hermLoc_add_left
import Theorems.hex_7f.hex_70.Thm_GlobalTheory_IsomModN_hermLoc_add_right
import Theorems.hex_ed.hex_69.Thm_GlobalTheory_IsomModN_hermLoc_smul_left
import Theorems.hex_24.hex_54.Thm_GlobalTheory_IsomModN_hermLoc_smul_right
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory
open IsDedekindDomain GlobalTheory.SelfDualGenus
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.IsomModN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (G : Matrix (Fin r) (Fin r) E)
namespace GlobalTheory.IsomModN
theorem _root_.solution {L : Submodule (𝓞 E) (Fin r → E)} {M : Submodule (𝓞 E) (Fin 1 → E)}
    (h : ∀ x ∈ L, ∀ y ∈ L, (fun _ => herm G x y) ∈ M) {x y : Fin r → LocAlg v}
    (hx : x ∈ locLattice v L) (hy : y ∈ locLattice v L) :
    (fun _ => hermLoc v G x y) ∈ locLattice v M := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, rfl⟩ := hy
      convert vec_mem v (h x hx y hy) using 2
      exact hermLoc_vec v G x y
    | zero =>
      convert zero_mem (locLattice v M) using 2
      simp [hermLoc]
    | add y z _ _ hy hz =>
      convert add_mem hy hz using 2
      exact hermLoc_add_right v G _ y z
    | smul c y _ hy =>
      convert Submodule.smul_mem _ c hy using 2
      exact hermLoc_smul_right v G c _ y
  | zero =>
    convert zero_mem (locLattice v M) using 2
    simp [hermLoc]
  | add x z _ _ hx hz =>
    convert add_mem hx hz using 2
    exact hermLoc_add_left v G x z y
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 2
    exact hermLoc_smul_left v G c x y
end GlobalTheory.IsomModN
