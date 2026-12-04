-- Prove2me | Definitions.hex_6f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakCompatibilityOfRealRowSideAdelicChain
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakCompatibilityOfRealRowSideAdelicChain
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:19:58.597608+00:00
-- url     : https://prove2.me/theorems/6fe15728-188d-5dca-936b-f3f122407642
-- title:
--   Weak Compatibility Of Real Row Side Adelic Chain
-- statement:
--   Definitions and structural lemmas for Weak Compatibility Of Real Row Side Adelic Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeakCompatibilityOfRealRowSideAdelicChain.lean

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_58.hex_5b.Thm_GlobalTheory_HilbertLevels_ccp_le
import Theorems.hex_83.hex_91.Thm_GlobalTheory_HilbertLevels_ccxp_le
import Theorems.hex_19.hex_2c.Thm_GlobalTheory_HilbertLevels_eec_le_cc
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.RecTie
open scoped InnerProductSpace
namespace GlobalTheory.RowTieRead
open GlobalTheory.HilbertLevels
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R)
theorem mem_cc (b : Bool) (μ : D.what₂.Tup) {k : ℕ} (hk : k < D.R.m) (x : SmT (R.MY k) →ₗ[ℂ] GA D (Yc D k) → ℂ) :
    x ∈ (toChainReal R F tupT hm hTop).CC b μ k ↔ x ∈ R.CC (tupT μ) k := by
  show x ∈ MultT R.θ (R.MY k) (if k < D.R.m then _ else Set.univ) (if k < D.R.m then _ else 0) ↔ _
  rw [if_pos hk, if_pos hk]
def nuW (t : T) : ∀ j, Measure (GA D (Yc D j))
  | 0 => ENNReal.ofReal (RealDat.nP F true)⁻¹ • R.ν0
  | j + 1 => R.νY t (j + 1)
def fdW (t : T) : ∀ j, Set (GA D (Yc D j))
  | 0 => R.fd0
  | j + 1 => R.fdY t (j + 1)
def cW : ℕ → ℝ
  | 0 => 1
  | _ + 1 => (RealDat.nP F true)⁻¹
def cXW : ℝ := (RealDat.nP F true)⁻¹ * ∏ τ, (Module.finrank ℂ (R.MX.H τ) : ℝ)
variable (I : RowIds (RowSide.sharp D) (toChainReal R F tupT hm hTop) true)
def eW (μ : D.what₂.Tup) (hμ : Used0 D μ) : ∀ j, D.what₂.Mult μ j →ₗ[ℂ] R.CC (tupT μ) j
  | 0 => LinearMap.codRestrict (R.CC (tupT μ) 0)
      (((toChainReal R F tupT hm hTop).EEc true).subtype ∘ₗ I.jE.toLinearMap ∘ₗ
        (D.what₂.multZero μ).toLinearEquiv.toLinearMap)
      (fun x => (mem_cc R F tupT hm hTop true μ hm _).1 (eec_le_cc R F tupT hm hTop true μ (I.jE _).2))
  | j + 1 => if h : j + 1 ≤ D.R.m - 1 then
      LinearMap.codRestrict (R.CC (tupT μ) (j + 1))
        (((toChainReal R F tupT hm hTop).CCP true μ (j + 1)).subtype ∘ₗ
          (I.jM μ hμ (j + 1) (by omega) h).toLinearMap)
        (fun x => (mem_cc R F tupT hm hTop true μ (by omega) _).1
          (ccp_le R F tupT hm hTop true μ (by omega) (I.jM μ hμ (j + 1) (by omega) h x).2))
    else 0
def eXW (μ : D.what₂.Tup) (hμ : Used0 D μ) :
    D.what₂.Mult μ D.R.m →ₗ[ℂ] LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX (tupT μ)).e) :=
  LinearMap.codRestrict (LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX (tupT μ)).e))
    (((toChainReal R F tupT hm hTop).CCXP true μ).subtype ∘ₗ (I.jX μ hμ).toLinearMap)
    (fun x => (hTop (tupT μ)).symm ▸ ccxp_le R F tupT hm hTop true μ (I.jX μ hμ x).2)
variable {n : ℕ} {bs : OrthonormalBasis (Fin n) ℂ D.what₂.EE} {ty : Fin n → D.what₂.FT}
end GlobalTheory.RowTieRead
end


