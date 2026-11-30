-- Prove2me | Definitions.hex_b4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCoeffOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCoeffOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T17:15:56.474016+00:00
-- url     : https://prove2.me/theorems/b4ea97ed-13e6-49d7-ae33-df9045768f22
-- title:
--   Finsum Coeff One
-- statement:
--   Definitions and structural lemmas for Finsum Coeff One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinsumCoeffOne.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_5d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesTransport
import Theorems.hex_48.hex_82.Thm_GlobalTheory_HWL_Cmp_cz_add
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace GlobalTheory.HWL.Cmp
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Matrix
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s}
scoped instance modS (T : LocLat G Qp LL O) : Module (LL ⊗[Qp] B) (T.V ⊗[Qp] B) :=
  Module.compHom _ (actS (LL := LL) T.V B).toRingHom
theorem smulS_def (T : LocLat G Qp LL O) (a : LL ⊗[Qp] B) (m : T.V ⊗[Qp] B) : a • m = actS T.V B a m := rfl
scoped instance towS (T : LocLat G Qp LL O) : IsScalarTower LL (LL ⊗[Qp] B) (T.V ⊗[Qp] B) :=
  ⟨fun c a m => by rw [smulS_def, smulS_def, map_smul, LinearMap.smul_apply]⟩
scoped instance commS (T : LocLat G Qp LL O) : SMulCommClass (LL ⊗[Qp] B) LL (T.V ⊗[Qp] B) :=
  ⟨fun a c m => by rw [smulS_def, smulS_def, map_smul]⟩
variable {R : WSer Γ} {b₀ : LetA O n →+* LL ⊗[Qp] B} {tS zS : BdR}
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {I : WIo R (O ⊗[Zl] Ai) RW inclR φR gR πA} {E : WEt I} {zl : PowerSeries Zl →+* LetA O n}
namespace Disc
variable (Dc : Disc R b₀ tS zS)
def jA : LetA O n →+* ↥Dc.C := (toL O LL n).codRestrict Dc.C Dc.toL_mem
def res (σ : LetA LL n →+* LetA LL n) (hσ : ∀ a ∈ Dc.C, σ a ∈ Dc.C) : ↥Dc.C →+* ↥Dc.C :=
  (σ.comp Dc.C.val.toRingHom).codRestrict Dc.C fun a => hσ a a.2
def cstC (c : ZMod n → LL) : ↥Dc.C := ⟨cst c, Dc.cst_mem c⟩
@[simp] theorem coe_jA (a : LetA O n) : (Dc.jA a : LetA LL n) = toL O LL n a := rfl
@[simp] theorem coe_res (σ : LetA LL n →+* LetA LL n) (hσ : ∀ a ∈ Dc.C, σ a ∈ Dc.C) (a : ↥Dc.C) :
    (Dc.res σ hσ a : LetA LL n) = σ a := rfl
@[simp] theorem coe_cstC (c : ZMod n → LL) : (Dc.cstC c : LetA LL n) = cst c := rfl
theorem Jt_unit : IsUnit (Dc.J Dc.t) := by
  rw [Dc.periodDiscJ_tateElement]
  exact Dc.tb_unit.map (Algebra.TensorProduct.includeRight : B →ₐ[Qp] LL ⊗[Qp] B)
end Disc
structure Frame (Dc : Disc R b₀ tS zS) (Mo : WN E zl) (T : LocLat G Qp LL O) where
  r : ℕ
  w : ℕ
  m : ℕ
  nb : Module.Basis (Fin r) (LetA O n) ↥(Mo.N T)
  U : Matrix (Fin r) (Fin r) (LetA LL n)
  V : Matrix (Fin r) (Fin r) (LetA LL n)
  UV : U * V = 1
  U_mem : ∀ i j, (Dc.t : LetA LL n) ^ w * U i j ∈ Dc.C
  V_mem : ∀ i j, (Dc.t : LetA LL n) ^ w * V i j ∈ Dc.C
  Gm : Γ.Gam → Matrix (Fin r) (Fin r) (LetA O n)
  Gm_def : ∀ g j, E.γD T g (nb j : E.DD T) = ∑ i, Gm g i j • (nb i : E.DD T)
  GU : ∀ g, (Gm g).map (toL O LL n) * U.map (γL R g) = U
  Pm : Matrix (Fin r) (Fin r) (LetA O n)
  Pm_def : ∀ j, R.Q ^ m • E.φD T (nb j : E.DD T) = ∑ i, Pm i j • (nb i : E.DD T)
  Cm : Matrix (Fin r) (Fin r) (ZMod n → LL)
  PU : Pm.map (toL O LL n) * U.map (φL LL n PD.p) = toL O LL n (R.Q ^ m) • (U * Cm.map cst)
namespace Frame
variable {Dc : Disc R b₀ tS zS} {Mo : WN E zl} {T T' : LocLat G Qp LL O}
def Ut (F : Frame Dc Mo T) (i j : Fin F.r) : ↥Dc.C := ⟨_, F.U_mem i j⟩
def a (F : Frame Dc Mo T) (x : ↥(Mo.N T)) (j : Fin F.r) : ↥Dc.C :=
  ∑ k, (⟨_, F.V_mem j k⟩ : ↥Dc.C) * Dc.jA (F.nb.repr x k)
variable (bT : ∀ T : LocLat G Qp LL O, ↥(Mo.N T) →+ T.V ⊗[Qp] B)
def d (F : Frame Dc Mo T) (j : Fin F.r) : T.V ⊗[Qp] B :=
  ((Dc.Jt_unit.unit⁻¹ : (LL ⊗[Qp] B)ˣ) : LL ⊗[Qp] B) ^ F.w • ∑ i, Dc.J (F.Ut i j) • bT T (F.nb i)
def Dl (F : Frame Dc Mo T) (i : ZMod n) (j : Fin F.r) : T.V ⊗[Qp] B := b₀ (letE i) • F.d bT j
def lev (F : Frame Dc Mo T) (i : ZMod n) (ζ : LL) : ↥(Mo.N T) →+ (ℤ → T.V ⊗[Qp] B) :=
  AddMonoidHom.mk' (fun x k => ∑ j, cz (Dc.ex i ζ (F.a x j)) (k + (F.w : ℤ)) • F.Dl bT i j) (by
    intro x y
    funext k
    simp [a, mul_add, Finset.sum_add_distrib, cz_add, add_smul])
variable {bT} {ιdR : Ai →+* BdR} {p1 : Ai}
  {βdR : ∀ T : LocLat G Qp LL O, TW (O ⊗[Zl] Ai) T →+ T.V ⊗[Qp] BdR} (hP : IsPer Mo b₀ ιdR p1 βdR bT)
include hP
end Frame
end GlobalTheory.HWL.Cmp


