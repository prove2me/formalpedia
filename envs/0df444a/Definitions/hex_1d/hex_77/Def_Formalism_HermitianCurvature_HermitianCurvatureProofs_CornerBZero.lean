-- Prove2me | Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:54:44.852158+00:00
-- url     : https://prove2.me/theorems/1d770a2e-fc60-57d8-8c21-e2634753d061
-- title:
--   Corner BZero
-- statement:
--   Definitions and structural lemmas for Corner BZero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerBZero.lean

import Definitions.hex_bf.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffBumpG
import Definitions.hex_fc.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCosetActionMeasurePreserving
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_b1.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBG_contDiff_starC
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_3a.hex_b1.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerA
import Theorems.hex_22.hex_23.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerB
import Theorems.hex_65.hex_ad.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_ell
import Theorems.hex_7d.hex_f7.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromCols
import Theorems.hex_e6.hex_6f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromRows
import Theorems.hex_d1.hex_25.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_lowW
import Theorems.hex_6a.hex_5f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_strictUpper
import Theorems.hex_02.hex_17.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_subS
import Theorems.hex_23.hex_8e.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_supS
import Theorems.hex_67.hex_3f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_upper
import Theorems.hex_56.hex_67.Thm_Formalism_FourierDecayAlt_P_Ux10_continuous_psi_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local fun_prop] Formalism.FourierDecayAlt.P.PBG.contDiff_starC
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerA
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerB
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_ell
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromCols
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromRows
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_lowW
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_strictUpper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_subS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_supS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_upper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.continuous_psi_comp


set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section vars
variable (k p ρ : ℕ) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
abbrev XL (σ : Equiv.Perm (Fin p)) : Type :=
  (Mt k ρ × Mt k ρ) × (U.RC k p ρ × (((Fin 0 → Fin p → ℂ) × (Fin p → Fin 0 → ℂ)) × (U.LW σ → ℂ)))
abbrev XR : Type := (Mt k ρ × Mt k ρ) × (U.RC k p ρ × (G.UT p → ℂ))
variable {k p ρ}
def muL (Bj : B.RealPlaceData k ρ Wp Wq) (σ : Equiv.Perm (Fin p)) : Measure (XL k p ρ σ) :=
  (Bj.μW.prod Bj.μN).prod ((U.muRC k p ρ).prod
    ((volume : Measure ((Fin 0 → Fin p → ℂ) × (Fin p → Fin 0 → ℂ))).prod (volume : Measure (U.LW σ → ℂ))))
def muR (Bj : B.RealPlaceData k ρ Wp Wq) : Measure (XR k p ρ) :=
  (Bj.μW'.prod Bj.μN).prod ((U.muRC k p ρ).prod (volume : Measure (G.UT p → ℂ)))
def splitE (σ : Equiv.Perm (Fin p)) : B.SS k ρ × U.Xi k p 0 ρ σ ≃ᵐ XL k p ρ σ × XR k p ρ where
  toFun q := ((q.1.1, (q.2.1.1, (q.2.2.1, q.2.2.2.1))), (q.1.2, (q.2.1.2, q.2.2.2.2)))
  invFun x := ((x.1.1, x.2.1), ((x.1.2.1, x.2.2.1), (x.1.2.2.1, (x.1.2.2.2, x.2.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable fun q : B.SS k ρ × U.Xi k p 0 ρ σ =>
      ((q.1.1, (q.2.1.1, (q.2.2.1, q.2.2.2.1))), (q.1.2, (q.2.1.2, q.2.2.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable fun x : XL k p ρ σ × XR k p ρ =>
      ((x.1.1, x.2.1), ((x.1.2.1, x.2.2.1), (x.1.2.2.1, (x.1.2.2.2, x.2.2.2))))
    fun_prop
end vars
section defs
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def GoodL (Bj : B.RealPlaceData k ρ Wp Wq) (σ : Equiv.Perm (Fin p)) (x : XL k p ρ σ) : Prop :=
  (Matrix.of x.1.1 : B.Mat k ρ) ∈ UWset k ρ Bj.z ∧ (Matrix.of x.1.2 : B.Mat k ρ) ∈ Nset k ρ
def GoodR (Bj : B.RealPlaceData k ρ Wp Wq) (y : XR k p ρ) : Prop :=
  (Matrix.of y.1.1 : B.Mat k ρ) ∈ UWset k ρ Bj.z' ∧ (Matrix.of y.1.2 : B.Mat k ρ) ∈ Nset k ρ
open Classical in

def sxL (Bj : B.RealPlaceData k ρ Wp Wq) (σ : Equiv.Perm (Fin p)) (x : XL k p ρ σ) : B.Mat k (p + ρ) :=
  if GoodL Bj σ x then
    U.Rn k p ρ (-x.2.1) * U.muP k p ρ (lhOf σ x.2.2.2)ᴴ⁻¹ *
      U.embG k p ρ ((Matrix.of x.1.1 : B.Mat k ρ)⁻¹ * (Matrix.of x.1.2 : B.Mat k ρ)⁻¹)
  else 1
def cL (Bj : B.RealPlaceData k ρ Wp Wq) (σ : Equiv.Perm (Fin p)) (x : XL k p ρ σ) : ℂ :=
  psi k ρ Bj.z cStd (Matrix.of x.1.2) * psi k (p + ρ) (liftVec k p ρ Bj.z) cStd (U.Rn k p ρ x.2.1) *
    G.psi U.betaU (U.subS (lhOf σ x.2.2.2))
def ellL (Bj : B.RealPlaceData k ρ Wp Wq) (σ : Equiv.Perm (Fin p)) (x : XL k p ρ σ) :
    (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp) :=
  cL Bj σ x • ContinuousLinearMap.compL ℂ Wq Wp Wp (Bj.π (Matrix.of x.1.1))
def NR (y : XR k p ρ) : B.Mat k (p + ρ) :=
  U.embG k p ρ (Matrix.of y.1.2) * U.muP k p ρ (G.upper y.2.2) * U.Rn k p ρ (rcAct (Matrix.of y.1.1) y.2.1)
def PsiR (y : XR k p ρ) : Mt k (p + ρ) × Mt k (p + ρ) :=
  (Formalism.FourierDecayAlt.P.PBM.levMt p ρ rfl y.1.1, Matrix.of.symm (NR y))
def KrI (B0 : B.RealPlaceData k (p + ρ) Wp Wq) (H : B.Mat k (p + ρ) → (Wq →L[ℂ] Wp)) (y₀ : B.Mat k (p + ρ))
    (q : Mt k (p + ρ) × Mt k (p + ρ)) : Wq →L[ℂ] Wp :=
  star (psi k (p + ρ) B0.z' cStd (Matrix.of q.2)) • (H (y₀ * Matrix.of q.2 * Matrix.of q.1)).comp (B0.π' (Matrix.of q.1)⁻¹)
def FL (Bj : B.RealPlaceData k ρ Wp Wq) (z0 z0' : Fin (2 * (p + ρ) + k + 1) → ℂ) (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ)
    (H : B.Mat k (p + ρ) → (Wq →L[ℂ] Wp)) (g : B.Mat k ρ) (q : B.SS k ρ × U.Xi k p 0 ρ σ) : Wq →L[ℂ] Wp :=
  JF.xiP Bj q.1 • (Bj.π (Matrix.of q.1.1.1)).comp
    ((U.psiStar k ρ σ z0 z0' q.2 • H (U.gaXi k ρ σ d q.2 (fun a => a.elim0) (B.sgs q.1 g))).comp
      (Bj.π' (Matrix.of q.1.2.1)⁻¹))
end defs
section djU
variable {k p m : ℕ}
end djU
section split
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end split
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas


