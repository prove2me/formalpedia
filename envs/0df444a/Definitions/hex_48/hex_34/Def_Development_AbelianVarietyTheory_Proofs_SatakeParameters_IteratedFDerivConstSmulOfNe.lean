-- Prove2me | Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:57:53.171285+00:00
-- url     : https://prove2.me/theorems/4834eacd-87fc-568c-bc63-5df5137cbd2c
-- title:
--   Iterated FDeriv Const Smul Of Ne
-- statement:
--   Definitions and structural lemmas for Iterated FDeriv Const Smul Of Ne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_f6.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_rank_eq
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
namespace GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Lin
variable {σ R : Type} [Fintype σ] [CommRing R]
end Lin
section Cst
end Cst
section KerLin
end KerLin
section Ser
variable {p : ℕ} [Fact p.Prime] {D : D7}
def rMat (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) {N N' : ℕ} (e : Matrix (Fin N) (Fin N) D.host.E)
    (x y : D.what₂.Tau × Fin N' × Fin N) : ℂ_[p] :=
  TaylorLogMetric.lamC lam (Formalism.L2.KerInert.PullbackComparison.cz D
    (Formalism.L2.KerInert.PullbackComparison.tPullL cc δ e (1 : Matrix (Fin N') (Fin N') D.host.E) (TaylorLogMetric.coordV D y)) x)
end Ser
section Lk
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc] (j : ℕ)
  (A : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
end Lk
section Frames
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {D : D7}
open Classical in

def frameGL (fd : FData X D) (j : ℕ) (La : X.Lt j) (v : X.Pl) : GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v) :=
  if h : IsUnit (fd.frM j La v).det then Matrix.nonsingInvUnit _ h else 1
def frameInv (fd : FData X D) (j : ℕ) (La : X.Lt j) : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v) :=
  fun v => (frameGL fd j La v)⁻¹
open Classical in

def vMat (Kc : Type) [Field Kc] [Algebra (Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc] (fd : FData X D) (c : Kc) (j : ℕ)
    (La' : X.Lt (j + 1)) (x y : X.ZA j) : Kc :=
  if (⟨y.1, y.2.1⟩ : Σ v : X.Pl, Fin (X.G.P.n' v)) = ⟨x.1, x.2.1⟩ ∧ y.2.2.1 = x.2.2.1 then
    c * (if IsOddPos x.2.1 then
      (((fd.frM (j + 1) La' x.1)⁻¹).map (Formalism.L2.G.Pend.tw X Kc x.1 x.2.1))
        (Fin.cast (Formalism.L2.G.Pend.rank_eq X (j + 1)).symm y.2.2.2) (Fin.cast (Formalism.L2.G.Pend.rank_eq X (j + 1)).symm x.2.2.2)
    else
      ((fd.frM (j + 1) La' x.1).map (Formalism.L2.G.Pend.tw X Kc x.1 x.2.1))
        (Fin.cast (Formalism.L2.G.Pend.rank_eq X (j + 1)).symm x.2.2.2) (Fin.cast (Formalism.L2.G.Pend.rank_eq X (j + 1)).symm y.2.2.2))
  else 0
variable (Kc : Type) [Field Kc] [Algebra (Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc] (j : ℕ)
end Frames
section Split
variable {p : ℕ} [Fact p.Prime] {D : D7}
def eGL' (X : Sys p) (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v) {N : ℕ} (e : Matrix (Fin N) (Fin N) D.host.E) (he : e * star e = 1)
    (v : X.Pl) : GL (Fin N) (X.G.P.Qq v) :=
  ⟨e.map (ρ v), (star e).map (ρ v), by rw [← Matrix.map_mul, he, Matrix.map_one _ (map_zero _) (map_one _)],
    by rw [← Matrix.map_mul, mul_eq_one_comm.1 he, Matrix.map_one _ (map_zero _) (map_one _)]⟩
variable (X : Sys p) (E : CEmb X.G) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
  (fd : FData X D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (cS : ℂ_[p])
  (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v)
end Split
section Move
end Move
end GlobalTheory.TwU.LawAll


