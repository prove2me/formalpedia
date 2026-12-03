-- Prove2me | Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
-- name    : Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T07:45:31.386304+00:00
-- url     : https://prove2.me/theorems/cc612eb3-68d0-58ec-a8bb-57952bf089fa
-- title:
--   Lift Lat Lemmas
-- statement:
--   Definitions and structural lemmas for Lift Lat Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LiftLatLemmas.lean

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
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
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
section Poly
variable {K : Type} [Field K]
theorem dualPoly_one (s : K) : dualPoly s (1 : K[X]) = 1 := by
  first
    | (simp [dualPoly]; done)
    | rw [dualPoly, ← C_1, reverse_C, C_comp, leadingCoeff_C, inv_one, C_1, one_mul]
theorem dualPoly_mul (s : K) (R S : K[X]) : dualPoly s (R * S) = dualPoly s R * dualPoly s S := by
  simp only [dualPoly, leadingCoeff_mul, reverse_mul_of_domain, mul_comp, mul_inv, C_mul]
  ring
def dualPolyHom (s : K) : K[X] →* K[X] where
  toFun := dualPoly s
  map_one' := dualPoly_one s
  map_mul' := dualPoly_mul s
end Poly
section Alg
variable {K : Type} [Field K] [StarRing K] {n a b d : ℕ}
end Alg
namespace BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
end BlockDat
namespace CSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K)
end CSD
namespace BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
end BlockDat
section Unif
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end Unif
namespace BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
end BlockDat
namespace CyclotomicLifting
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
end CyclotomicLifting
open CyclotomicLifting
namespace CyclotomicLifting
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
def spEnd (hc : Col.PairComm B.op) (hs : Col.SplitOver B.op) : Module.End K B.S.Forms :=
  Col.eigProj hc hs (Col.HasBlocks B.n B.q B.t B.bl)
def spMat (hc : Col.PairComm B.op) (hs : Col.SplitOver B.op) : Matrix (Fin B.S.dim) (Fin B.S.dim) K :=
  LinearMap.toMatrix B.S.basis B.S.basis (spEnd hc hs)
variable (hc : Col.PairComm B.op) (hs : Col.SplitOver B.op)
end CyclotomicLifting
open CyclotomicLifting
namespace DefFam
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T J : Type} [Fintype J] (F : DefFam K G Pl0 T J)
end DefFam
namespace FamIn
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T : Type} {m : ℕ} (A : FamIn K G Pl0 T m)
end FamIn
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
section Units
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end Units
namespace DefFam
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T J : Type} [Fintype J] (F : DefFam K G Pl0 T J) (P : Subgroup G) (ψ : P →* Kˣ) (Zs : DefSub F.amb)
end DefFam
section Poly
variable {K : Type} [Field K]
end Poly
namespace BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0)
end BlockDat
namespace FamIn
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type}
  {m : ℕ} (A : FamIn K G Pl0 T m)
end FamIn
end Formalism.L2.DIV
namespace Formalism.L2.DIV.LiftTest
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.DIV.Test
variable (G : Type) [Group G] [Fintype G]
def exampleB : BlockDat ℚ G Unit :=
  liftDat (regCSD ℚ G) (regAct ℚ G) Set.univ (fun i => (gaussBin 2 2 i.2 : ℚ) • 1) 1 1 (fun _ => 2)
    (fun _ => 1) (fun _ => 1)
def trivialCharacterLevel (P : Subgroup G) : Lvl ℚ G := ⟨{fun _ => 1}, P, 1⟩
def toyX : (exampleB G).Pl × ℕ → ℚ := fun i => (gaussBin 2 2 i.2 : ℚ)
end Formalism.L2.DIV.LiftTest
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
namespace BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
end BlockDat
end Formalism.L2.DIV
namespace Formalism.L2.DIV.LiftTest
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.DIV.Test
variable (G : Type) [Group G] [Fintype G]
abbrev regE : Matrix (Fin (regCSD ℚ G).dim) (Fin (regCSD ℚ G).dim) ℚ :=
  (regCSD ℚ G).gaMat (regAct ℚ G) (goodAt ({fun _ => 1} : Finset (G → ℚ)) ⊥ 1)
def regPhi : (Fin (regCSD ℚ G).dim → ℚ) →ₗ[ℚ] ℚ :=
  (LinearMap.proj (1 : G) : (G → ℚ) →ₗ[ℚ] ℚ) ∘ₗ (regCSD ℚ G).I
end Formalism.L2.DIV.LiftTest


