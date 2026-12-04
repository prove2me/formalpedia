-- Prove2me | Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
-- name    : Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:07:13.702239+00:00
-- url     : https://prove2.me/theorems/8b9d77fd-93b6-5f1b-be94-1b73bdc02382
-- title:
--   Inert Partition Le Part F
-- statement:
--   Definitions and structural lemmas for Inert Partition Le Part F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_55.hex_df.Thm_Formalism_L2_Col_eigSum_mono
import Theorems.hex_cd.hex_d0.Thm_Formalism_L2_DIV_BlockDat_mem_ixFin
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
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
section Joint
open Formalism.L2.Col
variable {K V I I' : Type} [Field K] [AddCommGroup V] [Module K V] (a : I → Module.End K V)
  (b : I' → Module.End K V)
theorem eigAt_elim_le (x : I ⊕ I' → K) :
    eigAt (Sum.elim a b) x ≤ eigAt a (fun i => x (Sum.inl i)) := by
  intro v hv
  simp only [eigAt, Submodule.mem_iInf] at hv ⊢
  intro i
  exact hv (Sum.inl i)
theorem eigSum_elim_le (C : (I → K) → Prop) :
    eigSum (Sum.elim a b) (fun x => C (fun i => x (Sum.inl i))) ≤ eigSum a C := by
  unfold eigSum
  exact iSup₂_le fun x hx =>
    (eigAt_elim_le a b x).trans (le_iSup₂ (f := fun (y : I → K) (_ : C y) => eigAt a y) _ hx)
end Joint
namespace InertDat3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty : Type}
  {B : BlockDat K G Pl0} (D : InertDat3 B I0 Ty) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms)
theorem inertPartition_le_partF (p : Typ3 K Pl0 I0 Ty) : D.inertTypeEigenspaceSum p ≤ B.partF p.1 := by
  show Col.eigSum D.opAll (D.HasRes3 p) ≤ Col.eigSum B.op (B.HasRes p.1)
  have h1 : Col.eigSum D.opAll (D.HasRes3 p) ≤
      Col.eigSum D.opAll (fun x => B.HasRes p.1 (fun i => x (Sum.inl i))) :=
    Col.eigSum_mono (op := D.opAll) (fun x hx => hx.1)
  exact h1.trans (eigSum_elim_le B.op D.opI (B.HasRes p.1))
theorem mem_resSet_of_mem_resSet3 {X : Finset (G → K)} {p : Typ3 K Pl0 I0 Ty} (h : p ∈ D.resSet3 X) :
    p.1 ∈ B.resSet X := by
  simp only [InertDat3.resSet3, Set.mem_setOf_eq] at h
  simp only [BlockDat.resSet, Set.mem_setOf_eq]
  refine ⟨h.1, fun h0 => h.2.2 (eq_bot_iff.mpr ?_)⟩
  rw [← h0]
  exact Submodule.comap_mono (Submodule.map_mono (D.inertPartition_le_partF p))
theorem mem_resSet3_of_mem_ixFin3 {X : Finset (G → K)} {p : Typ3 K Pl0 I0 Ty} (h : p ∈ D.ixFin3 X) :
    p ∈ D.resSet3 X := by
  unfold InertDat3.ixFin3 at h
  split_ifs at h with hf
  · exact hf.mem_toFinset.mp h
  · simp at h
theorem mem_ixFin_fst (hc : Col.PairComm B.op) {X : Finset (G → K)} {p : Typ3 K Pl0 I0 Ty} (h : p ∈ D.ixFin3 X) :
    p.1 ∈ B.ixFin X := by
  rw [B.mem_ixFin hc]
  exact D.mem_resSet_of_mem_resSet3 (D.mem_resSet3_of_mem_ixFin3 h)
end InertDat3
namespace DefFam3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 I0 Ty T J : Type} [Fintype J] (F3 : DefFam3 K G Pl0 I0 Ty T J)
def toIx2 (hc : Col.PairComm (F3.F.R F3.F.μ0).op) (p : F3.base3.Ix) : F3.F.base.Ix :=
  ⟨p.1.1, (F3.RI F3.F.μ0).mem_ixFin_fst hc p.2⟩
def TrISep : Prop :=
  ∀ j, ∀ p ∈ (F3.RI F3.F.μ0).ixFin3 F3.F.X, ∀ p' ∈ (F3.RI F3.F.μ0).ixFin3 F3.F.X,
    (∃ k : (F3.RI F3.F.μ0).PlI × Ty, p.2 ((F3.RI F3.F.μ0).plI k.1, k.2) ≠ p'.2 ((F3.RI F3.F.μ0).plI k.1, k.2)) →
      ∃ k : (F3.LI j F3.F.μ0).PlI × Ty,
        F3.trI j p.2 ((F3.LI j F3.F.μ0).plI k.1, k.2) ≠ F3.trI j p'.2 ((F3.LI j F3.F.μ0).plI k.1, k.2)
end DefFam3
end Formalism.L2.DIV
namespace Formalism.L2.DIV.Test3
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.NCov Formalism.L2.DIV Formalism.L2.DIV.Test
def tD : InertDat3 tB Unit Unit where
  PlI := Unit
  plI := id
  opI := fun _ => (1 : ℚ) • 1
def exampleRationalFamily : DefFam3 ℚ G3 Unit Unit Unit Unit Unit where
  F := tF
  RI _ := tD
  LI _ _ := tD
  trI _ := id
def tZs3 : DefSub exampleRationalFamily.amb3 := ⟨fun _ => tB.goodF tX, fun _ _ => tB.goodF tX⟩
def x1 : tD.OpIx → ℚ := Sum.elim x0 fun _ => 1
def p1 : Typ3 ℚ Unit Unit Unit := (fun _ => 1, fun _ => 1)
end Formalism.L2.DIV.Test3


