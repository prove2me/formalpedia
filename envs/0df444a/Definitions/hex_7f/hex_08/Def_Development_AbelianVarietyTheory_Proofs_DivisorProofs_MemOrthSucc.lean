-- Prove2me | Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T07:47:08.456633+00:00
-- url     : https://prove2.me/theorems/7f086421-5894-41df-9943-7149c9841d11
-- title:
--   Mem Orth Succ
-- statement:
--   Definitions and structural lemmas for Mem Orth Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
noncomputable section
namespace GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
instance posCDec (a b : Ix p q) : Decidable (posC a b) := Classical.dec _
theorem sb_refl (a : Ix p q) : sameBlock a a := by cases a <;> simp [sameBlock]
theorem sb_symm {a b : Ix p q} (h : sameBlock a b) : sameBlock b a := by
  cases a <;> cases b <;> simp_all [sameBlock]
theorem posC_sb {a b : Ix p q} (h : posC a b) : sameBlock a b := by
  cases a <;> cases b <;> simp_all [sameBlock, posC]
theorem sb_tri {a b : Ix p q} (h : sameBlock a b) : a = b ∨ posC a b ∨ posC b a := by
  cases a <;> cases b <;> simp_all [sameBlock, posC] <;> omega
def ht : Ix p q → ℝ := Sum.elim (fun i => -(i : ℝ)) (fun i => -(i : ℝ))
section Lin
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Lin
section Inn
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
def Rep (E : Ix p q → Ix p q → Module.End ℂ V) : Prop :=
  (∀ a b c d, E a b * E c d - E c d * E a b =
    (if b = c then E a d else 0) - (if d = a then E c b else 0)) ∧
  (∀ a b, sameBlock a b → ∀ x y, ⟪E a b x, y⟫_ℂ = ⟪x, E b a y⟫_ℂ) ∧
  (∀ a b, ¬ sameBlock a b → ∀ x y, ⟪E a b x, y⟫_ℂ = -⟪x, E b a y⟫_ℂ)
def KSt (E : Ix p q → Ix p q → Module.End ℂ V) (S : Submodule ℂ V) : Prop :=
  ∀ a b, sameBlock a b → ∀ x ∈ S, E a b x ∈ S
def Hw (E : Ix p q → Ix p q → Module.End ℂ V) (ν : Ix p q → ℝ) (y : V) : Prop :=
  (∀ a, E a a y = (ν a : ℂ) • y) ∧ ∀ a b, posC a b → E a b y = 0
def IsPr (π : Module.End ℂ V) (S : Submodule ℂ V) : Prop := (∀ x, π x ∈ S) ∧ ∀ x, x - π x ∈ Sᗮ
variable {E : Ix p q → Ix p q → Module.End ℂ V}
theorem Rep.app (h : Rep E) (a b c d : Ix p q) (x : V) :
    E a b (E c d x) = E c d (E a b x) + ((if b = c then E a d x else 0) - (if d = a then E c b x else 0)) := by
  have := congrArg (fun T : Module.End ℂ V => T x) (h.1 a b c d)
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
  rw [sub_eq_iff_eq_add'] at this
  rw [this]
  split_ifs <;> simp
end Inn
section Cas
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
def Kc (E : Ix p q → Ix p q → Module.End ℂ V) (a b : Ix p q) : Module.End ℂ V :=
  if sameBlock a b then E a b else 0
def Nc (E : Ix p q → Ix p q → Module.End ℂ V) (a b : Ix p q) : Module.End ℂ V :=
  if sameBlock a b then 0 else E a b
def CK (E : Ix p q → Ix p q → Module.End ℂ V) : Module.End ℂ V := ∑ a, ∑ b, Kc E a b * Kc E b a
def Cas (E : Ix p q → Ix p q → Module.End ℂ V) : Module.End ℂ V := ∑ a, ∑ b, E a b * E b a
def casK (ν : Ix p q → ℝ) : ℝ :=
  ∑ a, ∑ b, if a = b then ν a ^ 2 else if posC a b then ν a - ν b else 0
variable {E : Ix p q → Ix p q → Module.End ℂ V}
theorem KSt.Kc {S : Submodule ℂ V} (hS : KSt E S) (a b : Ix p q) {x : V} (hx : x ∈ S) :
    Kc E a b x ∈ S := by
  unfold FiltrationEquivalenceRelation.Kc
  split_ifs with hab
  · exact hS a b hab x hx
  · simp
theorem KSt.CK {S : Submodule ℂ V} (hS : KSt E S) {x : V} (hx : x ∈ S) : CK E x ∈ S := by
  simp only [FiltrationEquivalenceRelation.CK, LinearMap.sum_apply, Module.End.mul_apply]
  exact S.sum_mem fun a _ => S.sum_mem fun b _ => hS.Kc _ _ (hS.Kc _ _ hx)
theorem Hw.brk (h : Rep E) {ν : Ix p q → ℝ} {y : V} (hy : Hw E ν y) (a b : Ix p q) :
    E a b (E b a y) = E b a (E a b y) + ((ν a - ν b : ℝ) : ℂ) • y := by
  rw [h.app]; simp [hy.1, sub_smul]
theorem Hw.CK (h : Rep E) {ν : Ix p q → ℝ} {y : V} (hy : Hw E ν y) :
    CK E y = (casK ν : ℂ) • y := by
  simp only [FiltrationEquivalenceRelation.CK, casK, LinearMap.sum_apply, Module.End.mul_apply, Complex.ofReal_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    simp only [Kc, sb_refl, if_true, hy.1, map_smul, smul_smul, sq, Complex.ofReal_mul]
  by_cases h2 : posC a b
  · simp only [Kc, posC_sb h2, sb_symm (posC_sb h2), if_true, hab, h2, if_false]
    rw [hy.brk h, hy.2 a b h2]; simp
  · simp only [hab, h2, if_false]
    by_cases h3 : sameBlock b a
    · rcases sb_tri h3 with h4 | h4 | h4
      · exact absurd h4.symm hab
      · simp [Kc, h3, hy.2 b a h4]
      · exact absurd h4 h2
    · simp [Kc, h3]
end Cas
section Filt
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
noncomputable def Fil (E : Ix p q → Ix p q → Module.End ℂ V) (U : Submodule ℂ V) : ℕ → Submodule ℂ V
  | 0 => ⊥
  | k + 1 => U ⊔ ⨆ β : Ix p q × Ix p q, (Fil E U k).map (Nc E β.1 β.2)
noncomputable def Ew (E : Ix p q → Ix p q → Module.End ℂ V) : (k : ℕ) → (Fin k → Ix p q × Ix p q) → Module.End ℂ V
  | 0, _ => 1
  | k + 1, w => Ew E k (Fin.tail w) * Nc E (w 0).1 (w 0).2
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}
def Ph (E : Ix p q → Ix p q → Module.End ℂ V) (π : Module.End ℂ V) (k : ℕ) :
    V →ₗ[ℂ] PiLp 2 (fun _ : Fin k → Ix p q × Ix p q => V) :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ LinearMap.pi fun w => π * Ew E k w
end Filt
section Ineq
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}
end Ineq
section Main
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}
def Low (E : Ix p q → Ix p q → Module.End ℂ V) (u : V) : Submodule ℂ V :=
  sInf {N | u ∈ N ∧ ∀ a b, posC a b → ∀ x ∈ N, E b a x ∈ N}
end Main
section Num
def rC (a : Ix p q) : ℝ := (∑ b, if posC a b then (1 : ℝ) else 0) - ∑ b, if posC b a then (1 : ℝ) else 0
def rN (lam : Ix p q → ℚ) (a : Ix p q) : ℝ :=
  (∑ b, if ¬ sameBlock a b ∧ lam b < lam a then (1 : ℝ) else 0) -
    ∑ b, if ¬ sameBlock b a ∧ lam a < lam b then (1 : ℝ) else 0
end Num
section Final
end Final
end GlobalTheory.FiltrationEquivalenceRelation


