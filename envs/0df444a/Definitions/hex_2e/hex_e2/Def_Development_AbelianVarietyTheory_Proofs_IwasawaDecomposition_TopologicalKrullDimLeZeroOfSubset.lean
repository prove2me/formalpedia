-- Prove2me | Definitions.hex_2e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimLeZeroOfSubset
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimLeZeroOfSubset
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T18:39:35.984485+00:00
-- url     : https://prove2.me/theorems/2ee21cf6-1604-5c91-ba0d-5c5ef9febf51
-- title:
--   Topological Krull Dim Le Zero Of Subset
-- statement:
--   Definitions and structural lemmas for Topological Krull Dim Le Zero Of Subset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopologicalKrullDimLeZeroOfSubset.lean

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_6d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkOfSmoothLocal
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.Twist RingTheory.Sequence
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Adelic
namespace GlobalTheory.CutDegree
section Sheaf
variable {X : Scheme.{0}} {L : LB X}
variable {k : Type} [Field k] (f : X ⟶ Sp k)
end Sheaf
section Algebra
variable {K R : Type} [Field K] [CommRing R]
def Leibniz (ev : R →+* K) (δ : R →+ K) : Prop := ∀ a b, δ (a * b) = ev a * δ b + ev b * δ a
def Leibniz.kerSubring {ev : R →+* K} {δ : R →+ K} (h : Leibniz ev δ) : Subring R where
  carrier := {r | δ r = 0}
  mul_mem' {a b} (ha : δ a = 0) (hb : δ b = 0) := by
    change δ (a * b) = 0
    rw [h, ha, hb, mul_zero, mul_zero, add_zero]
  one_mem' := by
    have := h 1 1
    rw [mul_one, ev.map_one, one_mul] at this
    exact left_eq_add.1 this
  add_mem' {a b} (ha : δ a = 0) (hb : δ b = 0) := by
    change δ (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero δ
  neg_mem' {a} (ha : δ a = 0) := by
    change δ (-a) = 0
    rw [map_neg, ha, neg_zero]
end Algebra
section BaseChange
variable {k K : Type} [Field k] [Field K] {X X' : Scheme.{0}} {f : X ⟶ Sp k} {f' : X' ⟶ Sp K} {π : X' ⟶ X}
  {φ : k →+* K}
def stalkConst (f' : X' ⟶ Sp K) (z : X') : K →+* X'.presheaf.stalk z :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ f'.appTop ≫ X'.presheaf.germ ⊤ z trivial).hom
end BaseChange
section Count
variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} {f : X ⟶ Sp K} {L : LB X}
end Count
section Cut
variable {F : Type} [Field F] (Y : Var F) {Δ : Y.Dv} {n : ℕ} (b : Fin n → Y.H0 Δ)
end Cut
end GlobalTheory.CutDegree


