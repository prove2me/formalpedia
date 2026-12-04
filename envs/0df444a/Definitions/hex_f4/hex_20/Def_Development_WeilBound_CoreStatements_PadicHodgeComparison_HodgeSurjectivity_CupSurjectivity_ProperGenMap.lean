-- Prove2me | Definitions.hex_f4.hex_20.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_ProperGenMap
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_ProperGenMap
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T21:03:38.391373+00:00
-- url     : https://prove2.me/theorems/f4201557-a9d1-5df5-b1c9-96a5d0dcc956
-- title:
--   Proper Gen Map
-- statement:
--   Definitions and structural lemmas for Proper Gen Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/ProperGenMap.lean

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_98.hex_91.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_OntoLA
import Definitions.hex_8e.hex_3b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_SumCoordBasisDual
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_f1.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveCl
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
namespace CrystallineSemistableComparison.Onto
open Pb HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
def cupL (hC : CupLaws) {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {a a' c i j n : ℕ}
    (ha : a + a' = c) (h : i + j = n) : Hdg q a i →ₗ[K] Hdg q a' j →ₗ[K] Hdg q c n :=
  ((hC K X q).1 ha h).choose
namespace Sq
variable {M : Model l K} {D : ℕ} (S : Sq M D)
abbrev pl₁ (a n : ℕ) : Hdg M.q a n →ₗ[K] Hdg S.P.q a n := pullH (Model.genMap S.p₁ S.h₁) (Model.genMap_q S.p₁ S.h₁) a n
abbrev pl₂ (a n : ℕ) : Hdg M.q a n →ₗ[K] Hdg S.P.q a n := pullH (Model.genMap S.p₂ S.h₂) (Model.genMap_q S.p₂ S.h₂) a n
end Sq
def Fx (hC : CupLaws) {M : Model l K} {a' n : ℕ} (x : Hdg M.q a' n) {α t : ℕ} (φ' : Module.Dual K (Hdg M.q α t)) (i : ℕ) :
    Module.Dual K (Hdg M.q (α - a') i) :=
  if h : a' ≤ α ∧ i + n = t then φ' ∘ₗ (cupL hC M.q (Nat.sub_add_cancel h.1) h.2).flip x else 0
def Gx (hC : CupLaws) {M : Model l K} {a' n : ℕ} (x : Hdg M.q a' n) {β : ℕ} (ψ : Module.Dual K (Hdg M.q β n)) :
    Module.Dual K (Hdg M.q 0 0) :=
  if h : 0 + a' = β then ψ ∘ₗ (cupL hC M.q h (Nat.zero_add n)).flip x else 0
def kap (hC : CupLaws) (P : HTPre l K) {M : Model l K} {a' n : ℕ} (x : Hdg M.q a' n) {α t : ℕ}
    (φ' : Module.Dual K (Hdg M.q α t)) {i : ℕ} (X : M.T i) : ℂ_[l] :=
  ((-1 : ℤ) ^ (n * n)) • P.h M (α - a') i (M.toV i X) (Fx hC x φ' i)
def IsSl {M : Model l K} {D : ℕ} (S : Sq M D) {α β A a' t n : ℕ} (hA : α + β = A + a') (φ' : Module.Dual K (Hdg M.q α t))
    (sl : Hdg S.P.q (A + a') (t + n) →ₗ[K] Hdg M.q β n) : Prop :=
  (∀ u v, sl (cupH S.P.q hA rfl (S.pl₁ α t u) (S.pl₂ β n v)) = φ' u • v) ∧
  ∀ (b i' b' j' : ℕ) (hb : b + b' = A + a') (h' : i' + j' = t + n), (b, i') ≠ (α, t) →
    ∀ (u : Hdg M.q b i') (v : Hdg M.q b' j'), sl (cupH S.P.q hb h' (S.pl₁ b i' u) (S.pl₂ b' j' v)) = 0
def th (hC : CupLaws) {M : Model l K} {D : ℕ} (S : Sq M D) {A a' t n β : ℕ}
    (sl : Hdg S.P.q (A + a') (t + n) →ₗ[K] Hdg M.q β n) (ψ : Module.Dual K (Hdg M.q β n)) (y : Hdg S.P.q a' n) :
    Module.Dual K (Hdg S.P.q A t) :=
  ψ ∘ₗ sl ∘ₗ (cupL hC S.P.q (a := A) (a' := a') (i := t) (j := n) rfl rfl).flip y
structure Dat (hC : CupLaws) (P : HTPre l K) (M : Model l K) (d : ℕ) where
  S : Sq M (d + 1)
  c : S.P.T (2 + 2 * d)
  m₀ : ℕ
  a₀ : Fin m₀ → M.T (2 + 2 * d)
  b₀ : Fin m₀ → M.T 0
  ab₀ : Fin m₀ → S.P.T (2 + 2 * d + 0)
  m : ℕ
  i : Fin m → ℕ
  j : Fin m → ℕ
  hij : ∀ s, i s + j s = 2 + 2 * d
  a : ∀ s, M.T (i s)
  b : ∀ s, M.T (j s)
  ab : ∀ s, S.P.T (i s + j s)
  one : M.T 0
  N : ℚ_[l]
  cup₀ : ∀ s, S.P.CupT (Model.pullT S.p₁ S.h₁ _ (a₀ s)) (Model.pullT S.p₂ S.h₂ _ (b₀ s)) (ab₀ s)
  cup : ∀ s, S.P.CupT (Model.pullT S.p₁ S.h₁ _ (a s)) (Model.pullT S.p₂ S.h₂ _ (b s)) (ab s)
  jne : ∀ s, j s ≠ 0
  dec : S.P.toV _ c = ∑ s, S.P.toV (2 + 2 * d) (ab₀ s) + ∑ s, S.P.toV _ (castT (hij s) (ab s))
  hone : ∀ k, one.lev k = GlobalTheory.EtC.one (l ^ k) M.spc
  hN : N ≠ 0
  li : LinearIndependent ℚ_[l] (fun s => M.toV _ (a₀ s))
  sum₀ : ∑ s, M.toV 0 (b₀ s) = N • M.toV 0 one
  kill : ∀ (A a' n' : ℕ) (y : Hdg S.P.q a' n'), pullH (Model.genMap S.Δ S.hΔ) (Model.genMap_q S.Δ S.hΔ) a' n' y = 0 →
    ∀ Θ : Module.Dual K (Hdg S.P.q (A + a') (2 + 2 * d + n')),
      P.h S.P A (2 + 2 * d) (S.P.toV _ c) (Θ ∘ₗ (cupL hC S.P.q (a := A) (a' := a') (i := 2 + 2 * d) (j := n') rfl rfl).flip y) = 0
abbrev GF (M : Model l K) (n : ℕ) : Type 1 := ∀ β : ℕ, Module.Dual K (Hdg M.q β n) → ℂ_[l]
def gen (P : HTPre l K) (M : Model l K) (n : ℕ) (v : M.V n) : GF M n := fun β ψ => P.h M β n v ψ
def Sp (P : HTPre l K) (M : Model l K) (n : ℕ) : Submodule ℂ_[l] (GF M n) := Submodule.span ℂ_[l] (Set.range (gen P M n))
def lhsF (hC : CupLaws) (P : HTPre l K) {M : Model l K} {d : ℕ} (Dt : Dat hC P M d) {a' n : ℕ} (x : Hdg M.q a' n) {α : ℕ}
    (φ' : Module.Dual K (Hdg M.q α (2 + 2 * d))) : GF M n :=
  (∑ s, if h : 0 = n then kap hC P x φ' (Dt.a₀ s) • gen P M n (M.toV n (castT h (Dt.b₀ s))) else 0) +
  ∑ s, if h : Dt.j s = n then kap hC P x φ' (Dt.a s) • gen P M n (M.toV n (castT h (Dt.b s))) else 0
def rhsF (hC : CupLaws) (P : HTPre l K) {M : Model l K} {d : ℕ} (Dt : Dat hC P M d) {a' n : ℕ} (x : Hdg M.q a' n) {α : ℕ}
    (φ' : Module.Dual K (Hdg M.q α (2 + 2 * d))) : GF M n :=
  fun β ψ => ∑ s, P.h M α _ (M.toV _ (Dt.a₀ s)) φ' * P.h M 0 0 (M.toV 0 (Dt.b₀ s)) (Gx hC x ψ)
def tgt (hC : CupLaws) {M : Model l K} {a' n : ℕ} (x : Hdg M.q a' n) (N : ℚ_[l]) : GF M n :=
  fun β ψ => qC l N * kC K (Gx hC x ψ (oneH M.q))
end CrystallineSemistableComparison.Onto
end


