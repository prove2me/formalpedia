-- Prove2me | Definitions.hex_2f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeAutomorphismLcm
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeAutomorphismLcm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:05:35.178996+00:00
-- url     : https://prove2.me/theorems/2f7b3b61-f9ac-5dae-a8da-9e5d06799bb1
-- title:
--   Lattice Automorphism Lcm
-- statement:
--   Definitions and structural lemmas for Lattice Automorphism Lcm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/LatticeAutomorphismLcm.lean

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.LatticeAutomorphismLcm
open Formalism.BasicNotions Formalism.MainNotions NumberField
def minkRank (D : D7) : ℕ := 2 * D.R.f * D.R.N D.R.m
def PrimeToLevel (D : D7) (n : ℕ) : Prop :=
  n ∣ minkM (minkRank D) ∧
  (∀ p : ℕ, p.Prime → p ∣ n → p ≤ minkRank D + 1) ∧
  Nat.Coprime n D.host.q ∧ Nat.Coprime n D.host.d ∧
  (∀ i : Fin 2, Nat.Coprime n (D.host.g i)) ∧
  ∀ u : D.what₂.Word, Nat.Coprime n (D.mem u).A.T
def PrimeToLevelAt (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (μ : D.what₂.Tup), PrimeToLevel D (D.chTw u μ).DGam
def PrimeToLevelF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, PrimeToLevelAt (Fm.D x i)
def SizesUsed {D : D7} (L : SizeData₂ D) : Prop :=
  Nonempty (ParameterChoice' D L) ∧ (D.R.N D.R.m : ℝ) ≤ L.sc.x ^ (L.Ct + 1) ∧ L.TuGe ∧ 2 ≤ L.sc.x
def RowAt : Prop :=
  ∀ (D : D7) (L : SizeData₂ D), SizesUsed L → DGamDef D → DGamChoice_at D → PrimeToLevelAt D
def RowFamily : Prop :=
  ∀ (eps : ℝ) (Fm : FamP eps), DGamChoiceF Fm → TuSize Fm → PrimeToLevelF Fm
def Row : Prop := RowAt ∧ RowFamily
def latticeAut {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (Λ : Submodule (𝓞 E) S.V) :
    Subgroup (S.V ≃ₗ[E] S.V) where
  carrier := {γ | (∀ x y, S.hT (γ x) (γ y) = S.hT x y) ∧ ∀ x, γ x ∈ Λ ↔ x ∈ Λ}
  one_mem' := ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩
  mul_mem' := fun {a b} ha hb =>
    ⟨fun x y => (ha.1 (b x) (b y)).trans (hb.1 x y), fun x => (ha.2 (b x)).trans (hb.2 x)⟩
  inv_mem' := fun {a} ha =>
    ⟨fun x y => by
      have := ha.1 (a.symm x) (a.symm y)
      rw [a.apply_symm_apply, a.apply_symm_apply] at this
      exact this.symm,
    fun x => by
      have := ha.2 (a.symm x)
      rw [a.apply_symm_apply] at this
      exact this.symm⟩
def autOrders {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) : Set ℕ :=
  {a | ∃ Λ : Submodule (𝓞 E) S.V, Submodule.IsLattice E Λ ∧ Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ ∧
    a = Nat.card (latticeAut S Λ)}
def definiteAutOrders (D : D7) : Set ℕ :=
  letI := D.host.cmStar
  (⋃ j ∈ Set.Icc 1 D.R.m, autOrders (D.sp.X j)) ∪ autOrders D.sp.X' ∪ autOrders (D.sp.Y (D.R.m - 1)) ∪
    ⋃ j ∈ Set.Icc 1 D.R.m, autOrders (D.sp.V j)
def IsAutLcm (D : D7) (n : ℕ) : Prop :=
  0 < n ∧ (∀ a ∈ definiteAutOrders D, a ∣ n) ∧ ∀ n' : ℕ, (∀ a ∈ definiteAutOrders D, a ∣ n') → n ∣ n'
def RowObjects : Prop :=
  (∀ (D : D7) (L : SizeData₂ D), SizesUsed L → ∀ n : ℕ, IsAutLcm D n → PrimeToLevel D n) ∧
  ∀ (eps : ℝ) (Fm : FamP eps), TuSize Fm →
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) (n : ℕ), IsAutLcm (Fm.D x i) n → PrimeToLevel (Fm.D x i) n
example (D : D7) : PrimeToLevel D 1 :=
  ⟨one_dvd _, fun p hp h => absurd (Nat.dvd_one.1 h) hp.one_lt.ne', Nat.coprime_one_left _,
    Nat.coprime_one_left _, fun _ => Nat.coprime_one_left _, fun _ => Nat.coprime_one_left _⟩
example (D : D7) : ¬ PrimeToLevel D (D.host.g 0) := fun h =>
  (D.host.g_prime 0).one_lt.ne' ((Nat.coprime_self _).1 (h.2.2.2.2.1 0))
example : minkM 2 = 24 := by decide
end GlobalTheory.IndefiniteRowSideFullHecke.LatticeAutomorphismLcm
end


