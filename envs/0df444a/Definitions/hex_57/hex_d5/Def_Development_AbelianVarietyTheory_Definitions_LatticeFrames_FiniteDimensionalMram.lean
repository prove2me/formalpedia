-- Prove2me | Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T13:53:47.025819+00:00
-- url     : https://prove2.me/theorems/57d55e5a-eea7-4689-8f91-6a5d47c27054
-- title:
--   Finite Dimensional Mram
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Mram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Module
section Member
variable {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc)
noncomputable def colTo (j : ℕ) : (C.cls 0 → C.Y 0 → ℂ) →ₗ[ℂ] (C.cls j → C.Y j → ℂ) :=
  Nat.rec (motive := fun j => (C.cls 0 → C.Y 0 → ℂ) →ₗ[ℂ] (C.cls j → C.Y j → ℂ)) LinearMap.id
    (fun i f => (C.Klin i).comp f) j
variable (A : ColumnsAtT R C) (P : PeriodMap R C)
def PsiC : A.Mram →ₗ[ℂ] P.Wrow := P.lowerMap ∘ₗ P.evz ∘ₗ colTo C R.m ∘ₗ A.Mram.subtype
def PhiC : A.Mram →ₗ[ℂ] Module.Dual ℂ P.Mt := P.period ∘ₗ PsiC C A P
def rkC : ℕ := Module.finrank ℂ (LinearMap.range (PhiC C A P))
def RKC : Prop := A.du < 2 * rkC C A P
theorem finiteDimensional_Mram : FiniteDimensional ℂ A.Mram :=
  haveI := A.Mu0_fd
  Submodule.finiteDimensional_of_le (inf_le_left : A.Mram ≤ A.Mu0)
theorem rkC_add_ker : rkC C A P + finrank ℂ (LinearMap.ker (PhiC C A P)) = A.du :=
  haveI := finiteDimensional_Mram C A
  LinearMap.finrank_range_add_finrank_ker _
theorem rkc_iff_ker : RKC C A P ↔ 2 * finrank ℂ (LinearMap.ker (PhiC C A P)) < A.du := by
  have := rkC_add_ker C A P
  unfold RKC
  omega
example (h : PhiC C A P = 0) : ¬ RKC C A P := by
  unfold RKC rkC
  rw [h, LinearMap.range_zero, finrank_bot]
  omega
example (h : LinearMap.ker (PhiC C A P) = ⊥) (hd : 0 < A.du) : RKC C A P := by
  rw [rkc_iff_ker, h, finrank_bot]
  omega
end Member
def dualH {K : Type} [Field K] [NumberField K] [StarRing K] (A : HLat K) : HLat K where
  V := Module.Dual K A.V
  ι := A.ι
  b := A.dualB
  X := A.dualX
  L := A.dualL
variable (D : D7) (Am : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word)
def dU : ℕ := (D.mem u).A.du
def RK : Prop := RKC (D.mem u).C (D.mem u).A (D.mem u).P
abbrev Mt : HLat D.what₂.LL := Am.MtH D.what₂.mu0
abbrev MtDual : HLat D.what₂.LL := dualH (Mt D Am)
def IsPhi (Φ : (D.div.Nu u).V →ₗ[D.what₂.LL] (MtDual D Am).V) : Prop :=
  ∀ (x : (D.div.Nu u).V) (z : (Mt D Am).V),
    D.what₂.embLL ((show Module.Dual D.what₂.LL (Mt D Am).V from Φ x) z) =
      D.what₂.perCol u D.what₂.mu0 (D.jN u x) (Am.jAmb D.what₂.mu0 z)
def PhiRat : Prop := ∃ Φ, IsPhi D Am u Φ
open Classical in

def Phi : (D.div.Nu u).V →ₗ[D.what₂.LL] (MtDual D Am).V := if h : PhiRat D Am u then h.choose else 0
def rkL : ℕ := Module.finrank D.what₂.LL (LinearMap.range (Phi D Am u))
def RKL : Prop := PhiRat D Am u ∧ Module.finrank D.what₂.LL (D.div.Nu u).V < 2 * rkL D Am u
def htPhi : ℝ := Formalism.HN.htMap (D.div.Nu u).b (D.div.Nu u).X (MtDual D Am).b (MtDual D Am).X (Phi D Am u)
def HtPhiLe (h : ℝ) : Prop := PhiRat D Am u ∧ (Phi D Am u ≠ 0 → htPhi D Am u ≤ h)
def PhiInt (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) : Prop :=
  PhiRat D Am u ∧ ∀ x ∈ N, Phi D Am u x ∈ (MtDual D Am).L
def basN : Basis (D.div.Nu u).ι ℂ (D.mem u).A.Mram :=
  (Basis.mk (D.jN_basis u).1 (D.jN_basis u).2.ge).map (D.eMu u)
def basM : Basis (Mt D Am).ι ℂ (D.mem u).P.Mt :=
  (Basis.mk (Am.jAmb_basis _ (Or.inl rfl)).1 (Am.jAmb_basis _ (Or.inl rfl)).2.ge).map (D.eMt u).symm
example : PhiInt D Am u ⊥ ↔ PhiRat D Am u := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun x hx => ?_⟩⟩
  rw [(Submodule.mem_bot _).1 hx, map_zero]
  exact Submodule.zero_mem _
end GlobalTheory.Core.Rk
end


