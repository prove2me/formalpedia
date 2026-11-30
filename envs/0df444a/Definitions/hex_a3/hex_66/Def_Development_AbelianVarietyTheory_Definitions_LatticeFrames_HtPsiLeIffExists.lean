-- Prove2me | Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:41:27.09911+00:00
-- url     : https://prove2.me/theorems/a3669627-e666-5db5-b608-5452026e5b12
-- title:
--   Ht Psi Le Iff Exists
-- statement:
--   Definitions and structural lemmas for Ht Psi Le Iff Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Theorems.hex_2a.hex_72.Thm_GlobalTheory_Core_Rk_IsPhi_eq_Phi
import Theorems.hex_11.hex_0d.Thm_GlobalTheory_Core_Rk_PhiC_apply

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
open NumberField Formalism.BasicNotions
def rkPsiC {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc) (A : ColumnsAtT R C)
    (P : PeriodMap R C) : ℕ := Module.finrank ℂ (LinearMap.range (PsiC C A P))
variable (D : D7) (u : D.what₂.Word)
abbrev Pt : HLat D.what₂.LL := (D.fm u).ptLat
def IsPsi (Ψ : (D.div.Nu u).V →ₗ[D.what₂.LL] (Pt D u).V) : Prop :=
  ∀ x : (D.div.Nu u).V, (D.fm u).ptEmb (Ψ x) = PsiC (D.mem u).C (D.mem u).A (D.mem u).P (D.eMu u (D.jN u x))
def PsiRat : Prop := ∃ Ψ, IsPsi D u Ψ
open Classical in

def Psi : (D.div.Nu u).V →ₗ[D.what₂.LL] (Pt D u).V := if h : PsiRat D u then h.choose else 0
theorem isPsi_Psi (h : PsiRat D u) : IsPsi D u (Psi D u) := by
  unfold Psi; rw [dif_pos h]; exact h.choose_spec
def RKPsi : Prop := Module.finrank D.what₂.LL (D.div.Nu u).V < 2 * Module.finrank D.what₂.LL (LinearMap.range (Psi D u))
def htPsi : ℝ := Formalism.HN.htMap (D.div.Nu u).b (D.div.Nu u).X (Pt D u).b (Pt D u).X (Psi D u)
def HtPsiLe (h : ℝ) : Prop := PsiRat D u ∧ (Psi D u ≠ 0 → htPsi D u ≤ h)
def PsiInt (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) : Prop :=
  PsiRat D u ∧ ∀ x ∈ N, Psi D u x ∈ (Pt D u).L
example : PsiInt D u ⊥ ↔ PsiRat D u := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun x hx => ?_⟩⟩
  rw [(Submodule.mem_bot _).1 hx, map_zero]
  exact Submodule.zero_mem _
example (x : (D.div.Nu u).V)
    (hx : PsiC (D.mem u).C (D.mem u).A (D.mem u).P (D.eMu u (D.jN u x)) ∉ Set.range (D.fm u).ptEmb)
    (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (t : ℝ) : ¬ PsiInt D u N ∧ ¬ HtPsiLe D u t :=
  ⟨fun h => hx ⟨_, isPsi_Psi D u h.1 x⟩, fun h => hx ⟨_, isPsi_Psi D u h.1 x⟩⟩
variable (Am : AmbForm D (RowSide.sharp D))
def IsPer (e : (Pt D u).V ≃ₗ[D.what₂.LL] (MtDual D Am).V) : Prop :=
  ∀ (x : (Pt D u).V) (z : (Mt D Am).V),
    D.what₂.embLL ((show Module.Dual D.what₂.LL (Mt D Am).V from e x) z) =
      (D.mem u).P.period ((D.fm u).ptEmb x) ((D.eMt u).symm (Am.jAmb D.what₂.mu0 z))
theorem IsPer.isPhi_comp {e} (he : IsPer D u Am e) {Ψ} (h : IsPsi D u Ψ) : IsPhi D Am u (e.toLinearMap ∘ₗ Ψ) := fun x z => by
  refine (he (Ψ x) z).trans ?_
  rw [h x]
  exact (PhiC_apply _ _ _ _ _).trans (D.perCol_base_eq_PtilCol u _ _).symm
def AmbMetric : Prop :=
  ∃ e, IsPer D u Am e ∧ ∀ (v : InfinitePlace D.what₂.LL) (x : (Pt D u).V),
    Formalism.HermitianLatticesTheory.normAt (MtDual D Am).b (MtDual D Am).X v (e x) = Formalism.HermitianLatticesTheory.normAt (Pt D u).b (Pt D u).X v x
def AmbLattice : Prop :=
  ∃ e, IsPer D u Am e ∧ (∀ x, e x ∈ (MtDual D Am).L → x ∈ (Pt D u).L) ∧
    ∀ x ∈ (Pt D u).L, ((D.mem u).C.DGam : D.what₂.LL) • e x ∈ (MtDual D Am).L
example (hL : AmbLattice D u Am) (h : PsiRat D u) {N} (hN : PhiInt D Am u N) : PsiInt D u N := by
  obtain ⟨e, he, h1, -⟩ := hL
  refine ⟨h, fun x hx => h1 _ ?_⟩
  have := hN.2 x hx
  rw [← IsPhi.eq_Phi D Am u (IsPer.isPhi_comp D u Am he (isPsi_Psi D u h))] at this
  exact this
end GlobalTheory.Core.Rk
end


