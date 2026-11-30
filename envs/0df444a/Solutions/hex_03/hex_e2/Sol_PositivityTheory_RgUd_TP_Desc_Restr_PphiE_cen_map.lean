-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Restr.PphiE.cen_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:46:23.530925+00:00
-- url     : https://prove2.me/submissions/bab9aae3-0757-4f1a-8893-70e45c30467a

import Definitions.hex_3a.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_FinrankImg
import Definitions.hex_b5.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PrimIdemZ
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_35.hex_7a.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_cen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiE
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiA
  PositivityTheory.RgUd.TP.Desc.Restr.PphiB PositivityTheory.RgUd.TP.Desc.Restr.PphiC PositivityTheory.RgUd.TP.Desc.Restr.PphiD
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p c d : ℕ} [Fact p.Prime] [CharP k p] (B : FB k (p ^ c) d) {n : ℕ}
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Desc.Restr.PphiE
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (e : Matrix (Fin n) (Fin n) k) :
    (cenSub (Z' B Z)).map (LinearMap.mulLeft k (φ B e)) = img B ((cenSub Z).map (LinearMap.mulLeft k e)) := by
  have hc : ∀ {m : ℕ} (W : Subalgebra k (Matrix (Fin m) (Fin m) k)) (x : Matrix (Fin m) (Fin m) k),
      x ∈ cenSub W ↔ x ∈ Bz W := fun W x => Iff.rfl
  have hcen := cen B Z
  ext y
  constructor
  · rintro ⟨x', hx', rfl⟩
    have h1 : x' ∈ φ B '' Bz Z := by
      rw [← hcen]
      exact (hc _ _).1 hx'
    obtain ⟨x, hx, rfl⟩ := h1
    exact ⟨e * x, ⟨x, (hc _ _).2 hx, rfl⟩, by
      show φ B (e * x) = φ B e * φ B x
      exact map_mul _ _ _⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have h1 : φ B x ∈ Bz (Z' B Z) := by
      rw [hcen]
      exact ⟨x, (hc _ _).1 hx, rfl⟩
    exact ⟨φ B x, (hc _ _).2 h1, by
      show φ B e * φ B x = φ B (e * x)
      exact (map_mul _ _ _).symm⟩
end PositivityTheory.RgUd.TP.Desc.Restr.PphiE
