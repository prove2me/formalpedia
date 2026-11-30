-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.ev_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:22:03.401128+00:00
-- url     : https://prove2.me/submissions/c2d47d49-e15d-411e-a389-1efd2680111f

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_2b.hex_bb.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsUnitOfVal
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx PositivityTheory.HtPt.Sgp
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {E : Type} [Field E] [NumberField E] {O Ω C Li : Type} [CommRing O] [Field Ω] [Field C] [Algebra O Ω]
  [Algebra O C] [Algebra Ω C] [AddCommGroup Li] [Module Ω Li] {R : Subalgebra O Ω} {RC : Subalgebra O C}
  {hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC} {cc : E ≃+* E} {p Rr n g : ℕ}
  (Dh : HT.HTChart R Ω cc p Rr n (Module.Dual Ω Li)) (ρ : 𝓞 E →+* Module.End Ω Li) (bar : 𝓞 E ≃+* 𝓞 E)
  (io : Dh.om →ₛₗ[toRC R RC hR] (Fin g → RC)) (ev : Li → ((Fin g → C) →ₗ[C] C))
  (Hm : Matrix (Fin g) (Ix E n) RC)
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (hRr : 1 ≤ Rr) (hact : ∀ a u, Dh.ρΩ a u = u ∘ₗ ρ (bar a))
    (hev : ∀ v (u : Dh.om), ev v (fun k => (io u k : C)) = algebraMap Ω C (u.1 v))
    (hH : ∀ m k, Hm k m - io ⟨Dh.h (dl m), Dh.h_mem _⟩ k ∈ Ideal.span {(p : RC)}) (m : Ix E n) :
    ∃ u : Fin g → RC, ∀ (V : Li) (t : Ω), ρ (bar (RingOfIntegers.basis E m.2)) V = t • V →
      ev V (fun j => (Hm j m : C)) =
        algebraMap Ω C (t * Dh.h (Pi.single m.1 1) V) + (p : C) * ev V fun j => (u j : C) := by
  choose w hw using fun k => Ideal.mem_span_singleton.1 (hH m k)
  obtain ⟨y, hy, hyeq⟩ := Dh.h_lin (RingOfIntegers.basis E m.2) (Pi.single m.1 1)
  refine ⟨fun k => w k + (p : RC) ^ (Rr - 1) * io ⟨y, hy⟩ k, ?_⟩
  intro V t hV
  have hdl : dl m = RingOfIntegers.basis E m.2 • (Pi.single m.1 1 : Fin n → 𝓞 E) := by
    funext j
    by_cases h : j = m.1 <;> simp [dl, Pi.single_apply, h]
  have hvec : (fun j => (Hm j m : C)) =
      (fun j => (io ⟨Dh.h (dl m), Dh.h_mem _⟩ j : C)) + (p : C) • (fun j => (w j : C)) := by
    funext j
    have h1 := congrArg (fun r : RC => (r : C)) (hw j)
    push_cast at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h1
  have hvec2 : (fun j => ((w j + (p : RC) ^ (Rr - 1) * io ⟨y, hy⟩ j : RC) : C)) =
      (fun j => (w j : C)) + ((p : C) ^ (Rr - 1)) • (fun j => (io ⟨y, hy⟩ j : C)) := by
    funext j
    simp
  have hhV : Dh.h (dl m) V = t * Dh.h (Pi.single m.1 1) V + (p : Ω) ^ Rr * y V := by
    rw [hdl, hyeq]
    simp [hact, hV, nsmul_eq_mul]
  rw [hvec, hvec2, map_add, map_smul, map_add, map_smul, hev, hev, smul_eq_mul, smul_eq_mul, hhV]
  have hRr' : (p : C) ^ Rr = p * p ^ (Rr - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  simp only [map_add, map_mul, map_pow, map_natCast]
  rw [hRr']
  ring
end PositivityTheory.Xgn.TestGroupPoint
