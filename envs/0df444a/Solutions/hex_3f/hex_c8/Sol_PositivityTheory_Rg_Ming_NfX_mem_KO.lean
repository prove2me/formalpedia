-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.NfX.mem_KO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:04:05.639654+00:00
-- url     : https://prove2.me/submissions/fe72a037-49ac-4eb4-a80d-dd4e8200f7c0

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.NfX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Ming.NfX
theorem _root_.solution {a : ℕ} {γ : ValueGroupWithZero k} (hc : γ < 1) (A : Matrix (Fin a) (Fin a) k)
    (hA : Bd γ (A - 1)) : ∃ H ∈ KO k (Fin a), H.val = A := by
  classical
  have hint : ∀ i l, valuation k (A i l) ≤ 1 := by
    intro i l
    have h1 : A i l = (A - 1) i l + (1 : Matrix (Fin a) (Fin a) k) i l := by simp
    rw [h1]
    refine (Valuation.map_add _ _ _).trans (max_le ((hA i l).trans hc.le) ?_)
    rw [one_apply]
    split_ifs <;> simp
  have hI : (valuation k).Integers 𝒪[k] := Valuation.integer.integers (valuation k)
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin a) (Fin a) 𝒪[k], B = Matrix.of fun i l => ⟨A i l, hint i l⟩ :=
    ⟨_, rfl⟩
  have hsmall : ∀ x : 𝒪[k], valuation k (x : k) < 1 → x ∈ IsLocalRing.maximalIdeal 𝒪[k] := by
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hI.isUnit_iff_valuation_eq_one]
    exact hx.ne
  have hres : (IsLocalRing.residue 𝒪[k]).mapMatrix B = 1 := by
    ext i l
    have hm : B i l - (1 : Matrix (Fin a) (Fin a) 𝒪[k]) i l ∈ IsLocalRing.maximalIdeal 𝒪[k] := by
      apply hsmall
      have e : ((B i l - (1 : Matrix (Fin a) (Fin a) 𝒪[k]) i l : 𝒪[k]) : k) = (A - 1) i l := by
        rw [Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply, hB]
        split_ifs <;> simp
      rw [e]
      exact lt_of_le_of_lt (hA i l) hc
    have h0 := (IsLocalRing.residue_eq_zero_iff _).2 hm
    rw [map_sub, sub_eq_zero] at h0
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, h0, one_apply, one_apply]
    split_ifs <;> simp
  have hdet : IsUnit B.det := by
    by_contra hnu
    have hm : B.det ∈ IsLocalRing.maximalIdeal 𝒪[k] := (IsLocalRing.mem_maximalIdeal _).2 hnu
    have h0 := (IsLocalRing.residue_eq_zero_iff _).2 hm
    rw [RingHom.map_det, hres, det_one] at h0
    exact one_ne_zero h0
  have hBu : IsUnit B := (isUnit_iff_isUnit_det B).2 hdet
  refine ⟨GeneralLinearGroup.map (algebraMap 𝒪[k] k) hBu.unit, ⟨hBu.unit, rfl⟩, ?_⟩
  subst hB
  rfl
end PositivityTheory.Rg.Ming.NfX
