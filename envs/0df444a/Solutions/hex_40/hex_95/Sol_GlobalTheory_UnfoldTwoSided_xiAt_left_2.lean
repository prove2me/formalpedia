-- Prove2me | solution 2 for GlobalTheory.UnfoldTwoSided.xiAt_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:20:12.456228+00:00
-- url     : https://prove2.me/submissions/47c7e74e-58de-44a9-869b-308718dbd1b8

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_c6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterArgumentFirstParabolicShift
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Theorems.hex_da.hex_7b.Thm_GlobalTheory_UnfoldTwoSided_xiAt_change
import Theorems.hex_70.hex_96.Thm_GlobalTheory_UnfoldTwoSided_conj_mem
import Theorems.hex_0a.hex_8b.Thm_GlobalTheory_DatumLaw_phiAt_target
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_21.hex_70.Thm_GlobalTheory_UnfoldLaw_characterArgument_first_parabolic_shift
import Theorems.hex_79.hex_5b.Thm_GlobalTheory_UnfoldLaw_det_first_parabolic_eq_det_block
import Theorems.hex_a1.hex_85.Thm_GlobalTheory_UnfoldLaw_exists_move
import Theorems.hex_08.hex_d9.Thm_GlobalTheory_UnfoldLaw_jat_le
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU Classical GlobalTheory.QNormal GlobalTheory.UnfoldLaw
noncomputable section
open GlobalTheory GlobalTheory.UnfoldTwoSided
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ}
namespace GlobalTheory.UnfoldTwoSided
theorem _root_.solution (hP1 : ∀ P : rowSG Pr sel mu, IndefiniteRowSideFullHecke.SourceLatticeInvariance.DegOneUnram P.1) (hL : L.Ok Ch sel mu cst G m2) {i : ℕ} (hi : i < m2)
    (al : L.β i) (be : L.β (i + 1)) (P : rowSG Pr sel mu) {r : AutY X R (i + 1)} {g : Sp X.E (R.N (i + 1)) ≃ₗ[X.E] Sp X.E (R.N (i + 1))}
    (hr : r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp (i + 1) P.1) (L.h (i + 1) be P))
    (hg : ∀ x, r (Loc.inX X.E (R.N (i + 1)) (cOf R (i + 1)) x) = Loc.inX X.E (R.N (i + 1)) (cOf R (i + 1)) (g x))
    (x : HomE X.E (R.N i) (R.N (i + 1))) :
    XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) (g.toLinearMap ∘ₗ x) *
        muAt Ch sel mu cst i P ((LinearEquiv.det g : X.Eˣ) : X.E) =
      chiInv Ch sel mu cst (i + 1) P (L.h (i + 1) be P) r * XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) x := by
  have hm := hL.hm
  have hc : 1 ≤ cOf R (i + 1) := by unfold cOf; omega
  have hc' : cOf R i = cOf R (i + 1) + 1 := by unfold cOf; omega
  have hk := conj_mem hr
  have hdet : LinearEquiv.det ((L.h (i + 1) be P)⁻¹ * r * L.h (i + 1) be P) = LinearEquiv.det g := by
    rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm, det_first_parabolic_eq_det_block hr.1.1 hg]
  have hmove : ∀ y : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1)),
      (L.h (i + 1) be P).symm.toLinearMap ∘ₗ (r.toLinearMap ∘ₗ y) ∘ₗ (L.h i al P).toLinearMap =
        ((L.h (i + 1) be P)⁻¹ * r * L.h (i + 1) be P).toLinearMap ∘ₗ
          ((L.h (i + 1) be P).symm.toLinearMap ∘ₗ y ∘ₗ (L.h i al P).toLinearMap) := fun y => LinearMap.ext fun v => by
    change (L.h (i + 1) be P).symm (r _) = (L.h (i + 1) be P).symm (r ((L.h (i + 1) be P) ((L.h (i + 1) be P).symm _)))
    rw [LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨T, hT⟩ := exists_move hc hc' hr.1 hg x
  refine xiAt_change hP1 hL hi al be P (LinearMap.llcomp X.E _ _ _ r.toLinearMap) (fun z => forall₂_congr fun v _ => ?_)
    (fun y => ?_) T hT (characterArgument_first_parabolic_shift hc hc' hr.1.1 x)
  · have := jat_le _ _ _ hk ((L.h (i + 1) be P).symm (z (L.h i al P v)))
    rw [← this]
    exact (LinearMap.congr_fun (hmove z) v) ▸ Iff.rfl
  · rw [← hdet, ← DatumLaw.phiAt_target Ch sel mu cst cst.sharp (by omega) P hk, ← hmove]
    rfl
end GlobalTheory.UnfoldTwoSided
