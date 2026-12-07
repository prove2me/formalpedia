-- Prove2me | solution 1 for GlobalTheory.KerT.UK.ukTerm_of_moveStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:39:23.692403+00:00
-- url     : https://prove2.me/submissions/b0c06085-1c95-4142-9ee2-5b632883d72c

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UkTermOfMoveStep
import Theorems.hex_21.hex_68.Thm_GlobalTheory_KerT_UK_up_N
import Theorems.hex_2b.hex_cd.Thm_GlobalTheory_KerT_UK_sum_phiT
import Theorems.hex_d1.hex_54.Thm_GlobalTheory_KerT_UK_inBox_congr
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_KerT_UK_agreeOff_dnN
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_KerT_UK_inBox_up
import Theorems.hex_53.hex_ba.Thm_GlobalTheory_KerT_UK_inBox_dn
import Theorems.hex_ab.hex_bb.Thm_GlobalTheory_KerT_UK_kerOf_sum
import Theorems.hex_75.hex_71.Thm_GlobalTheory_KerT_UK_moveScal_dnN
import Theorems.hex_ed.hex_e8.Thm_GlobalTheory_KerT_UK_qOf_pos
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_Col_T_unif
import Theorems.hex_84.hex_dc.Thm_GlobalTheory_CharValCompare_dt_eq
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_CharValCompare_ordDet_eq
import Theorems.hex_4a.hex_09.Thm_GlobalTheory_KerT_Hyp_T_mem
import Theorems.hex_b6.hex_78.Thm_GlobalTheory_KerT_T_notMem_rowSG
import Theorems.hex_60.hex_d6.Thm_GlobalTheory_KerT_above_finite_nonempty
import Theorems.hex_eb.hex_a1.Thm_GlobalTheory_KerT_below_finite_nonempty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.UK
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (AgreeOff InBox moveScal idxExp locScal)
open GlobalTheory.CharValCompare (IsFr exists_isFr ordDet_eq intAt_iff dt dt_eq dt_ne)
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace GlobalTheory.KerT.UK
theorem _root_.solution : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (mu : Tup X.F X.E X.K S)
    (cst : LocCst X (rowSG Pr sel mu)) (A : Amb X) (u : Pr.Word) (i : ℕ), X.Ok → Pr.Ok → IsSel X sel → Pr.T u ∈ S →
    MoveStep W Ch sel mu cst A u i (i + 1) → UKTerm W Ch sel mu cst A u i (i + 1) := by
  intro X Pr R W Ch sel S mu cst A u i hX hPr hsel hT hmove SG SG' d fr d' fr' Ξ₀ P y hP hP' hbox
  classical
  obtain ⟨hq, hq2⟩ := T_unif hX hPr u P
  have hU := (above_finite_nonempty hX hPr hP' d').1
  have hD := (below_finite_nonempty hX hPr hP d).1
  have hoff := T_notMem_rowSG mu hPr hsel hT
  have hS : ∀ Q, Q ∈ Sall sel mu u ↔ Q ∈ Pr.vT u ∨ Q ∈ rowSG Pr sel mu := fun Q => by
    unfold Sall
    convert Finset.mem_union
  have hc : ∀ Q : Pr.vT u, (cBof sel mu cst u : 𝓞 X.E) ∈ Q.1.asIdeal := fun Q => by
    unfold cBof
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (T_mem hPr u Q)
  have hA : 0 < cAof sel mu cst := pow_pos (Finset.prod_pos fun Q _ => qOf_pos _) _
  have hB : 0 < cBof sel mu cst u := mul_pos (hPr.T_prime u).pos (pow_pos (Finset.prod_pos fun Q _ => qOf_pos _) _)
  obtain ⟨l0, l1, -, -⟩ := d.2.dnN_spec P hP.ne
  have ag := agreeOff_dnN d.2 hP.ne hq
  have hl : ∀ d₁ ∈ hU.toFinset, term W Ch sel mu cst A u i (i + 1) d fr d₁ fr' Ξ₀ =
      ((Pr.T u : X.K) ^ ((R.t + 1) / 2)) • ker W Ch sel mu cst A u i (i + 1) (d.1.dnN P) fr d'.1.N fr'
        fun x => phiT X.K d.1 d₁.1 x * Ξ₀ x := fun d₁ h₁ => by
    have h₁' : d'.1.IsUp P (Pr.T u : 𝓞 X.E) d₁.1 := hU.mem_toFinset.1 h₁
    have e := up_N hP' hq hq2 d'.2 h₁'
    have ag' := agreeOff_dnN d₁.2 hP'.ne hq
    have hb : InBox (rowSG Pr sel mu) (cAof sel mu cst) (cBof sel mu cst u) d.1.N (d₁.1.dnN P) Ξ₀ := e ▸ hbox
    rw [← moveScal_dnN Ch mu u i d.2 d₁.2 hP hP', e]
    exact hmove _ _ _ _ fr fr' _ ⟨d.2.lat, d.2.uni⟩ ⟨l0, l1⟩ ⟨d₁.2.lat, d₁.2.uni⟩ (e ▸ ⟨d'.2.lat, d'.2.uni⟩) ag ag'
      (inBox_up hS hc d₁.2 (inBox_congr hb (fun _ _ => rfl) fun Q hQ => (ag' Q (hoff Q hQ)).symm))
      (inBox_dn hS hc d.2 d₁.2 hP hP' (inBox_congr hb (fun Q hQ => ag Q (hoff Q hQ)) fun _ _ => rfl))
  have hr : ∀ d₀ ∈ hD.toFinset, term W Ch sel mu cst A u i (i + 1) d₀ fr d' fr' Ξ₀ =
      ker W Ch sel mu cst A u i (i + 1) (d.1.dnN P) fr d'.1.N fr' fun x => phiT X.K d₀.1 d'.1 x * Ξ₀ x := fun d₀ h₀ => by
    have h₀' : d₀.1.IsUp P (Pr.T u : 𝓞 X.E) d.1 := hD.mem_toFinset.1 h₀
    rw [← up_N hP hq hq2 d₀.2 h₀']
    rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hU, finsum_mem_eq_finite_toFinset_sum _ hD, ← LinearMap.sum_apply, ← LinearMap.sum_apply,
    Finset.sum_congr rfl hl, Finset.sum_congr rfl hr, ← Finset.smul_sum, LinearMap.smul_apply]
  unfold ker
  rw [kerOf_sum _ _ hA hB l0 d'.2.lat, kerOf_sum _ _ hA hB l0 d'.2.lat]
  simp_rw [← Finset.sum_mul, sum_phiT X.K hP hP' hq hq2 d d' hU.toFinset hD.toFinset (fun _ => hU.mem_toFinset)
    (fun _ => hD.mem_toFinset)]
end GlobalTheory.KerT.UK
