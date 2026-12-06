-- Prove2me | solution 1 for GlobalTheory.PeriodOnStep.isFormsOf_hlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:48:25.053798+00:00
-- url     : https://prove2.me/submissions/e642095b-8872-4c94-a94a-440d53248d5f

import Mathlib
import Definitions.hex_da.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFormsOfToH
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefActionReprMemSubfield
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Theorems.hex_e4.hex_da.Thm_GlobalTheory_PeriodOnStep_dual_act_rat
import Theorems.hex_fa.hex_e3.Thm_GlobalTheory_PeriodOnStep_dualSec_rep
import Theorems.hex_65.hex_e8.Thm_GlobalTheory_PeriodOnStep_card_stab
import Theorems.hex_00.hex_ee.Thm_GlobalTheory_PeriodOnStep_ofStep_val
import Theorems.hex_19.hex_42.Thm_GlobalTheory_PeriodOnStep_mem_hlat_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_fc.hex_6d.Thm_Formalism_L2_Col_GSD_Iso_card_stab
import Theorems.hex_a3.hex_48.Thm_GlobalTheory_FormsDescent_hasRatBasis_of_act
import Theorems.hex_5f.hex_76.Thm_GlobalTheory_PeriodClassSum_card_stab_inv
import Theorems.hex_88.hex_2b.Thm_GlobalTheory_PeriodClassSum_dual_gramV
import Theorems.hex_2a.hex_6e.Thm_GlobalTheory_PeriodClassSum_gramB_posDef
import Theorems.hex_e5.hex_81.Thm_GlobalTheory_PeriodClassSum_pairAt_eq
import Theorems.hex_86.hex_90.Thm_GlobalTheory_PeriodOnStep_ipAt_sec
import Theorems.hex_ef.hex_6c.Thm_GlobalTheory_PeriodOnStep_normAt_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeriodOnStep
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.PeriodClassSum GlobalTheory.Mem.Col2
open scoped Matrix ComplexOrder
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs) (hd : Disjoint Pr.vGs (QE sel (mu : Chr X.F X.E X.K)))
  (hF : ((stepX Ch sel mu P).fam X.emb W.sgTrue).Ok) (h' : (dualGSD W Ch sel mu P).Ok)
namespace GlobalTheory.PeriodOnStep
theorem _root_.solution (hX : X.Ok) : IsFormsOf _ h' (dualGSD W Ch sel mu P).intDel
    ((stepX Ch sel mu P).hlat X.emb W.sgTrue hF) (ofStep W Ch sel mu P hd hF h') := by
  refine ⟨mem_hlat_iff W Ch sel mu P hd hF h', fun v x => ?_⟩
  have hG : ((dualGSD W Ch sel mu P).gramV.map v.embedding).PosDef := by
    rw [dual_gramV]; exact gramB_posDef _ _
  have hb : ((stepX Ch sel mu P).csd X.emb W.sgTrue hF).HasRatBasis := FormsDescent.hasRatBasis_of_act _ fun c γ i j => by
    have h1 := dual_act_rat W Ch sel mu P hX (toRowG Ch sel mu P γ.1) i j
    rw [dual_rho W Ch sel mu P hd] at h1
    exact h1
  refine (normAt_sq ((stepX Ch sel mu P).csd X.emb W.sgTrue hF) v hb hG x).trans ?_
  letI := h'.fintypeCl
  rw [ipAt_sec v _ h' (dual_act_rat W Ch sel mu P hX) (dualSec W Ch sel mu P hd)]
  letI : Fintype (stepX Ch sel mu P).Cl := ((stepX Ch sel mu P).csd X.emb W.sgTrue hF).finCl
  refine Fintype.sum_equiv (dualEquiv W Ch sel mu P hd) _ _ fun c => ?_
  rw [dualSec_rep, ofStep_val, ← card_stab_inv _ (rowVal W (rowSG Pr sel mu)), ← card_stab W Ch sel mu P hd]
  exact congrArg₂ (fun (k : ℕ) (a : ℂ) => (k : ℂ)⁻¹ * a) (@Nat.card_eq_fintype_card _ (_)).symm
    (pairAt_eq (dualGSD W Ch sel mu P) v (x.1 c)).symm
end GlobalTheory.PeriodOnStep
