-- Prove2me | solution 2 for GlobalTheory.PeriodOnStep.mem_hlat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:48:32.932495+00:00
-- url     : https://prove2.me/submissions/a6e84526-fd81-438d-85b2-b1a528a25e9d

import Mathlib
import Definitions.hex_da.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFormsOfToH
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefActionReprMemSubfield
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Theorems.hex_ca.hex_a7.Thm_GlobalTheory_PeriodOnStep_Lsh_eq_N
import Theorems.hex_fa.hex_e3.Thm_GlobalTheory_PeriodOnStep_dualSec_rep
import Theorems.hex_00.hex_ee.Thm_GlobalTheory_PeriodOnStep_ofStep_val
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_fc.hex_ca.Thm_Formalism_L2_Col_GSD_mem_intDel_iff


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
theorem _root_.solution (x : (stepX Ch sel mu P).FormsK X.emb W.sgTrue hF) :
    x ∈ ((stepX Ch sel mu P).hlat X.emb W.sgTrue hF).L ↔
      ofStep W Ch sel mu P hd hF h' x ∈ (dualGSD W Ch sel mu P).intDel := by
  rw [GSD.mem_intDel_iff _ h' (dualSec W Ch sel mu P hd), (dualEquiv W Ch sel mu P hd).surjective.forall]
  refine forall_congr' fun c => ?_
  rw [dualSec_rep, ofStep_val]
  exact Iff.of_eq (congrArg (fun L => x.1 c ∈ delAtr X.emb W.sgTrue L) (Lsh_eq_N (rowPt Ch sel mu P c)))
end GlobalTheory.PeriodOnStep
