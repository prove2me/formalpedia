-- Prove2me | solution 1 for GlobalTheory.PeriodOnStep.ofStep_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:17:27.039813+00:00
-- url     : https://prove2.me/submissions/1a9f8041-7450-4a5b-bf9c-f8f1453ad820

import Mathlib
import Definitions.hex_da.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFormsOfToH
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefActionReprMemSubfield
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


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
  (P : LevFam X.E X.K R.r Pr.vGs)
variable (hd : Disjoint Pr.vGs (QE sel (mu : Chr X.F X.E X.K)))
variable (hF : ((stepX Ch sel mu P).fam X.emb W.sgTrue).Ok)
namespace GlobalTheory.PeriodOnStep
theorem _root_.solution (h' : (dualGSD W Ch sel mu P).Ok) (x : (stepX Ch sel mu P).FormsK X.emb W.sgTrue hF)
    (c : (stepX Ch sel mu P).Cl) : (ofStep W Ch sel mu P hd hF h' x).1 (rowPt Ch sel mu P c) = x.1 c :=
  congrFun (congrArg Subtype.val
    ((LinearEquiv.ofBijective _ (toStep_bijective W Ch sel mu P hd hF h')).apply_symm_apply x)) c
end GlobalTheory.PeriodOnStep
